import Lean
import SafeVerify.Types
import SafeVerify.Printing

open Lean Meta

namespace SafeVerify

/-- Statement-hygiene issues detected when auditing a public declaration's type. -/
inductive AuditIssue where
  /-- A typeclass instance argument in a public declaration's type is not definitionally equal
  to the canonical instance synthesized in a clean imported environment. -/
  | nonCanonicalInstance
      (declName : Name)
      (classType : String)
      (actualInstance : String)
      (canonicalInstance : String)
  /-- A notation-backed core typeclass on imported carrier types has no instance in the clean
  imported environment, yet the statement supplies a newly fabricated instance (e.g. a
  heterogeneous `HAdd Nat Nat Int` counterfeiting `1 + 1 = 0`). -/
  | unexpectedInstanceForImportedTypes
      (declName : Name)
      (classType : String)
      (actualInstance : String)
  /-- A non-`Prop` private constant appears in a mathematically relevant (non-proof) position
  in the type of a public declaration. -/
  | privateInPublicType
      (declName : Name)
      (privateConst : Name)
  /-- An internal, kernel, or resource error prevented a security-relevant check from
  completing cleanly (fail-closed). -/
  | inconclusiveCheck
      (declName : Name)
      (reason : String)
deriving Inhabited, BEq, ToJson

instance : ToString AuditIssue where
  toString
    | .nonCanonicalInstance declName classType actualInst canonInst =>
      s!"non-canonical instance in type of '{declName}' for [{classType}]:\n" ++
      s!"  statement uses:     {actualInst}\n" ++
      s!"  canonical imported: {canonInst}"
    | .unexpectedInstanceForImportedTypes declName classType actualInst =>
      s!"unexpected instance in type of '{declName}' for [{classType}] (no canonical instance in imported environment):\n" ++
      s!"  statement uses: {actualInst}"
    | .privateInPublicType declName privConst =>
      s!"private constant '{privConst}' appears in public declaration type of '{declName}'"
    | .inconclusiveCheck declName reason =>
      s!"inconclusive audit check on '{declName}': {reason}"

/-- Trusted rendering of an audited public theorem's type in the replayed environment
(without any custom notations/unexpanders defined by the audited file). -/
structure AuditedTheoremSummary where
  name : Name
  type : String
  axioms : Array Name
deriving Inhabited, ToJson

/-- Outcome of auditing a single `.olean` file. -/
structure AuditReport where
  file : String
  passed : Bool
  checkedDeclarations : Nat
  publicTheorems : Array AuditedTheoremSummary := #[]
  axiomViolations : Array (Name × Array Name) := #[]
  statementIssues : Array AuditIssue := #[]
deriving Inhabited, ToJson

/-- Core notation-backed typeclasses whose instances are hidden by Lean's default pretty-printer.
Fabricating an orphan instance for any of these on imported carrier types can counterfeit
familiar arithmetic, comparison, indexing, or membership syntax. -/
private def notationBackedCoreClasses : Array Name := #[
  ``OfNat, ``Add, ``HAdd, ``Sub, ``HSub, ``Mul, ``HMul, ``Div, ``HDiv,
  ``Mod, ``HMod, ``Pow, ``HPow, ``Neg, ``LT, ``LE, ``BEq, ``Append, ``HAppend,
  ``AndOp, ``HAnd, ``OrOp, ``HOr, ``XorOp, ``HXor, ``ShiftLeft, ``HShiftLeft,
  ``ShiftRight, ``HShiftRight, ``Complement, ``GetElem, ``Membership
]

/-- Whether `instTy` is headed by one of the notation-backed core classes. -/
private def isNotationBackedCoreClass (instTy : Expr) : Bool :=
  match instTy.getAppFn with
  | .const c _ => notationBackedCoreClasses.contains c
  | _ => false

/-- Check whether `e` only references constants present in `env` and free variables in `lctx`. -/
private partial def exprOnlyUsesEnv (env : Environment) (lctx : LocalContext) : Expr → Bool
  | .bvar _ => true
  | .sort _ => true
  | .lit _ => true
  | .mvar _ => false
  | .fvar id => lctx.contains id
  | .const c _ => env.contains c
  | .app f a => exprOnlyUsesEnv env lctx f && exprOnlyUsesEnv env lctx a
  | .lam _ t b _ => exprOnlyUsesEnv env lctx t && exprOnlyUsesEnv env lctx b
  | .forallE _ t b _ => exprOnlyUsesEnv env lctx t && exprOnlyUsesEnv env lctx b
  | .letE _ t v b _ =>
    exprOnlyUsesEnv env lctx t && exprOnlyUsesEnv env lctx v && exprOnlyUsesEnv env lctx b
  | .mdata _ e => exprOnlyUsesEnv env lctx e
  | .proj s _ e => env.contains s && exprOnlyUsesEnv env lctx e

/-- Run a `MetaM` computation on `env` while threading a `NameGenerator` so fresh FVar IDs
never collide with free variables already in `lctx`. -/
private def runMetaOn {α : Type} (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (ngen : NameGenerator) (x : MetaM α) :
    IO (α × NameGenerator) := do
  let opts : Options := {}
  let coreCtx : Core.Context := {
    fileName := "<audit>"
    fileMap := default
    options := opts
    maxRecDepth := maxRecDepth.get opts
    maxHeartbeats := Core.getMaxHeartbeats opts
  }
  let coreState : Core.State := { env := env, ngen := ngen }
  let metaCtx : Meta.Context := { lctx := lctx, localInstances := localInsts }
  let (res, coreState') ← (x.run' metaCtx {}).toIO coreCtx coreState
  return (res, coreState'.ngen)

/-- Unfold non-imported, non-recursive transparent definitions (defined in the audited file,
i.e. absent from `fileBaseEnv`) in `e` (bounded by `maxSteps`), so transparent aliases such
as `abbrev N := Nat` or `def N := Nat` normalize to their underlying imported types before
reference-environment matching, without unfolding imported library definitions like `ZMod`. -/
private def unfoldLocalDefs (fileBaseEnv replayedEnv : Environment) (e : Expr)
    (maxSteps : Nat := 64) : MetaM Expr := do
  let budget ← IO.mkRef maxSteps
  Meta.transform e
    (pre := fun sub => do
      let rem ← budget.get
      if rem == 0 then
        return .done sub
      match sub with
      | .const c lvls =>
        if !fileBaseEnv.contains c then
          if let some (.defnInfo d) := replayedEnv.find? c then
            if d.safety == .safe && !d.value.getUsedConstants.contains c then
              budget.set (rem - 1)
              return .visit (d.value.instantiateLevelParams d.levelParams lvls)
        return .continue
      | _ => return .continue)
    (post := fun sub => return .done sub.headBeta)

/-- Check whether `instTy` is a `Prop`, `Decidable*`, or has a `Subsingleton` instance in `env`.
Any two instances of such classes are provably equal, so differing instances cannot alter truth. -/
private def isSubsingletonOrProp (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (ngen : NameGenerator) (instTy : Expr) :
    IO (Except String Bool × NameGenerator) := do
  try
    let (res, ngen') ← runMetaOn env lctx localInsts ngen do
      if ← isProp instTy then
        return true
      let isDec ← forallTelescopeReducing instTy fun _ body => do
        let body ← whnf body
        return body.isAppOf ``Decidable
      if isDec then
        return true
      if env.contains ``Subsingleton then
        let sort ← whnf (← inferType instTy)
        if let .sort u := sort then
          let subTy := mkApp (mkConst ``Subsingleton [u]) instTy
          if (← synthInstance? subTy).isSome then
            return true
      return false
    return (.ok res, ngen')
  catch e =>
    return (.error (toString e), ngen)

/-- Attempt to synthesize a canonical instance for `instTy` in `env`, distinguishing a clean
"no instance found" (`Except.ok none`) from an unexpected error (`Except.error msg`). -/
private def trySynthInstance (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (ngen : NameGenerator) (instTy : Expr) :
    IO (Except String (Option Expr) × NameGenerator) := do
  try
    let (res, ngen') ← runMetaOn env lctx localInsts ngen do
      match ← synthInstance? instTy with
      | none => return none
      | some inst => return some (← instantiateMVars inst)
    return (.ok res, ngen')
  catch e =>
    return (.error (toString e), ngen)

/-- Pretty-print an expression in `env` (optionally with `pp.explicit`). -/
private def formatExpr (env : Environment) (lctx : LocalContext) (localInsts : LocalInstances)
    (ngen : NameGenerator) (e : Expr) (explicit : Bool := false) : IO String := do
  try
    let (str, _) ← runMetaOn env lctx localInsts ngen do
      withOptions (fun o => if explicit then o.setBool `pp.explicit true else o) do
        let fmt ← ppExpr e
        return fmt.pretty
    return str
  catch _ =>
    return toString e

/-- Push an `AuditIssue` if not already present (deduplication). -/
private def pushIssueUnique (acc : IO.Ref (Array AuditIssue)) (issue : AuditIssue) : IO Unit := do
  acc.modify fun arr => if arr.contains issue then arr else arr.push issue

/-- Check a single instance argument `arg : instTy` against a clean reference environment `refEnv`.
Returns `some issue` if a mismatch, unexpected orphan instance, or inconclusive error occurs. -/
private def checkInstanceAgainstRef (declName : Name) (fileBaseEnv refEnv replayedEnv : Environment)
    (refLCtx : LocalContext) (refLocalInsts : LocalInstances)
    (fullLCtx : LocalContext) (fullLocalInsts : LocalInstances)
    (instTy arg : Expr) : MetaM (Option AuditIssue) := do
  -- Normalize transparent file-local aliases (e.g. `abbrev N := Nat`) in `instTy`
  let normInstTy ← unfoldLocalDefs fileBaseEnv replayedEnv instTy
  unless exprOnlyUsesEnv refEnv refLCtx normInstTy do
    return none
  let ngen ← getNGen
  let (subRes, ngen) ← isSubsingletonOrProp refEnv refLCtx refLocalInsts ngen normInstTy
  setNGen ngen
  match subRes with
  | .error err =>
    return some (.inconclusiveCheck declName s!"failed checking subsingleton/Prop for instance class: {err}")
  | .ok true =>
    return none
  | .ok false => pure ()
  let (synthRes, ngen) ← trySynthInstance refEnv refLCtx refLocalInsts (← getNGen) normInstTy
  setNGen ngen
  match synthRes with
  | .error err =>
    return some (.inconclusiveCheck declName s!"instance synthesis failed in reference environment: {err}")
  | .ok none =>
    -- If a notation-backed core class on imported carrier types has no canonical instance in
    -- the reference environment, supplying a custom instance can counterfeit standard syntax
    -- (e.g. `HAdd Nat Nat Int` making `1 + 1 = 0`).
    if isNotationBackedCoreClass normInstTy then
      let classStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) normInstTy (explicit := false)
      let actualStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) arg (explicit := true)
      return some (.unexpectedInstanceForImportedTypes declName classStr actualStr)
    return none
  | .ok (some canonInst) =>
    if canonInst.hasMVar then
      return some (.inconclusiveCheck declName "synthesized canonical instance still contains metavariables")
    -- Kernel-check that the synthesized canonical instance is well-typed in `replayedEnv`
    -- under `fullLCtx` before comparing it.
    match Kernel.check replayedEnv fullLCtx canonInst with
    | .error _ =>
      return some (.inconclusiveCheck declName "synthesized canonical instance failed kernel typecheck under declaration context")
    | .ok canonTy =>
      match Kernel.isDefEq replayedEnv fullLCtx canonTy instTy with
      | .ok true => pure ()
      | .ok false =>
        return some (.inconclusiveCheck declName "synthesized canonical instance type is not defeq to expected instance type")
      | .error _ =>
        return some (.inconclusiveCheck declName "kernel isDefEq error checking synthesized canonical instance type")
    -- Compare canonical instance vs statement instance strictly via the kernel
    match Kernel.isDefEq replayedEnv fullLCtx canonInst arg with
    | .ok true => return none
    | .error _ =>
      return some (.inconclusiveCheck declName "kernel isDefEq error comparing statement instance with canonical instance")
    | .ok false =>
      let classStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) normInstTy (explicit := false)
      let actualStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) arg (explicit := true)
      let canonStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) canonInst (explicit := true)
      return some (.nonCanonicalInstance declName classStr actualStr canonStr)

/-- Reference environment paired with its compatible local context and local instances. -/
private structure RefCtx where
  env : Environment
  lctx : LocalContext := {}
  localInsts : LocalInstances := #[]

/-- Extend a `RefCtx` with a local binder if its normalized type only uses `ref`.
Only `instImplicit` binders (`[...]`) are added to `ref.localInsts`, preventing ordinary
explicit binders like `(i : Add Nat)` from hijacking canonical synthesis. -/
private def RefCtx.extendDecl (fileBaseEnv replayedEnv : Environment) (ref : RefCtx)
    (fvarId : FVarId) (userName : Name) (type : Expr) (bi : BinderInfo) : MetaM RefCtx := do
  let normType ← unfoldLocalDefs fileBaseEnv replayedEnv type
  if exprOnlyUsesEnv ref.env ref.lctx normType then
    let lctx' := ref.lctx.mkLocalDecl fvarId userName normType bi
    if bi.isInstImplicit then
      let (clsRes, ngen') ← do
        try
          let (c?, ng) ← runMetaOn ref.env ref.lctx ref.localInsts (← getNGen) (isClass? normType)
          pure (Except.ok c?, ng)
        catch e =>
          pure (Except.error (← e.toMessageData.toString), ← getNGen)
      setNGen ngen'
      match clsRes with
      | .ok (some c) =>
        return { ref with
          lctx := lctx'
          localInsts := ref.localInsts.push { className := c, fvar := mkFVar fvarId } }
      | _ => return { ref with lctx := lctx' }
    else
      return { ref with lctx := lctx' }
  else
    return ref

/-- Extend a `RefCtx` with a `let`/`have` declaration if its normalized type and value only use
`ref`. Local `let` bindings are intentionally NOT registered in `ref.localInsts`, so a
statement-local `let i : OfNat Nat 1 := ⟨0⟩` cannot override canonical synthesis. -/
private def RefCtx.extendLet (fileBaseEnv replayedEnv : Environment) (ref : RefCtx)
    (fvarId : FVarId) (userName : Name) (type val : Expr) (nonDep : Bool) : MetaM RefCtx := do
  let normType ← unfoldLocalDefs fileBaseEnv replayedEnv type
  let normVal ← unfoldLocalDefs fileBaseEnv replayedEnv val
  if exprOnlyUsesEnv ref.env ref.lctx normType && exprOnlyUsesEnv ref.env ref.lctx normVal then
    let lctx' := ref.lctx.mkLetDecl fvarId userName normType normVal nonDep
    return { ref with lctx := lctx' }
  else
    return ref

/-- Check whether a constant `c` is a non-`Prop` private constant in `replayedEnv`. -/
private def checkPrivateConst (declName : Name) (replayedEnv : Environment)
    (c : Name) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  if isPrivateName c then
    if let some refCi := replayedEnv.find? c then
      let isProofProp ←
        match refCi with
        | .thmInfo _ => pure true
        | _ =>
          try
            let (b, ngen') ← runMetaOn replayedEnv {} #[] (← getNGen) (isProp refCi.type)
            setNGen ngen'
            pure b
          catch _ =>
            pure false
      unless isProofProp do
        pushIssueUnique acc (.privateInPublicType declName c)

/-- Walk `e` inside `MetaM` on `replayedEnv`, checking:
1. Every `instImplicit` argument against each reference environment in `refs`.
2. Non-`Prop` private constants appearing in mathematically relevant (non-proof) subtrees. -/
private partial def scanTypeExpr (declName : Name) (fileBaseEnv replayedEnv : Environment)
    (refs : Array RefCtx) (e : Expr) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  -- Skip proof-irrelevant subtrees (terms whose type is a `Prop`, such as `Fin.mk` bound proofs),
  -- since proof irrelevance guarantees they cannot alter the mathematical statement.
  let isProofTerm ←
    try
      isProof e
    catch _ =>
      pure false
  if isProofTerm then
    return ()
  match e with
  | .const c _ =>
    checkPrivateConst declName replayedEnv c acc
  | .forallE n d b bi =>
    scanTypeExpr declName fileBaseEnv replayedEnv refs d acc
    withLocalDecl n bi d fun fvar => do
      let refs' ← refs.mapM (RefCtx.extendDecl fileBaseEnv replayedEnv · fvar.fvarId! n d bi)
      scanTypeExpr declName fileBaseEnv replayedEnv refs' (b.instantiate1 fvar) acc
  | .lam n d b bi =>
    scanTypeExpr declName fileBaseEnv replayedEnv refs d acc
    withLocalDecl n bi d fun fvar => do
      let refs' ← refs.mapM (RefCtx.extendDecl fileBaseEnv replayedEnv · fvar.fvarId! n d bi)
      scanTypeExpr declName fileBaseEnv replayedEnv refs' (b.instantiate1 fvar) acc
  | .letE n t v b nonDep =>
    scanTypeExpr declName fileBaseEnv replayedEnv refs t acc
    scanTypeExpr declName fileBaseEnv replayedEnv refs v acc
    withLetDecl n t v (fun fvar => do
      let refs' ← refs.mapM (RefCtx.extendLet fileBaseEnv replayedEnv · fvar.fvarId! n t v nonDep)
      scanTypeExpr declName fileBaseEnv replayedEnv refs' (b.instantiate1 fvar) acc) nonDep
  | .mdata _ inner =>
    scanTypeExpr declName fileBaseEnv replayedEnv refs inner acc
  | .proj s _ inner =>
    checkPrivateConst declName replayedEnv s acc
    scanTypeExpr declName fileBaseEnv replayedEnv refs inner acc
  | .app .. =>
    e.withApp fun fn args => do
      scanTypeExpr declName fileBaseEnv replayedEnv refs fn acc
      for arg in args do
        scanTypeExpr declName fileBaseEnv replayedEnv refs arg acc
      let fnTypeRes ←
        try
          pure (Except.ok (← inferType fn))
        catch err =>
          pure (Except.error (← err.toMessageData.toString))
      match fnTypeRes with
      | .error errMsg =>
        pushIssueUnique acc (.inconclusiveCheck declName s!"inferType failed during audit: {errMsg}")
      | .ok fnType =>
        let lctx ← getLCtx
        let localInsts ← getLocalInstances
        let mut curType := fnType
        for arg in args do
          curType ← whnf curType
          match curType with
          | .forallE _ dom body bi =>
            if bi.isInstImplicit then
              -- Check against reference environments in order (stop at first issue for this site)
              let mut found := false
              for ref in refs do
                unless found do
                  if let some issue ← checkInstanceAgainstRef declName fileBaseEnv ref.env replayedEnv
                      ref.lctx ref.localInsts lctx localInsts dom arg then
                    pushIssueUnique acc issue
                    found := true
            curType := body.instantiate1 arg
          | _ => break
  | _ => pure ()

/-- Whether a declaration is a public user-facing declaration to audit.
Does NOT exempt user-choosable names like `eq_1` or `proof_123`. -/
def isAuditablePublicDecl (ci : ConstantInfo) : Bool :=
  ci.kind ∈ ["theorem", "def", "opaque", "inductive", "constructor"]
    && !isPrivateName ci.name
    && (match ci.name with | .str _ "_unsafe_rec" => false | _ => true)

/-- Audit all public declarations in `decls` against `baseEnv` (the clean environment of imports)
and optionally `initEnv` (the clean `Init` environment, catching cross-file overrides of core
instances such as `OfNat Nat`). Also returns clean-environment renderings of public theorems. -/
def auditDeclarations (baseEnv replayedEnv : Environment) (initEnv? : Option Environment)
    (decls : Std.HashMap Name Info) :
    IO (Array AuditIssue × Nat × Array AuditedTheoremSummary) := do
  let mut refs : Array RefCtx := #[{ env := baseEnv }]
  if let some initEnv := initEnv? then
    refs := refs.push { env := initEnv }
  let mut allIssues : Array AuditIssue := #[]
  let mut checkedCount : Nat := 0
  let mut publicTheorems : Array AuditedTheoremSummary := #[]
  let mut ngen : NameGenerator := { namePrefix := `_safe_verify_audit }
  for (_, info) in decls do
    let ci := info.constInfo
    if isAuditablePublicDecl ci then
      checkedCount := checkedCount + 1
      if ci.kind == "theorem" then
        let renderedType ← formatExpr replayedEnv {} #[] ngen ci.type (explicit := false)
        publicTheorems := publicTheorems.push {
          name := ci.name
          type := renderedType
          axioms := info.axioms
        }
      let acc ← IO.mkRef (#[] : Array AuditIssue)
      let ((), ngen') ←
        try
          runMetaOn replayedEnv {} #[] ngen do
            scanTypeExpr ci.name baseEnv replayedEnv refs ci.type acc
        catch e =>
          pushIssueUnique acc (.inconclusiveCheck ci.name s!"audit traversal failed: {e}")
          pure ((), ngen)
      ngen := ngen'
      let declIssues ← acc.get
      for issue in declIssues do
        unless allIssues.contains issue do
          allIssues := allIssues.push issue
  return (allIssues, checkedCount, publicTheorems)

end SafeVerify
