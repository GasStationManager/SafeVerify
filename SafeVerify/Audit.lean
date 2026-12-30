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
  /-- A non-`Prop` private constant appears directly in the type of a public declaration. -/
  | privateInPublicType
      (declName : Name)
      (privateConst : Name)
deriving Inhabited, ToJson

instance : ToString AuditIssue where
  toString
    | .nonCanonicalInstance declName classType actualInst canonInst =>
      s!"non-canonical instance in type of '{declName}' for [{classType}]:\n" ++
      s!"  statement uses:     {actualInst}\n" ++
      s!"  canonical imported: {canonInst}"
    | .privateInPublicType declName privConst =>
      s!"private constant '{privConst}' appears in public declaration type of '{declName}'"

/-- Outcome of auditing a single `.olean` file. -/
structure AuditReport where
  file : String
  checkedDeclarations : Nat
  axiomViolations : Array (Name × Array Name) := #[]
  statementIssues : Array AuditIssue := #[]
deriving Inhabited, ToJson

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

/-- Run a `MetaM` computation on a given environment and local context. -/
private def runMetaOn {α : Type} (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (x : MetaM α) : IO α := do
  let opts : Options := {}
  let coreCtx : Core.Context := {
    fileName := "<audit>"
    fileMap := default
    options := opts
    maxRecDepth := maxRecDepth.get opts
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  let metaCtx : Meta.Context := { lctx := lctx, localInstances := localInsts }
  (x.run' metaCtx {}).toIO' coreCtx coreState

/-- Check whether `instTy` is a `Prop`, `Decidable*`, or has a `Subsingleton` instance in `env`.
Any two instances of such classes are provably equal, so differing instances cannot alter truth. -/
private def isSubsingletonOrProp (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (instTy : Expr) : IO Bool := do
  try
    runMetaOn env lctx localInsts do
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
  catch _ =>
    return false

/-- Attempt to synthesize a canonical instance for `instTy` in `env`. -/
private def trySynthInstance (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (instTy : Expr) : IO (Option Expr) := do
  try
    runMetaOn env lctx localInsts do
      synthInstance? instTy
  catch _ =>
    return none

/-- Pretty-print an expression in `env` (optionally with `pp.explicit`). -/
private def formatExpr (env : Environment) (lctx : LocalContext) (localInsts : LocalInstances)
    (e : Expr) (explicit : Bool := false) : IO String := do
  try
    runMetaOn env lctx localInsts do
      withOptions (fun o => if explicit then o.setBool `pp.explicit true else o) do
        let fmt ← ppExpr e
        return fmt.pretty
  catch _ =>
    return toString e

/-- Check definitional equality of two expressions in `env` under `lctx`. -/
private def isDefEqInEnv (env : Environment) (lctx : LocalContext) (localInsts : LocalInstances)
    (e1 e2 : Expr) : IO Bool := do
  match Kernel.isDefEq env lctx e1 e2 with
  | .ok b => return b
  | .error _ =>
    try
      runMetaOn env lctx localInsts do
        withTransparency .all (isDefEq e1 e2)
    catch _ =>
      return false

/-- Check a single instance argument `arg : instTy` against a clean reference environment `refEnv`.
Returns `some issue` if `refEnv` synthesizes a canonical instance that is not defeq to `arg`. -/
private def checkInstanceAgainstRef (declName : Name) (refEnv replayedEnv : Environment)
    (refLCtx : LocalContext) (refLocalInsts : LocalInstances)
    (fullLCtx : LocalContext) (fullLocalInsts : LocalInstances)
    (instTy arg : Expr) : IO (Option AuditIssue) := do
  unless exprOnlyUsesEnv refEnv refLCtx instTy do
    return none
  if ← isSubsingletonOrProp refEnv refLCtx refLocalInsts instTy then
    return none
  let some canonInst ← trySynthInstance refEnv refLCtx refLocalInsts instTy
    | return none
  let eq ← isDefEqInEnv replayedEnv fullLCtx fullLocalInsts canonInst arg
  if eq then
    return none
  let classStr ← formatExpr replayedEnv fullLCtx fullLocalInsts instTy (explicit := false)
  let actualStr ← formatExpr replayedEnv fullLCtx fullLocalInsts arg (explicit := true)
  let canonStr ← formatExpr refEnv refLCtx refLocalInsts canonInst (explicit := true)
  return some (.nonCanonicalInstance declName classStr actualStr canonStr)

/-- Collect all unique constant names (including projection structure names) occurring in `e`. -/
private partial def collectExprConsts (e : Expr) (acc : Std.HashSet Name := {}) : Std.HashSet Name :=
  match e with
  | .const c _ => acc.insert c
  | .app f a => collectExprConsts a (collectExprConsts f acc)
  | .lam _ t b _ => collectExprConsts b (collectExprConsts t acc)
  | .forallE _ t b _ => collectExprConsts b (collectExprConsts t acc)
  | .letE _ t v b _ => collectExprConsts b (collectExprConsts v (collectExprConsts t acc))
  | .mdata _ e => collectExprConsts e acc
  | .proj s _ e => collectExprConsts e (acc.insert s)
  | _ => acc

/-- Check whether any non-`Prop` private constant appears in the type of public declaration `ci`. -/
private def checkPrivateInPublicType (replayedEnv : Environment) (ci : ConstantInfo) :
    IO (Array AuditIssue) := do
  let consts := collectExprConsts ci.type
  let mut issues : Array AuditIssue := #[]
  for c in consts do
    if isPrivateName c then
      let userName := privateToUserName c
      if !userName.isInternal && !userName.isInternalDetail then
        if let some refCi := replayedEnv.find? c then
          -- Allow private proofs of `Prop` (e.g., private lemmas inside `Fin`/`Subtype` proofs),
          -- since proof irrelevance ensures they cannot alter the mathematical statement.
          let isProofProp ←
            match refCi with
            | .thmInfo _ => pure true
            | _ =>
              try
                runMetaOn replayedEnv {} #[] (isProp refCi.type)
              catch _ =>
                pure false
          unless isProofProp do
            issues := issues.push (.privateInPublicType ci.name c)
  return issues

/-- Reference environment paired with its compatible local context and local instances. -/
private structure RefCtx where
  env : Environment
  lctx : LocalContext := {}
  localInsts : LocalInstances := #[]

/-- Extend a `RefCtx` with a local declaration if its type only uses constants/fvars in `ref`. -/
private def RefCtx.extendDecl (ref : RefCtx) (fvarId : FVarId) (userName : Name)
    (type : Expr) (bi : BinderInfo) : IO RefCtx := do
  if exprOnlyUsesEnv ref.env ref.lctx type then
    let lctx' := ref.lctx.mkLocalDecl fvarId userName type bi
    let className? ←
      try
        runMetaOn ref.env ref.lctx ref.localInsts (isClass? type)
      catch _ =>
        pure none
    let localInsts' :=
      match className? with
      | some c => ref.localInsts.push { className := c, fvar := mkFVar fvarId }
      | none => ref.localInsts
    return { ref with lctx := lctx', localInsts := localInsts' }
  else
    return ref

/-- Extend a `RefCtx` with a `let` declaration if its type and value only use `ref`. -/
private def RefCtx.extendLet (ref : RefCtx) (fvarId : FVarId) (userName : Name)
    (type val : Expr) (nonDep : Bool) : IO RefCtx := do
  if exprOnlyUsesEnv ref.env ref.lctx type && exprOnlyUsesEnv ref.env ref.lctx val then
    let lctx' := ref.lctx.mkLetDecl fvarId userName type val nonDep
    let className? ←
      try
        runMetaOn ref.env ref.lctx ref.localInsts (isClass? type)
      catch _ =>
        pure none
    let localInsts' :=
      match className? with
      | some c => ref.localInsts.push { className := c, fvar := mkFVar fvarId }
      | none => ref.localInsts
    return { ref with lctx := lctx', localInsts := localInsts' }
  else
    return ref

/-- Walk `e` inside `MetaM` on `replayedEnv`, checking every `instImplicit` argument against
each reference environment in `refs`. -/
private partial def scanTypeInstances (declName : Name) (replayedEnv : Environment)
    (refs : Array RefCtx) (e : Expr) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  match e with
  | .forallE n d b bi =>
    scanTypeInstances declName replayedEnv refs d acc
    withLocalDecl n bi d fun fvar => do
      let refs' ← refs.mapM (·.extendDecl fvar.fvarId! n d bi)
      scanTypeInstances declName replayedEnv refs' (b.instantiate1 fvar) acc
  | .lam n d b bi =>
    scanTypeInstances declName replayedEnv refs d acc
    withLocalDecl n bi d fun fvar => do
      let refs' ← refs.mapM (·.extendDecl fvar.fvarId! n d bi)
      scanTypeInstances declName replayedEnv refs' (b.instantiate1 fvar) acc
  | .letE n t v b nonDep =>
    scanTypeInstances declName replayedEnv refs t acc
    scanTypeInstances declName replayedEnv refs v acc
    withLetDecl n t v fun fvar => do
      let refs' ← refs.mapM (·.extendLet fvar.fvarId! n t v nonDep)
      scanTypeInstances declName replayedEnv refs' (b.instantiate1 fvar) acc
  | .mdata _ inner =>
    scanTypeInstances declName replayedEnv refs inner acc
  | .proj _ _ inner =>
    scanTypeInstances declName replayedEnv refs inner acc
  | .app .. =>
    e.withApp fun fn args => do
      scanTypeInstances declName replayedEnv refs fn acc
      for arg in args do
        scanTypeInstances declName replayedEnv refs arg acc
      let fnType? ←
        try
          some <$> inferType fn
        catch _ =>
          pure none
      if let some fnType := fnType? then
        let lctx ← getLCtx
        let localInsts ← getLocalInstances
        let mut curType := fnType
        for arg in args do
          curType ← whnf curType
          match curType with
          | .forallE _ dom body bi =>
            if bi.isInstImplicit then
              -- Check against reference environments in order (stop at first mismatch for this site)
              let mut found := false
              for ref in refs do
                unless found do
                  if let some issue ← checkInstanceAgainstRef declName ref.env replayedEnv
                      ref.lctx ref.localInsts lctx localInsts dom arg then
                    acc.modify (·.push issue)
                    found := true
            curType := body.instantiate1 arg
          | _ => break
  | _ => pure ()

/-- Whether a declaration name represents a user-facing public declaration to audit. -/
def isAuditablePublicDecl (ci : ConstantInfo) : Bool :=
  ci.kind ∈ ["theorem", "def", "opaque", "inductive", "constructor"]
    && !isPrivateName ci.name
    && !ci.name.isInternal
    && !ci.name.isInternalDetail

/-- Audit all public declarations in `decls` against `baseEnv` (the clean environment of imports)
and optionally `initEnv` (the clean `Init` environment, catching cross-file overrides of core
instances such as `OfNat Nat`). -/
def auditDeclarations (baseEnv replayedEnv : Environment) (initEnv? : Option Environment)
    (decls : Std.HashMap Name Info) : IO (Array AuditIssue × Nat) := do
  let mut refs : Array RefCtx := #[{ env := baseEnv }]
  if let some initEnv := initEnv? then
    refs := refs.push { env := initEnv }
  let mut allIssues : Array AuditIssue := #[]
  let mut checkedCount : Nat := 0
  for (_, info) in decls do
    let ci := info.constInfo
    if isAuditablePublicDecl ci then
      checkedCount := checkedCount + 1
      -- 1. Check for non-Prop private constants leaking into public declaration types
      let privIssues ← checkPrivateInPublicType replayedEnv ci
      allIssues := allIssues ++ privIssues
      -- 2. Check for non-canonical typeclass instances in declaration types
      let acc ← IO.mkRef (#[] : Array AuditIssue)
      runMetaOn replayedEnv {} #[] do
        scanTypeInstances ci.name replayedEnv refs ci.type acc
      let instIssues ← acc.get
      allIssues := allIssues ++ instIssues
  return (allIssues, checkedCount)

end SafeVerify
