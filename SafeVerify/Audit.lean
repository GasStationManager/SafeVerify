import Lean
import SafeVerify.Types
import SafeVerify.Printing

open Lean Meta

namespace SafeVerify

/-- Statement-hygiene issues detected when auditing a public declaration. -/
inductive AuditIssue where
  /-- A typeclass instance argument in a public declaration is not definitionally equal
  to the canonical instance synthesized in a clean imported environment. -/
  | nonCanonicalInstance
      (declName : Name)
      (classType : String)
      (actualInstance : String)
      (canonicalInstance : String)
  /-- A non-`Prop`, non-`Subsingleton` imported typeclass on imported carrier types has no
  canonical instance in the imported environment, yet the declaration supplies an unregistered
  instance (file-local, `let`-bound, raw class constructor, or non-instance combinator). -/
  | unexpectedInstanceForImportedTypes
      (declName : Name)
      (classType : String)
      (actualInstance : String)
  /-- A non-`Prop` private constant appears in a mathematically relevant (non-proof) position
  in a public declaration's type (or `Prop`/`Type`-valued specification `def` body). -/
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
      s!"non-canonical instance in '{declName}' for [{classType}]:\n" ++
      s!"  statement uses:     {actualInst}\n" ++
      s!"  canonical imported: {canonInst}"
    | .unexpectedInstanceForImportedTypes declName classType actualInst =>
      s!"unexpected instance in '{declName}' for [{classType}] (no canonical instance in imported environment):\n" ++
      s!"  statement uses: {actualInst}"
    | .privateInPublicType declName privConst =>
      s!"private constant '{privConst}' appears in public declaration '{declName}'"
    | .inconclusiveCheck declName reason =>
      s!"inconclusive audit check on '{declName}': {reason}"

/-- Trusted rendering of an audited public theorem's type in the `loadExts := false` replayed
environment (without any custom notations/unexpanders defined by the audited file or imports). -/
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

/-- Strip leading `forallE` binders and return the codomain body. -/
private def forallCodomain : Expr → Expr
  | .forallE _ _ b _ => forallCodomain b
  | e => e

/-- Whether a `forallE` type has at least one binder whose domain is headed by `headConst`. -/
private def hasBinderOfTypeHead (ty : Expr) (headConst : Name) : Bool :=
  match ty with
  | .forallE _ d b _ => d.isAppOf headConst || hasBinderOfTypeHead b headConst
  | _ => false

/-- Returns `true` iff `(name, ci)` is a compiler-generated `_unsafe_rec` runtime shim for an
actual non-partial (`safe`) recursive definition `parent` present in `consts` with matching type
and level parameters, and whose body is genuinely self-referential. -/
def isCompilerUnsafeRecFor (consts : Name → Option ConstantInfo) (name : Name)
    (ci : ConstantInfo) : Bool :=
  match name, ci with
  | .str parent "_unsafe_rec", .defnInfo d =>
    if parent == .anonymous || d.safety != .partial then
      false
    else
      match consts parent with
      | some (.defnInfo parentDef) =>
        parentDef.safety == .safe
          && d.levelParams == parentDef.levelParams
          && d.type == parentDef.type
          && d.value.getUsedConstants.contains name
      | _ => false
  | _, _ => false

/-- Whether `indName` is a single-constructor, zero-index inductive (i.e. a `structure`/`class`)
declared in `consts`. -/
private def isLocalStructure (consts : Name → Option ConstantInfo) (indName : Name) : Bool :=
  match consts indName with
  | some (.inductInfo ind) => ind.ctors.length == 1 && ind.numIndices == 0 && !ind.isRec
  | _ => false

/-- Returns `true` iff `(name, ci)` is a compiler-generated structure/class helper
(`._flat_ctor`, `._inherited_default`, `._default`, `.noConfusion`, or a parent-class
projection taking a receiver of type `parent ...` on a local single-constructor structure).
These declarations are STILL fully audited — this flag only permits pure `.cdecl` field
packing (never `OfNat.mk`, never lambdas) on abstract `.cdecl` type variables `{R : Type u}`. -/
private def isCompilerStructHelperFor (consts : Name → Option ConstantInfo) (name : Name)
    (ci : ConstantInfo) (isSpec : Bool) : Bool :=
  match name, ci with
  | .str ctor "_flat_ctor", .defnInfo d =>
    d.safety == .safe && !isSpec &&
      match consts ctor with
      | some (.ctorInfo ctorInfo) =>
        isLocalStructure consts ctorInfo.induct
          && (forallCodomain d.type).isAppOf ctorInfo.induct
      | _ => false
  | .str (.str parent _) "_inherited_default", .defnInfo d =>
    d.safety == .safe && !isSpec && isLocalStructure consts parent
  | .str (.str parent _) "_default", .defnInfo d =>
    d.safety == .safe && isLocalStructure consts parent
  | .str ctor "noConfusion", .defnInfo d =>
    d.safety == .safe &&
      match consts ctor with
      | some (.ctorInfo ctorInfo) => isLocalStructure consts ctorInfo.induct
      | _ => false
  | .str parent _, .defnInfo d =>
    d.safety == .safe && !isSpec && isLocalStructure consts parent
      && hasBinderOfTypeHead d.type parent
  | _, _ => false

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

/-- Check whether `e` depends on any `fvar` in `fullLCtx` that is absent from `refLCtx`. -/
private partial def exprDependsOnExcludedFVar (fullLCtx refLCtx : LocalContext) : Expr → Bool
  | .fvar id => fullLCtx.contains id && !refLCtx.contains id
  | .app f a => exprDependsOnExcludedFVar fullLCtx refLCtx f || exprDependsOnExcludedFVar fullLCtx refLCtx a
  | .lam _ t b _ => exprDependsOnExcludedFVar fullLCtx refLCtx t || exprDependsOnExcludedFVar fullLCtx refLCtx b
  | .forallE _ t b _ => exprDependsOnExcludedFVar fullLCtx refLCtx t || exprDependsOnExcludedFVar fullLCtx refLCtx b
  | .letE _ t v b _ =>
    exprDependsOnExcludedFVar fullLCtx refLCtx t ||
    exprDependsOnExcludedFVar fullLCtx refLCtx v ||
    exprDependsOnExcludedFVar fullLCtx refLCtx b
  | .mdata _ e => exprDependsOnExcludedFVar fullLCtx refLCtx e
  | .proj _ _ e => exprDependsOnExcludedFVar fullLCtx refLCtx e
  | _ => false

/-- Check whether `e` depends on any `.ldecl` (`let`/`have`) free variable in `lctx`. -/
private partial def exprDependsOnLDecl (lctx : LocalContext) : Expr → Bool
  | .fvar id =>
    match lctx.find? id with
    | some (.ldecl ..) => true
    | _ => false
  | .app f a => exprDependsOnLDecl lctx f || exprDependsOnLDecl lctx a
  | .lam _ t b _ => exprDependsOnLDecl lctx t || exprDependsOnLDecl lctx b
  | .forallE _ t b _ => exprDependsOnLDecl lctx t || exprDependsOnLDecl lctx b
  | .letE _ t v b _ =>
    exprDependsOnLDecl lctx t || exprDependsOnLDecl lctx v || exprDependsOnLDecl lctx b
  | .mdata _ e => exprDependsOnLDecl lctx e
  | .proj _ _ e => exprDependsOnLDecl lctx e
  | _ => false

/-- Check whether `e` depends on a `.cdecl` type variable (`{R : Type u}`) in `lctx`. -/
private partial def exprDependsOnTypeVarCDecl (lctx : LocalContext) : Expr → Bool
  | .fvar id =>
    match lctx.find? id with
    | some (.cdecl _ _ _ ty _ _) => ty.isSort
    | _ => false
  | .app f a => exprDependsOnTypeVarCDecl lctx f || exprDependsOnTypeVarCDecl lctx a
  | .lam _ t b _ => exprDependsOnTypeVarCDecl lctx t || exprDependsOnTypeVarCDecl lctx b
  | .forallE _ t b _ => exprDependsOnTypeVarCDecl lctx t || exprDependsOnTypeVarCDecl lctx b
  | .letE _ t v b _ =>
    exprDependsOnTypeVarCDecl lctx t || exprDependsOnTypeVarCDecl lctx v || exprDependsOnTypeVarCDecl lctx b
  | .mdata _ e => exprDependsOnTypeVarCDecl lctx e
  | .proj _ _ e => exprDependsOnTypeVarCDecl lctx e
  | _ => false

/-- If `e` is a pure structure projection function (`fun p₁ ... pₖ₋₁ (self : S ...) => .proj S idx self`),
returns `some k` (the exact total number of leading lambdas, so the receiver is at index `k - 1`). -/
private partial def pureProjLamDepth (e : Expr) (depth : Nat := 0) : Option Nat :=
  match e with
  | .lam _ _ b _ => pureProjLamDepth b (depth + 1)
  | .proj _ _ (.bvar 0) => if depth > 0 then some depth else none
  | _ => none

/-- Check whether `e` is pure `.cdecl` field packing (class constructors other than `OfNat.mk`,
registered instances, and exact-arity pure structure projections applied solely to `.cdecl`
FVars / proof arguments / nested packings — never non-proof lambdas like `fun _ _ => True`
or `OfNat.mk z`). Used strictly inside `isCompilerStructHelperFor` on abstract `.cdecl` type variables. -/
private partial def isPureCDeclPacking (replayedEnv refEnv : Environment)
    (registeredInsts : Std.HashSet Name) (lctx : LocalContext) (e : Expr) : MetaM Bool := do
  if ← (try isProof e catch _ => pure false) then
    return true
  match e with
  | .mdata _ inner => isPureCDeclPacking replayedEnv refEnv registeredInsts lctx inner
  | .fvar id =>
    match lctx.find? id with
    | some (.cdecl ..) => return true
    | _ => return false
  | .proj _ _ struct =>
    isPureCDeclPacking replayedEnv refEnv registeredInsts lctx struct
  | .const c _ => return registeredInsts.contains c
  | .app .. =>
    e.withApp fun fn args => do
      match fn with
      | .const c _ =>
        let isPureProjAtExactArity :=
          match replayedEnv.find? c with
          | some (.defnInfo d) =>
            match pureProjLamDepth d.value with
            | some k => k > 0 && args.size == k
            | none => false
          | _ => false
        let okHead :=
          registeredInsts.contains c ||
            isPureProjAtExactArity ||
            (c != ``OfNat.mk &&
              match refEnv.find? c with
              | some (.ctorInfo ci) => isClass refEnv ci.induct
              | _ => false)
        unless okHead do
          return false
        for a in args do
          if ← (try isProof a catch _ => pure false) then
            continue
          match a with
          | .fvar id =>
            match lctx.find? id with
            | some (.cdecl ..) => continue
            | _ => return false
          | .lit _ => continue
          | .const k _ =>
            unless refEnv.contains k do return false
          | _ =>
            if a.isSort then
              continue
            else
              unless ← isPureCDeclPacking replayedEnv refEnv registeredInsts lctx a do
                return false
        return true
      | _ => return false
  | _ => return false

/-- Collect all registered global and scoped instance names from `Meta.instanceExtension` in `env`. -/
private def collectRegisteredInstances (env : Environment) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  let extState := Meta.instanceExtension.ext.getState env
  for (_, entries) in extState.scopedEntries.map.toList do
    for entry in entries do
      if let some n := entry.globalName? then
        s := s.insert n
  let activeState := Meta.instanceExtension.getState env
  for (n, _) in activeState.instanceNames.toList do
    s := s.insert n
  return s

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

/-- Check whether `instTy` is a `Prop`, `Decidable*`, `WellFoundedRelation`, or has a
`Subsingleton` instance in `env`. -/
private def isExemptOrSubsingleton (env : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (ngen : NameGenerator) (instTy : Expr) :
    IO (Except String Bool × NameGenerator) := do
  try
    let (res, ngen') ← runMetaOn env lctx localInsts ngen do
      if ← isProp instTy then
        return true
      if (← whnf instTy).isAppOf ``WellFoundedRelation then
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

/-- Weak-head reduce expressions that still reference file-local constants or `let` bindings,
unfolding file-local definitions, auxiliary recursors (`Nat.brecOn`), imported `abbrev`s
(`Prod.fst`), and core `Init` combinators (`Function.const`, `id`, `ite`, `dite`), while
NEVER unfolding imported semireducible type synonyms (`Matrix`, `OrderDual`, `Lex`, `Additive`,
`Multiplicative`, `ZMod`, `SetLike.coe`). -/
private partial def whnfLocal (fileBaseEnv : Environment) (e : Expr) : MetaM Expr := do
  Core.checkSystem "SafeVerify.Audit.whnfLocal"
  let lctx ← getLCtx
  if exprOnlyUsesEnv fileBaseEnv lctx e && !exprDependsOnLDecl lctx e then
    return e
  let e := e.headBeta
  match e with
  | .mdata _ inner => whnfLocal fileBaseEnv inner
  | .letE _ _ v b _ => whnfLocal fileBaseEnv (b.instantiate1 v)
  | .proj s idx struct =>
    let struct' ← whnfLocal fileBaseEnv struct
    let e' := Expr.proj s idx struct'
    if let some reduced ← withTransparency .all (reduceProj? e') then
      whnfLocal fileBaseEnv reduced
    else
      return e'
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .fvar id =>
      if let some (.ldecl _ _ _ _ val ..) := lctx.find? id then
        return ← whnfLocal fileBaseEnv (mkAppN val args)
      return e
    | .const c lvls =>
      if let some reduced ← withTransparency .all (reduceRecMatcher? e) then
        return ← whnfLocal fileBaseEnv reduced
      let env ← getEnv
      if let some (.defnInfo d) := env.find? c then
        let mayUnfold :=
          d.safety == .safe &&
            (!fileBaseEnv.contains c
              || isAuxRecursor env c
              || d.hints == .abbrev)
        if mayUnfold then
          let unfolded := mkAppN (d.value.instantiateLevelParams d.levelParams lvls) args
          return ← whnfLocal fileBaseEnv unfolded
      return e
    | _ =>
      if !args.isEmpty then
        let fn' ← whnfLocal fileBaseEnv fn
        if fn' != fn then
          return ← whnfLocal fileBaseEnv (mkAppN fn' args)
      return e

/-- Fully normalize file-local transparent aliases, projections, `match`es, combinators, and
recursive definitions inside `e`, leaving imported semireducible type synonyms (`Matrix`,
`OrderDual`, `ZMod`, etc.) untouched. -/
private def normalizeLocalExpr (fileBaseEnv : Environment) (e : Expr) : MetaM Expr := do
  Meta.transform e
    (pre := fun sub => do
      let lctx ← getLCtx
      if exprOnlyUsesEnv fileBaseEnv lctx sub && !exprDependsOnLDecl lctx sub then
        return .done sub
      let sub' ← whnfLocal fileBaseEnv sub
      if sub' != sub then
        return .visit sub'
      return .continue)
    (post := fun sub => do
      let lctx ← getLCtx
      let subBeta := sub.headBeta
      if exprOnlyUsesEnv fileBaseEnv lctx subBeta && !exprDependsOnLDecl lctx subBeta then
        return .done subBeta
      let sub' ← whnfLocal fileBaseEnv subBeta
      if sub' != sub then
        return .visit sub'
      return .done subBeta)

/-- Whether `ty` is a `Sort` or a type constructor returning a `Sort` (e.g. `Type`, `Type → Type`). -/
private def returnsSort (ty : Expr) : MetaM Bool := do
  forallTelescopeReducing ty fun _ body => do
    let body ← whnf body
    return body.isSort

/-- Temporary binder info tracked while descending into `.forallE`/`.lam` inside
`abstractLocalIndicesGo`, recording both the binder's FVarId and its abstracted domain type
in `refEnv` so abstracted subterms depending on it are closed cleanly with lambdas/foralls. -/
private structure TempBinder where
  fvarId : FVarId
  userName : Name
  absDomain : Expr
  bi : BinderInfo

private partial def abstractLocalIndicesGo (fileBaseEnv refEnv : Environment)
    (allowSortAbstraction : Bool) (lctxRef : IO.Ref LocalContext)
    (substRef : IO.Ref (Array (FVarId × Expr)))
    (memoRef : IO.Ref (Std.HashMap Expr FVarId))
    (tempBinders : Array TempBinder) (sub : Expr) : MetaM Expr := do
  let curLCtx ← lctxRef.get
  if exprOnlyUsesEnv refEnv curLCtx sub then
    return sub
  let tryAbstract (e : Expr) : MetaM (Option Expr) := do
    if e.hasLooseBVars then
      return none
    -- Identify which temporary binders `e` actually depends on
    let depBinders := tempBinders.filter (fun tb => e.containsFVar tb.fvarId)
    let depFVars := depBinders.map (fun tb => mkFVar tb.fvarId)
    let closedVal ←
      if depBinders.isEmpty then
        pure e
      else
        mkLambdaFVars depFVars e
    if let some existingFv := (← memoRef.get).get? closedVal then
      return some (mkAppN (mkFVar existingFv) depFVars)
    let lctx ← lctxRef.get
    -- Build top-level `baseLCtx` excluding temporary binders so the newly minted FVar's type
    -- is strictly closed over outer FVars only (preventing dangling FVar leaks into `substRef`).
    let tempIds : Std.HashSet FVarId :=
      tempBinders.foldl (init := {}) fun s tb => s.insert tb.fvarId
    let ty? ←
      try
        let ty ← inferType e
        let normTy ← normalizeLocalExpr fileBaseEnv ty
        if !allowSortAbstraction && (← returnsSort normTy) then
          pure none
        else
          -- In Pass 2 (`allowSortAbstraction := true`), recursively abstract local types inside
          -- `normTy` (e.g. `mySub : Subsemiring (Tag → ℕ)` → `Subsemiring (_auditTag → ℕ)` and
          -- `MyPred1 : (Tag → ℕ) → Prop` → `(_auditTag → ℕ) → Prop`).
          let absNormTy ←
            if allowSortAbstraction then
              abstractLocalIndicesGo fileBaseEnv refEnv true lctxRef substRef memoRef tempBinders normTy
            else
              pure normTy
          let mut closedTy := absNormTy
          for tb in depBinders.reverse do
            closedTy := Expr.forallE tb.userName tb.absDomain (closedTy.abstract #[mkFVar tb.fvarId]) tb.bi
          pure (some closedTy)
      catch _ =>
        pure none
    if let some closedTy := ty? then
      -- Verify `closedTy` uses only `refEnv` constants and non-temporary FVars in `lctx`
      let mut baseLCtx : LocalContext := {}
      for decl in lctx do
        unless tempIds.contains decl.fvarId do
          baseLCtx := baseLCtx.addDecl decl
      if exprOnlyUsesEnv refEnv baseLCtx closedTy then
        let fv ← mkFreshFVarId
        -- Insert `fv` BEFORE temporary binders in `lctxRef` so it stays valid after they exit
        let mut newLCtx : LocalContext := {}
        let mut inserted := false
        for decl in lctx do
          if !inserted && tempIds.contains decl.fvarId then
            newLCtx := newLCtx.mkLocalDecl fv `_auditIdx closedTy .default
            inserted := true
          newLCtx := newLCtx.addDecl decl
        if !inserted then
          newLCtx := newLCtx.mkLocalDecl fv `_auditIdx closedTy .default
        lctxRef.set newLCtx
        substRef.modify (·.push (fv, closedVal))
        memoRef.modify (·.insert closedVal fv)
        return some (mkAppN (mkFVar fv) depFVars)
    return none
  let descendBinder (n : Name) (d b : Expr) (bi : BinderInfo) (isLam : Bool) : MetaM Expr := do
    let d' ← abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders d
    let b' ←
      if b.hasLooseBVars then
        withLocalDecl n bi d fun fvar => do
          let bInst := b.instantiate1 fvar
          let prevLCtx ← lctxRef.get
          let added := exprOnlyUsesEnv refEnv prevLCtx d'
          let tempBinders' :=
            if added then
              tempBinders.push { fvarId := fvar.fvarId!, userName := n, absDomain := d', bi := bi }
            else
              tempBinders
          if added then
            lctxRef.set (prevLCtx.mkLocalDecl fvar.fvarId! n d' bi)
          let bInst' ← abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders' bInst
          if added then
            let afterLCtx ← lctxRef.get
            let mut rebuilt : LocalContext := {}
            for decl in afterLCtx do
              if decl.fvarId != fvar.fvarId! then
                rebuilt := rebuilt.addDecl decl
            lctxRef.set rebuilt
          return bInst'.abstract #[fvar]
      else
        abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders b
    let res := if isLam then Expr.lam n d' b' bi else Expr.forallE n d' b' bi
    let curLCtx' ← lctxRef.get
    if exprOnlyUsesEnv refEnv curLCtx' res then
      return res
    if let some fvExpr ← tryAbstract sub then
      return fvExpr
    return res
  match sub with
  | .forallE n d b bi => descendBinder n d b bi (isLam := false)
  | .lam n d b bi => descendBinder n d b bi (isLam := true)
  | .app .. =>
    let headInRef := exprOnlyUsesEnv refEnv curLCtx sub.getAppFn
    if headInRef then
      let sub' ← sub.withApp fun fn args => do
        let args' ← args.mapM (abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders)
        return mkAppN fn args'
      let curLCtx' ← lctxRef.get
      if exprOnlyUsesEnv refEnv curLCtx' sub' then
        return sub'
      if let some fvExpr ← tryAbstract sub then
        return fvExpr
      return sub'
    else
      if let some fvExpr ← tryAbstract sub then
        return fvExpr
      sub.withApp fun fn args => do
        let fn' ← abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders fn
        let args' ← args.mapM (abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders)
        return mkAppN fn' args'
  | .mdata m inner =>
    return .mdata m (← abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef tempBinders inner)
  | _ =>
    if let some fvExpr ← tryAbstract sub then
      return fvExpr
    return sub

/-- Abstract minimal non-`refEnv` subexpressions inside `e`'s arguments into deduplicated fresh
free variables whose types are valid in `(refEnv, refLCtx)`. -/
private def abstractLocalIndices (fileBaseEnv refEnv : Environment) (refLCtx : LocalContext)
    (allowSortAbstraction : Bool) (e : Expr) :
    MetaM (Expr × LocalContext × Array (FVarId × Expr)) := do
  let lctxRef ← IO.mkRef refLCtx
  let substRef ← IO.mkRef (#[] : Array (FVarId × Expr))
  let memoRef ← IO.mkRef ({} : Std.HashMap Expr FVarId)
  let e' ← e.withApp fun fn args => do
    let args' ← args.mapM (abstractLocalIndicesGo fileBaseEnv refEnv allowSortAbstraction lctxRef substRef memoRef #[])
    return mkAppN fn args'
  return (e', ← lctxRef.get, ← substRef.get)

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

/-- Pretty-print an expression in `replayedEnv` (`loadExts := false`, so no imported `[init]`
delaborators or custom notations are invoked). -/
private def formatExpr (replayedEnv : Environment) (lctx : LocalContext)
    (localInsts : LocalInstances) (ngen : NameGenerator) (e : Expr)
    (explicit : Bool := false) : IO String := do
  try
    let (str, _) ← runMetaOn replayedEnv lctx localInsts ngen do
      withOptions (fun o => if explicit then o.setBool `pp.explicit true else o) do
        let fmt ← ppExpr e
        return fmt.pretty
    return str
  catch _ =>
    return toString e

/-- Push an `AuditIssue` if not already present (deduplication). -/
private def pushIssueUnique (acc : IO.Ref (Array AuditIssue)) (issue : AuditIssue) : IO Unit := do
  acc.modify fun arr => if arr.contains issue then arr else arr.push issue

/-- Reference environment paired with its registered instances, compatible local context,
and local instances. -/
private structure RefCtx where
  env : Environment
  registeredInsts : Std.HashSet Name
  /-- `true` for the secondary clean `Init` reference environment (which only checks overrides
  of existing `Init` instances and never flags missing instances for Mathlib/user types). -/
  isInitOnly : Bool := false
  lctx : LocalContext := {}
  localInsts : LocalInstances := #[]

/-- Bottom-up reduction of non-`refEnv` subexpressions via `Kernel.whnf`, keeping a reduced
subexpression ONLY when reduction completely eliminates all non-`refEnv` constants (e.g.
`List.headD [Nat] Dummy` → `Nat`, `Option.elim (some Nat) Dummy id` → `Nat`, `ite True Nat Tag` → `Nat`,
`OrderDual (List.headD [Nat] Dummy)` → `OrderDual Nat`, `List (List.headD [Nat] Dummy)` → `List Nat`),
while leaving semireducible type synonyms over local types (`Matrix Tag Tag ℕ`, `OrderDual (Fin w.n)`)
untouched because `Tag`/`w` does not vanish. -/
private partial def reduceEliminableLocalArgs (replayedEnv refEnv : Environment)
    (refLCtx fullLCtx : LocalContext) (e : Expr) : Expr :=
  if exprOnlyUsesEnv refEnv refLCtx e then
    e
  else
    let e' :=
      match e with
      | .mdata m inner =>
        .mdata m (reduceEliminableLocalArgs replayedEnv refEnv refLCtx fullLCtx inner)
      | .proj s i struct =>
        .proj s i (reduceEliminableLocalArgs replayedEnv refEnv refLCtx fullLCtx struct)
      | .forallE n d b bi =>
        if !b.hasLooseBVars then
          .forallE n
            (reduceEliminableLocalArgs replayedEnv refEnv refLCtx fullLCtx d)
            (reduceEliminableLocalArgs replayedEnv refEnv refLCtx fullLCtx b)
            bi
        else
          e
      | .app .. =>
        e.withApp fun fn args =>
          let fn' := reduceEliminableLocalArgs replayedEnv refEnv refLCtx fullLCtx fn
          let args' := args.map (reduceEliminableLocalArgs replayedEnv refEnv refLCtx fullLCtx)
          mkAppN fn' args'
      | _ => e
    if exprOnlyUsesEnv refEnv refLCtx e' then
      e'
    else
      match Kernel.whnf replayedEnv fullLCtx e' with
      | .ok reduced =>
        if exprOnlyUsesEnv refEnv refLCtx reduced then reduced else e'
      | .error _ => e'

/-- Whether `dom` is an imported class applied directly to a bare file-local type (not in
`refEnv`), e.g. `BEq Tag`, `DecidableEq Tag`, `Fintype Tag` (as opposed to `BEq (List Tag)`). -/
private def isClassOnBareLocalType (refEnv : Environment) (lctx : LocalContext) (dom : Expr) : Bool :=
  dom.withApp fun _ args =>
    args.any fun a =>
      match a.getAppFn with
      | .const c _ => !refEnv.contains c
      | .fvar id => !lctx.contains id
      | _ => false

/-- Check whether `e` is a legitimate unregistered instance expression:
- A class-typed or `instImplicit` `.cdecl` free variable (e.g. `[MyAlgebra α]` or `(toAdd : Add α)`)
- A structure projection of a legitimate class binder (or, when `hasAbstractTypeVar` is `true`,
  a direct / exact-arity projection of a `.cdecl` structure parameter such as `MyHolder.inst`)
- A registered global/scoped instance combinator in `refEnv` whose non-`Prop`, non-`Decidable`,
  non-`Subsingleton`, non-bare-local-type `instImplicit` arguments are recursively legitimate. -/
private partial def isLegitUnregisteredInstance (fileBaseEnv replayedEnv refEnv : Environment)
    (registeredInsts : Std.HashSet Name) (refLCtx lctx : LocalContext)
    (hasAbstractTypeVar : Bool) (e : Expr) : MetaM Bool := do
  match e with
  | .mdata _ inner =>
    isLegitUnregisteredInstance fileBaseEnv replayedEnv refEnv registeredInsts refLCtx lctx
      hasAbstractTypeVar inner
  | .fvar id =>
    match lctx.find? id with
    | some (.cdecl _ _ _ ty bi _) =>
      if bi.isInstImplicit then
        return true
      match (← whnf ty).getAppFn with
      | .const c _ => return isClass refEnv c
      | _ => return false
    | _ => return false
  | .proj _ _ struct =>
    if hasAbstractTypeVar then
      if let .fvar id := struct then
        if let some (.cdecl ..) := lctx.find? id then
          return true
    isLegitUnregisteredInstance fileBaseEnv replayedEnv refEnv registeredInsts refLCtx lctx
      hasAbstractTypeVar struct
  | .const c _ =>
    return registeredInsts.contains c
  | .app .. =>
    e.withApp fun fn args => do
      match fn with
      | .fvar id =>
        isLegitUnregisteredInstance fileBaseEnv replayedEnv refEnv registeredInsts refLCtx lctx
          hasAbstractTypeVar (.fvar id)
      | .const c _ =>
        if registeredInsts.contains c then
          let fnType? ←
            try
              some <$> inferType fn
            catch _ =>
              pure none
          let some fnType := fnType? | return false
          let mut curType := fnType
          for arg in args do
            curType ← whnf curType
            match curType with
            | .forallE _ dom body bi =>
              if bi.isInstImplicit then
                let argIsProof ←
                  try
                    isProof arg
                  catch _ =>
                    pure false
                unless argIsProof do
                  let domIsDec ←
                    try
                      forallTelescopeReducing dom fun _ b => do
                        return (← whnf b).isAppOf ``Decidable
                    catch _ =>
                      pure false
                  unless domIsDec do
                    -- Normalize local aliases inside `dom` before checking bare local types,
                    -- so `One N` (`N := Nat`) or `BEq MyListTag` (`MyListTag := List Tag`)
                    -- is never mistaken for a bare local type like `DecidableEq Tag`.
                    let domNorm ← normalizeLocalExpr fileBaseEnv dom
                    let domRed := reduceEliminableLocalArgs replayedEnv refEnv refLCtx lctx domNorm
                    unless isClassOnBareLocalType refEnv lctx domRed do
                      let (subRes, ngen') ←
                        if exprOnlyUsesEnv refEnv lctx domRed then
                          isExemptOrSubsingleton refEnv lctx #[] (← getNGen) domRed
                        else
                          pure (Except.ok false, ← getNGen)
                      setNGen ngen'
                      let isSub := match subRes with | .ok true => true | _ => false
                      unless isSub do
                        unless ← isLegitUnregisteredInstance fileBaseEnv replayedEnv refEnv
                            registeredInsts refLCtx lctx hasAbstractTypeVar arg do
                          return false
              curType := body.instantiate1 arg
            | _ => break
          return true
        else
          let env ← getEnv
          if let some (.defnInfo d) := env.find? c then
            if let some k := pureProjLamDepth d.value then
              if h : 0 < k ∧ args.size = k then
                let recv := args[k - 1]'(by omega)
                if hasAbstractTypeVar then
                  if let .fvar id := recv then
                    if let some (.cdecl ..) := lctx.find? id then
                      return true
                return ← isLegitUnregisteredInstance fileBaseEnv replayedEnv refEnv
                  registeredInsts refLCtx lctx hasAbstractTypeVar recv
          return false
      | _ => return false
  | _ => return false

/-- Whether any direct argument of `workInstTy` is a bare abstracted local FVar from `subst`
(e.g. `OfNat _auditTy 1` for a user-defined `MyUnit`, as opposed to `BEq (List _auditTy)` or
`OfNat (Matrix _auditTy _auditTy ℕ) 1` where every carrier is headed by an imported constructor). -/
private def hasBareAbstractedArg (subst : Array (FVarId × Expr)) (workInstTy : Expr) : Bool :=
  let substIds : Std.HashSet FVarId := subst.foldl (init := {}) fun s (fv, _) => s.insert fv
  workInstTy.withApp fun _ args =>
    args.any fun a =>
      match a with
      | .fvar id => substIds.contains id
      | _ => false

/-- Check a single instance argument `arg : instTy` against a clean reference environment `ref`.
Returns `some issue` if a mismatch, unexpected orphan instance, or inconclusive error occurs. -/
private def checkInstanceAgainstRef (declName : Name) (fileBaseEnv replayedEnv : Environment)
    (ref : RefCtx) (allowAbstractStructPacking : Bool)
    (fullLCtx : LocalContext) (fullLocalInsts : LocalInstances)
    (instTy arg : Expr) : MetaM (Option AuditIssue) := do
  -- Pass 0: Before unfolding file-local defs, try value-only abstraction on raw `instTy` so
  -- local definitions of imported non-`Sort` types (like `mySub : Subsemiring ℕ` or
  -- `mySub : Subsemiring (Tag → ℕ)` inside `OfNat (SetLike.coe mySub) 1`) are abstracted
  -- directly without losing their `Subsemiring` structure.
  let preAbs? : Option (Expr × LocalContext × Array (FVarId × Expr) × Bool) ←
    if exprOnlyUsesEnv ref.env ref.lctx instTy then
      pure (some (instTy, ref.lctx, #[], false))
    else
      match instTy.getAppFn with
      | .const c _ =>
        if ref.env.contains c then
          let (absTy0, absLCtx0, absSubst0) ←
            abstractLocalIndices fileBaseEnv ref.env ref.lctx (allowSortAbstraction := false) instTy
          if exprOnlyUsesEnv ref.env absLCtx0 absTy0 then
            pure (some (absTy0, absLCtx0, absSubst0, false))
          else
            -- Pass 0b: if `instTy` has imported carriers (not a bare local alias like `OfNat N 1`)
            -- and Sort+value abstraction directly synthesizes a canonical instance (e.g.
            -- `OfNat (SetLike.coe (mySub : Subsemiring (Tag → ℕ))) 1`), use it before unfolding `mySub`.
            let (absTy0b, absLCtx0b, absSubst0b) ←
              abstractLocalIndices fileBaseEnv ref.env ref.lctx (allowSortAbstraction := true) instTy
            if exprOnlyUsesEnv ref.env absLCtx0b absTy0b && !hasBareAbstractedArg absSubst0b absTy0b then
              let (probeRes, ngen') ← trySynthInstance ref.env absLCtx0b ref.localInsts (← getNGen) absTy0b
              setNGen ngen'
              match probeRes with
              | .ok (some _) => pure (some (absTy0b, absLCtx0b, absSubst0b, true))
              | _ => pure none
            else
              pure none
        else
          pure none
      | _ => pure none

  let (displayInstTy, workInstTy, workLCtx, subst, abstractedSorts) ←
    match preAbs? with
    | some (ty0, lctx0, subst0, absSorts0) =>
      pure (instTy, ty0, lctx0, subst0, absSorts0)
    | none =>
      let normInstTy ← normalizeLocalExpr fileBaseEnv instTy
      -- Reduce eliminable imported combinator computations (e.g. `List.headD [Nat] Dummy` → `Nat`)
      -- without unfolding semireducible type synonyms whose local parameters do not vanish.
      let reducedInstTy := reduceEliminableLocalArgs replayedEnv ref.env ref.lctx fullLCtx normInstTy
      if exprOnlyUsesEnv ref.env ref.lctx reducedInstTy then
        pure (reducedInstTy, reducedInstTy, ref.lctx, #[], false)
      else
        match reducedInstTy.getAppFn with
        | .const c _ =>
          if ref.env.contains c then
            let (absTy1, absLCtx1, absSubst1) ←
              abstractLocalIndices fileBaseEnv ref.env ref.lctx (allowSortAbstraction := false) reducedInstTy
            if exprOnlyUsesEnv ref.env absLCtx1 absTy1 then
              pure (reducedInstTy, absTy1, absLCtx1, absSubst1, false)
            else
              let (absTy2, absLCtx2, absSubst2) ←
                abstractLocalIndices fileBaseEnv ref.env ref.lctx (allowSortAbstraction := true) reducedInstTy
              if exprOnlyUsesEnv ref.env absLCtx2 absTy2 then
                pure (reducedInstTy, absTy2, absLCtx2, absSubst2, true)
              else
                return none
          else
            return none
        | _ => return none

  let (subRes, ngen) ← isExemptOrSubsingleton ref.env workLCtx ref.localInsts (← getNGen) workInstTy
  setNGen ngen
  match subRes with
  | .error err =>
    return some (.inconclusiveCheck declName s!"failed checking subsingleton/Prop for instance class: {err}")
  | .ok true =>
    return none
  | .ok false => pure ()

  if abstractedSorts && workInstTy.isAppOf ``SizeOf then
    return none

  let (synthRes, ngen) ← trySynthInstance ref.env workLCtx ref.localInsts (← getNGen) workInstTy
  setNGen ngen
  match synthRes with
  | .error err =>
    return some (.inconclusiveCheck declName s!"instance synthesis failed in reference environment: {err}")
  | .ok none =>
    if ref.isInitOnly then
      return none
    -- In Pass 2 (`abstractedSorts = true`), allow custom user instances directly on a bare
    -- local type (e.g. `OfNat MyUnit 1` → `OfNat _auditTy 1`, `BEq Tag`, `Fintype Tag`).
    -- However, when every carrier argument is headed by an imported type constructor/synonym
    -- (e.g. `BEq (List Tag)`, `OfNat (Matrix Tag Tag ℕ) 1`, `Inter (Finset Tag)`), still
    -- require `arg` to be a registered imported instance combinator (blocking local overrides).
    if abstractedSorts && hasBareAbstractedArg subst workInstTy then
      return none
    let hasAbstractTypeVar := exprDependsOnTypeVarCDecl fullLCtx workInstTy
    if allowAbstractStructPacking
        && hasAbstractTypeVar
        && (← isPureCDeclPacking replayedEnv ref.env ref.registeredInsts fullLCtx arg) then
      return none
    if ← isLegitUnregisteredInstance fileBaseEnv replayedEnv ref.env ref.registeredInsts
        ref.lctx fullLCtx hasAbstractTypeVar arg then
      return none
    let classStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) displayInstTy (explicit := false)
    let actualStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) arg (explicit := true)
    return some (.unexpectedInstanceForImportedTypes declName classStr actualStr)
  | .ok (some rawCanonInst) =>
    let canonInst := subst.foldl (fun acc (fv, orig) => acc.replaceFVarId fv orig) rawCanonInst
    if canonInst.hasMVar || canonInst.hasLevelMVar then
      return some (.inconclusiveCheck declName "synthesized canonical instance still contains metavariables")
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
    match Kernel.isDefEq replayedEnv fullLCtx canonInst arg with
    | .ok true => return none
    | .error _ =>
      return some (.inconclusiveCheck declName "kernel isDefEq error comparing statement instance with canonical instance")
    | .ok false =>
      if !ref.localInsts.isEmpty then
        let (globalRes, ngen') ← trySynthInstance ref.env workLCtx #[] (← getNGen) workInstTy
        setNGen ngen'
        if let .ok (some rawGlobal) := globalRes then
          let globalCanon := subst.foldl (fun acc (fv, orig) => acc.replaceFVarId fv orig) rawGlobal
          if !globalCanon.hasMVar && !globalCanon.hasLevelMVar then
            if let .ok globalTy := Kernel.check replayedEnv fullLCtx globalCanon then
              if let .ok true := Kernel.isDefEq replayedEnv fullLCtx globalTy instTy then
                if let .ok true := Kernel.isDefEq replayedEnv fullLCtx globalCanon arg then
                  return none
      if ref.isInitOnly && exprDependsOnExcludedFVar fullLCtx ref.lctx arg then
        return none
      let classStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) displayInstTy (explicit := false)
      let actualStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) arg (explicit := true)
      let canonStr ← formatExpr replayedEnv fullLCtx fullLocalInsts (← getNGen) canonInst (explicit := true)
      return some (.nonCanonicalInstance declName classStr actualStr canonStr)

/-- Extend a `RefCtx` with a local binder if its normalized type only uses `ref`.
Only `instImplicit` binders (`[...]`) are added to `ref.localInsts`, preventing ordinary
explicit binders like `(i : Add Nat)` from hijacking canonical synthesis. -/
private def RefCtx.extendDecl (fileBaseEnv : Environment) (ref : RefCtx)
    (fvarId : FVarId) (userName : Name) (type : Expr) (bi : BinderInfo) : MetaM RefCtx := do
  let normType ← normalizeLocalExpr fileBaseEnv type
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
private def RefCtx.extendLet (fileBaseEnv : Environment) (ref : RefCtx)
    (fvarId : FVarId) (userName : Name) (type val : Expr) (nonDep : Bool) : MetaM RefCtx := do
  let normType ← normalizeLocalExpr fileBaseEnv type
  let normVal ← normalizeLocalExpr fileBaseEnv val
  if exprOnlyUsesEnv ref.env ref.lctx normType && exprOnlyUsesEnv ref.env ref.lctx normVal then
    let lctx' := ref.lctx.mkLetDecl fvarId userName normType normVal nonDep
    return { ref with lctx := lctx' }
  else
    return ref

/-- Check whether `dom` is headed by a typeclass registered in `fileBaseEnv` (even after
normalizing file-local aliases), excluding `Setoid` when passed explicitly (since `Quotient` /
`Quotient.mk` take explicit `(s : Setoid α)` values idiomatically; `HasEquiv` / `≈` is still
checked via `instImplicit`). -/
private def isImportedExplicitCheckedClass (fileBaseEnv : Environment) (dom : Expr) : MetaM Bool := do
  let normDom ← normalizeLocalExpr fileBaseEnv dom
  match normDom.getAppFn with
  | .const c _ => return c != ``Setoid && isClass fileBaseEnv c
  | _ => return false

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

/-- Run instance checks for `(dom, arg)` against every reference environment in `refs`. -/
private def checkInstanceSite (declName : Name) (fileBaseEnv replayedEnv : Environment)
    (refs : Array RefCtx) (allowAbstractStructPacking : Bool)
    (lctx : LocalContext) (localInsts : LocalInstances)
    (dom arg : Expr) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  let mut found := false
  for ref in refs do
    unless found do
      if let some issue ← checkInstanceAgainstRef declName fileBaseEnv replayedEnv
          ref allowAbstractStructPacking lctx localInsts dom arg then
        pushIssueUnique acc issue
        found := true

/-- Check a bare or partially applied constructor of an imported typeclass (such as
`@OfNat.mk Nat 1`, `@OfNat.mk Nat`, or `@HAdd.mk Nat Nat Int`). Extends `refBase.lctx` with
unapplied parameter binders so partially applied constructors with remaining index binders
(like `@OfNat.mk Nat : (n : Nat) → Nat → OfNat Nat n`) are also caught. -/
private def checkPartialClassCtor (declName : Name) (fileBaseEnv replayedEnv : Environment)
    (refs : Array RefCtx)
    (e : Expr) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  let some refBase := refs[0]? | return ()
  let eTy? ←
    try
      some <$> inferType e
    catch _ =>
      pure none
  let some eTy := eTy? | return ()
  let outerLCtx ← getLCtx
  let outerLocalInsts ← getLocalInstances
  forallTelescopeReducing eTy fun fvars targetTy => do
    let mut ref' := refBase
    for fv in fvars do
      if let some ldecl := (← getLCtx).find? fv.fvarId! then
        ref' ← RefCtx.extendDecl fileBaseEnv ref' fv.fvarId! ldecl.userName ldecl.type ldecl.binderInfo
    let normTarget ← normalizeLocalExpr fileBaseEnv targetTy
    if exprOnlyUsesEnv ref'.env ref'.lctx normTarget then
      let (subRes, ngen) ← isExemptOrSubsingleton ref'.env ref'.lctx ref'.localInsts (← getNGen) normTarget
      setNGen ngen
      match subRes with
      | .error err =>
        pushIssueUnique acc (.inconclusiveCheck declName s!"failed checking partial class ctor target: {err}")
      | .ok true => pure ()
      | .ok false =>
        let classStr ← formatExpr replayedEnv (← getLCtx) (← getLocalInstances) (← getNGen) normTarget (explicit := false)
        let actualStr ← formatExpr replayedEnv outerLCtx outerLocalInsts (← getNGen) e (explicit := true)
        pushIssueUnique acc (.unexpectedInstanceForImportedTypes declName classStr actualStr)

/-- Walk `e` inside `MetaM` on `replayedEnv`, checking:
1. Every `instImplicit` argument AND every explicit argument whose domain is an imported typeclass
   (excluding explicit `Setoid` values for `Quotient`).
2. Direct and partially applied constructions of imported typeclasses (`.ctorInfo` for a class)
   and lambda return bodies whose type is an imported typeclass.
3. Raw kernel `Expr.proj` on an imported typeclass.
4. When `checkPrivate` is `true`, non-`Prop` private constants in non-proof subtrees. -/
private partial def scanExpr (declName : Name) (fileBaseEnv replayedEnv : Environment)
    (refs : Array RefCtx) (checkPrivate : Bool) (allowAbstractStructPacking : Bool)
    (e : Expr) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  Core.checkSystem "SafeVerify.Audit.scanExpr"
  let isProofTerm ←
    try
      isProof e
    catch _ =>
      pure false
  if isProofTerm then
    return ()
  match e with
  | .const c _ =>
    if checkPrivate then
      checkPrivateConst declName replayedEnv c acc
    if let some (.ctorInfo ci) := fileBaseEnv.find? c then
      if ci.induct != ``Setoid && isClass fileBaseEnv ci.induct then
        checkPartialClassCtor declName fileBaseEnv replayedEnv refs e acc
  | .forallE n d b bi =>
    scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking d acc
    withLocalDecl n bi d fun fvar => do
      let refs' ← refs.mapM (RefCtx.extendDecl fileBaseEnv · fvar.fvarId! n d bi)
      scanExpr declName fileBaseEnv replayedEnv refs' checkPrivate allowAbstractStructPacking
        (b.instantiate1 fvar) acc
  | .lam n d b bi =>
    scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking d acc
    withLocalDecl n bi d fun fvar => do
      let refs' ← refs.mapM (RefCtx.extendDecl fileBaseEnv · fvar.fvarId! n d bi)
      let body := b.instantiate1 fvar
      scanExpr declName fileBaseEnv replayedEnv refs' checkPrivate allowAbstractStructPacking body acc
      if !body.isLambda then
        let bodyTy? ←
          try
            some <$> inferType body
          catch _ =>
            pure none
        if let some bodyTy := bodyTy? then
          if ← isImportedExplicitCheckedClass fileBaseEnv bodyTy then
            checkInstanceSite declName fileBaseEnv replayedEnv refs' allowAbstractStructPacking
              (← getLCtx) (← getLocalInstances) bodyTy body acc
  | .letE n t v b nonDep =>
    scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking t acc
    scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking v acc
    withLetDecl n t v (fun fvar => do
      let refs' ← refs.mapM (RefCtx.extendLet fileBaseEnv · fvar.fvarId! n t v nonDep)
      scanExpr declName fileBaseEnv replayedEnv refs' checkPrivate allowAbstractStructPacking
        (b.instantiate1 fvar) acc) nonDep
  | .mdata _ inner =>
    scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking inner acc
  | .proj s _ inner =>
    if checkPrivate then
      checkPrivateConst declName replayedEnv s acc
    scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking inner acc
    if s != ``Setoid && isClass fileBaseEnv s then
      let innerTyRes ←
        try
          pure (Except.ok (← inferType inner))
        catch err =>
          pure (Except.error (← err.toMessageData.toString))
      match innerTyRes with
      | .error errMsg =>
        pushIssueUnique acc (.inconclusiveCheck declName s!"inferType failed on class projection: {errMsg}")
      | .ok innerTy =>
        checkInstanceSite declName fileBaseEnv replayedEnv refs allowAbstractStructPacking
          (← getLCtx) (← getLocalInstances) innerTy inner acc
  | .app .. =>
    e.withApp fun fn args => do
      let fnIsImportedClassCtor :=
        match fn with
        | .const c _ =>
          match fileBaseEnv.find? c with
          | some (.ctorInfo ci) => ci.induct != ``Setoid && isClass fileBaseEnv ci.induct
          | _ => false
        | _ => false
      unless fnIsImportedClassCtor do
        scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking fn acc
      for arg in args do
        scanExpr declName fileBaseEnv replayedEnv refs checkPrivate allowAbstractStructPacking arg acc
      if let .const c _ := fn then
        if let some (.ctorInfo ci) := fileBaseEnv.find? c then
          if ci.induct != ``Setoid && isClass fileBaseEnv ci.induct then
            if args.size < ci.numParams + ci.numFields then
              checkPartialClassCtor declName fileBaseEnv replayedEnv refs e acc
            else
              let eTy? ←
                try
                  some <$> inferType e
                catch _ =>
                  pure none
              if let some eTy := eTy? then
                if ← isImportedExplicitCheckedClass fileBaseEnv eTy then
                  checkInstanceSite declName fileBaseEnv replayedEnv refs allowAbstractStructPacking
                    (← getLCtx) (← getLocalInstances) eTy e acc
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
            let shouldCheck ←
              if bi.isInstImplicit then
                pure true
              else
                isImportedExplicitCheckedClass fileBaseEnv dom
            if shouldCheck then
              checkInstanceSite declName fileBaseEnv replayedEnv refs allowAbstractStructPacking
                lctx localInsts dom arg acc
            curType := body.instantiate1 arg
          | _ => break
  | _ => pure ()

/-- Whether a public `defnInfo` returns a `Prop` or `Type`/`Sort` (fails closed to `true` on error). -/
private def isSpecOrTypeDef (replayedEnv : Environment) (ngen : NameGenerator)
    (d : DefinitionVal) : IO (Bool × NameGenerator) := do
  try
    runMetaOn replayedEnv {} #[] ngen do
      forallTelescopeReducing d.type fun _ body => do
        let body ← whnf body
        return body.isSort
  catch _ =>
    return (true, ngen)

/-- Whether a declaration is a public user-facing declaration to audit.
Never exempts theorems, `_flat_ctor`, `_inherited_default`, or user-choosable names like `eq_1`. -/
def isAuditablePublicDecl (consts : Name → Option ConstantInfo) (ci : ConstantInfo) : Bool :=
  ci.kind ∈ ["theorem", "def", "opaque", "inductive", "constructor"]
    && !isPrivateName ci.name
    && !isCompilerUnsafeRecFor consts ci.name ci

/-- Collect all private `defnInfo` names transitively referenced by public declarations in `decls`. -/
private def collectReachablePrivateDefs (decls : Std.HashMap Name Info)
    (lookupDecl : Name → Option ConstantInfo) : Array Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  let enqueueFromExpr (e : Expr) (vis : Std.HashSet Name) (q : Array Name) :
      Std.HashSet Name × Array Name :=
    e.getUsedConstants.foldl (init := (vis, q)) fun (v, acc) c =>
      if isPrivateName c && !v.contains c then
        if let some (.defnInfo _) := lookupDecl c then
          (v.insert c, acc.push c)
        else
          (v, acc)
      else
        (v, acc)
  for (_, info) in decls do
    let ci := info.constInfo
    if isAuditablePublicDecl lookupDecl ci then
      let (v1, q1) := enqueueFromExpr ci.type visited queue
      visited := v1; queue := q1
      if let .defnInfo d := ci then
        let (v2, q2) := enqueueFromExpr d.value visited queue
        visited := v2; queue := q2
  let mut out : Array Name := #[]
  let mut idx := 0
  while h : idx < queue.size do
    let name := queue[idx]
    idx := idx + 1
    out := out.push name
    if let some (.defnInfo d) := lookupDecl name then
      let (v1, q1) := enqueueFromExpr d.type visited queue
      visited := v1; queue := q1
      let (v2, q2) := enqueueFromExpr d.value visited queue
      visited := v2; queue := q2
  return out

/-- Audit a `defnInfo` body (including top-level non-lambda class-typed definitions like
`instance fakeOne : OfNat Nat 1 := mkOne 0`). -/
private def auditDefBody (declName : Name) (baseEnv replayedEnv : Environment)
    (refs : Array RefCtx) (checkPrivate : Bool) (allowAbstractPack : Bool)
    (d : DefinitionVal) (acc : IO.Ref (Array AuditIssue)) : MetaM Unit := do
  scanExpr declName baseEnv replayedEnv refs checkPrivate allowAbstractPack d.value acc
  if !d.value.isLambda then
    if ← isImportedExplicitCheckedClass baseEnv d.type then
      checkInstanceSite declName baseEnv replayedEnv refs allowAbstractPack
        (← getLCtx) (← getLocalInstances) d.type d.value acc

/-- Audit all public declarations in `decls` against `baseEnv` (the clean environment of imports)
and optionally `initEnv` (the clean `Init` environment, catching cross-file overrides of core
instances such as `OfNat Nat`). Scans declaration types, public `def` bodies, and transitively
referenced `private def` bodies (for instance spoofing), and returns clean-environment renderings
of public theorems. -/
def auditDeclarations (baseEnv replayedEnv : Environment) (initEnv? : Option Environment)
    (decls : Std.HashMap Name Info) :
    IO (Array AuditIssue × Nat × Array AuditedTheoremSummary) := do
  let lookupDecl := fun n => decls.get? n |>.map (·.constInfo)
  let baseReg := collectRegisteredInstances baseEnv
  let mut refs : Array RefCtx := #[{
    env := baseEnv
    registeredInsts := baseReg
    isInitOnly := false
  }]
  if let some initEnv := initEnv? then
    refs := refs.push {
      env := initEnv
      registeredInsts := collectRegisteredInstances initEnv
      isInitOnly := true
    }
  let mut allIssues : Array AuditIssue := #[]
  let mut checkedCount : Nat := 0
  let mut publicTheorems : Array AuditedTheoremSummary := #[]
  let mut ngen : NameGenerator := { namePrefix := `_safe_verify_audit }
  for (_, info) in decls do
    let ci := info.constInfo
    if isAuditablePublicDecl lookupDecl ci then
      checkedCount := checkedCount + 1
      let (isSpec, ngen0) ←
        match ci with
        | .defnInfo d => isSpecOrTypeDef replayedEnv ngen d
        | _ => pure (false, ngen)
      ngen := ngen0
      let allowAbstractPack := isCompilerStructHelperFor lookupDecl ci.name ci isSpec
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
            scanExpr ci.name baseEnv replayedEnv refs (checkPrivate := true) allowAbstractPack ci.type acc
        catch e =>
          pushIssueUnique acc (.inconclusiveCheck ci.name s!"audit traversal of type failed: {e}")
          pure ((), ngen)
      ngen := ngen'
      if let .defnInfo d := ci then
        let ((), ngen2) ←
          try
            runMetaOn replayedEnv {} #[] ngen do
              auditDefBody ci.name baseEnv replayedEnv refs isSpec allowAbstractPack d acc
          catch e =>
            pushIssueUnique acc (.inconclusiveCheck ci.name s!"audit traversal of def body failed: {e}")
            pure ((), ngen)
        ngen := ngen2
      let declIssues ← acc.get
      for issue in declIssues do
        unless allIssues.contains issue do
          allIssues := allIssues.push issue
  -- Also scan private `def`s transitively referenced by public declarations for instance spoofing
  let reachablePrivs := collectReachablePrivateDefs decls lookupDecl
  for privName in reachablePrivs do
    if let some (.defnInfo d) := lookupDecl privName then
      let acc ← IO.mkRef (#[] : Array AuditIssue)
      let ((), ngen') ←
        try
          runMetaOn replayedEnv {} #[] ngen do
            scanExpr privName baseEnv replayedEnv refs (checkPrivate := false) false d.type acc
            auditDefBody privName baseEnv replayedEnv refs (checkPrivate := false) false d acc
        catch e =>
          pushIssueUnique acc (.inconclusiveCheck privName s!"audit traversal of referenced private def failed: {e}")
          pure ((), ngen)
      ngen := ngen'
      let declIssues ← acc.get
      for issue in declIssues do
        unless allIssues.contains issue do
          allIssues := allIssues.push issue
  return (allIssues, checkedCount, publicTheorems)

end SafeVerify
