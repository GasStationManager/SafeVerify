import Lean

namespace SafeVerify

open Lean Meta

/-- Pretty-printer options used when synthesizing a clean `Target.lean` from a standalone `.olean`:
- Keep default implicit/instance omission (`pp.instances := false`, `pp.explicit := false`) so
  typeclass arguments (such as `OfNat`, `Add`, `LT`) are re-elaborated against the clean imported
  environment rather than verbatim-copied from the untrusted file.
- Print universe levels, full constant names, numeric types, and binder types so legitimate
  polymorphic / Mathlib statements round-trip unambiguously without `autoImplicit`. -/
def roundTripPPOptions : Options :=
  Options.empty
    |>.setBool `pp.universes true
    |>.setBool `pp.numericTypes true
    |>.setBool `pp.piBinderTypes true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.instances false
    |>.setBool `pp.explicit false

/-- Format a universe level parameter suffix (`.{u, v}`) if non-empty. -/
private def formatLevelParams (lvls : List Name) : String :=
  if lvls.isEmpty then ""
  else ".{" ++ ", ".intercalate (lvls.map toString) ++ "}"

/-- Generate a clean standalone `Target.lean` containing only the `.olean`'s imports and its
public theorem statements (each proved by `sorry`), pretty-printed in the `loadExts := false`
replayed environment so file-local instances, private helpers, and custom notations are stripped.

Returns `(targetSource, theoremNames)`. -/
def generateCleanTargetSource (filePath : System.FilePath)
    (filterTheorems? : Option (Array Name) := none) : IO (String × Array Name) := do
  unless (← filePath.pathExists) do
    throw <| IO.userError s!"object file '{filePath}' does not exist"
  let (mod, _) ← readModuleData filePath
  if mod.isModule then
    throw <| IO.userError s!"'{filePath}' is a Lean module-system artifact (isModule = true), which is not supported for single-file round-trip verification."
  unless mod.imports.any (·.module == `Init) do
    throw <| IO.userError s!"'{filePath}' does not import Init. Refusing to check a prelude-based file."

  -- Replay into a clean loadExts := false environment so no untrusted elaborator/pp extensions run.
  let env ← importModules mod.imports {} 0
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in mod.constNames, ci in mod.constants do
    if ci.isUnsafe then
      throw <| IO.userError s!"unsafe constant {name} detected"
    newConstants := newConstants.insert name ci
  let env ← env.replay newConstants

  -- Collect public theorems in deterministic order.
  let mut theorems : Array (Name × TheoremVal) := #[]
  for (_, ci) in env.constants.map₂ do
    if let .thmInfo t := ci then
      if !isPrivateName ci.name && !ci.name.isInternalDetail then
        let keep :=
          match filterTheorems? with
          | none => true
          | some names => names.contains ci.name
        if keep then
          theorems := theorems.push (ci.name, t)
  theorems := theorems.qsort (fun a b => a.1.toString < b.1.toString)

  if let some requested := filterTheorems? then
    let foundSet : Std.HashSet Name := theorems.foldl (init := {}) fun s (n, _) => s.insert n
    for req in requested do
      unless foundSet.contains req do
        throw <| IO.userError s!"requested theorem '{req}' not found as a public theorem in '{filePath}'"

  if theorems.isEmpty then
    throw <| IO.userError s!"no public theorems found in '{filePath}' to verify"

  let mut src := "-- Auto-generated clean target for SafeVerify single-file round-trip check.\n"
  for imp in mod.imports do
    if imp.module != `Init then
      src := src ++ s!"import {imp.module}\n"
  src := src ++ "set_option autoImplicit false\n\n"

  let coreCtx : Core.Context := {
    fileName := "<safe_verify_roundtrip>"
    fileMap := default
    options := roundTripPPOptions
  }
  let coreState : Core.State := { env := env }
  let mut names : Array Name := #[]
  for (name, t) in theorems do
    let (fmt, _) ← (ppExpr t.type).run' {} {} |>.toIO coreCtx coreState
    let lvls := formatLevelParams t.levelParams
    src := src ++ s!"theorem _root_.{name}{lvls} : {fmt.pretty} := sorry\n\n"
    names := names.push name

  return (src, names)

/-- Compile a generated clean `Target.lean` into `targetOlean` using the active Lean toolchain. -/
def compileCleanTarget (targetLean targetOlean : System.FilePath) (verbose : Bool) : IO Unit := do
  let sysroot ← findSysroot
  let leanBin := sysroot / "bin" / "lean"
  let cmd := if (← leanBin.pathExists) then leanBin.toString else "lean"
  let rootDir := (targetLean.parent.getD ".").toString
  let out ← IO.Process.output {
    cmd := cmd
    args := #["-R", rootDir, "-o", targetOlean.toString, targetLean.toString]
  }
  if out.exitCode != 0 then
    IO.eprintln "Failed to re-elaborate generated clean target in the imported environment."
    IO.eprintln "This typically means a public theorem statement relies on file-local/private definitions, non-canonical instances, or custom syntax."
    if verbose then
      IO.eprintln "--- Generated clean target ---"
      IO.eprintln (← IO.FS.readFile targetLean)
      IO.eprintln "--- Lean compiler output ---"
    unless out.stdout.isEmpty do
      IO.eprintln out.stdout
    unless out.stderr.isEmpty do
      IO.eprintln out.stderr
    throw <| IO.userError s!"clean target elaboration failed (exit code {out.exitCode})"

end SafeVerify
