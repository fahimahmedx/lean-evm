/-
  Every declaration in `LeanEVM.*` and `Examples.*` may depend on Lean's three standard
  axioms and nothing else. In particular not on `sorryAx` and not on `Lean.ofReduceBool`
  (`native_decide`), which would put the Lean compiler back in the trusted base.

  Run with `lake env lean scripts/AxiomSweep.lean`; it fails if the check does.
-/
import LeanEVM
import Examples

open Lean

/-- Collect the axioms reachable from `n`, sharing one visited set across all roots. -/
partial def reachAxioms (env : Environment) (n : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun (seen, axioms) => (seen.insert n, axioms)
  let visit (e : Expr) : StateM (NameSet × NameSet) Unit :=
    e.getUsedConstants.forM (reachAxioms env)
  match env.find? n with
  | some (.axiomInfo _) => modify fun (seen, axioms) => (seen, axioms.insert n)
  | some (.defnInfo v) => visit v.type; visit v.value
  | some (.thmInfo v) => visit v.type; visit v.value
  | some (.opaqueInfo v) => visit v.type; visit v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => visit v.type
  | some (.recInfo v) => visit v.type
  | some (.inductInfo v) => visit v.type; v.ctors.forM (reachAxioms env)
  | none => pure ()

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let env ← getEnv
  let roots := env.constants.fold (init := #[]) fun acc n _ =>
    if n.getRoot == `LeanEVM || n.getRoot == `Examples then acc.push n else acc
  let (_, _, axioms) := (roots.forM (reachAxioms env)).run ({}, {})
  let found := axioms.toList
  let bad := found.filter (!standardAxioms.contains ·)
  IO.println s!"axiom sweep: {roots.size} declarations, axioms reached: {found}"
  if roots.size < 1000 then
    throwError "axiom sweep: only {roots.size} declarations found; the sweep is not seeing the project"
  unless bad.isEmpty do
    throwError "axiom sweep: non-standard axioms reachable: {bad}"
