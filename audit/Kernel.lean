import Lean.Replay

/-!
Run as a standalone tool. Load Lean and Mathlib as the base and replay the proof
declarations, including the OAI dependencies, into that base. This uses
the same kernel replay API as Lean's leanchecker.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}, {module := `Lean}] {}
  let proofs ← importModules #[{module := `Proofs}, {module := `Sanity}] {}
  for mod in #[`Statement, `Proofs, `Sanity, `Quantum.Rigidity] do
    unless (proofs.getModuleIdx? mod).isSome do
      throw <| IO.userError s!"Missing module {mod}."
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for mod in proofs.header.moduleNames, data in proofs.header.moduleData do
    if (base.getModuleIdx? mod).isSome then continue
    count := count + 1
    for ci in data.constants do
      constants := constants.insert ci.name ci
  for name in #[`SqrtCDS.theorem1, `SqrtCDS.holevo, `SqrtCDS.matrixWalsh,
      `SqrtCDS.Sanity.opening_protocol] do
    unless constants.contains name do throw <| IO.userError s!"Missing theorem {name}."
  IO.println s!"Replaying {count} modules over Lean and Mathlib."
  let checked ← base.toKernelEnv.replay constants
  for (name, ci) in constants do
    if ci.isTheorem then
      unless (checked.find? name).isSome do throw <| IO.userError s!"Missing {name}."
  IO.println "Kernel replay passed."
