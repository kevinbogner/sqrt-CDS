import Proofs
import Sanity

/-!
Check each statement, then follow the dependencies of every theorem in the
proof sources and in the vendored tensor geometry library.
-/

example : SqrtCDS.Theorem1 := SqrtCDS.theorem1
example : ExplicitCDS.ClassicalLowerBound := SqrtCDS.classicalCDS
example : QuantumCDS.BitLowerBound := SqrtCDS.quantumBit
example : QuantumCDS.QubitLowerBound := SqrtCDS.quantumQubit
example : QuantumCDS.RoutingLowerBound := SqrtCDS.routing
example : QuantumCDS.HolevoBound := SqrtCDS.holevo
example : QuantumCDS.MatrixWalshBound := SqrtCDS.matrixWalsh

#print axioms SqrtCDS.theorem1
#print axioms SqrtCDS.classicalCDS
#print axioms SqrtCDS.quantumBit
#print axioms SqrtCDS.quantumQubit
#print axioms SqrtCDS.routing
#print axioms SqrtCDS.holevo
#print axioms SqrtCDS.matrixWalsh
#print axioms QuantumCDS.Tests.holevo_integral
#print axioms QuantumCDS.Tests.weighted_bound
#print axioms QuantumCDS.Tests.extract
#print axioms QuantumCDS.mean_operator_rigidity
#print axioms QuantumCDS.local_bound
#print axioms SqrtCDS.Sanity.opening_protocol
#print axioms SqrtCDS.Sanity.silent_rejected
#print axioms SqrtCDS.Sanity.cleartext_rejected
#print axioms SqrtCDS.Sanity.all_states
#print axioms SqrtCDS.Sanity.all_channels
#print axioms SqrtCDS.Sanity.resources
#print axioms SqrtCDS.Sanity.error_conventions

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Statement
    | throwError "Missing Statement."
  for imp in env.header.moduleData[idx]!.imports do
    unless imp.module == `Init || imp.module == `Mathlib do
      throwError "Unexpected statement import {imp.module}."
  let mut modules : Std.HashSet Name := {}
  for file in ← (System.FilePath.mk ".").readDir do
    if file.path.extension == some "lean" then
      if let some stem := file.path.fileStem then
        if stem != "Audit" then modules := modules.insert (Name.mkSimple stem)
  for dir in #["Lower", "Direct", "Quantum", "vendor/OAI"] do
    for path in ← (System.FilePath.mk dir).walkDir do
      unless path.extension == some "lean" do continue
      let parts := (path.withExtension "").components
      let parts := if parts.head? == some "vendor" then parts.drop 1 else parts
      modules := modules.insert (parts.foldl Name.mkStr Name.anonymous)
  for mod in modules do
    unless (env.getModuleIdx? mod).isSome do
      throwError "Missing source module {mod} in the audit imports."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throwError "Additional axiom {ci.name} in {mod}."
      if ci.isTheorem then
        let deps ← collectAxioms ci.name
        unless deps.all allowed.contains do
          throwError "Unexpected dependency of {ci.name} on {deps}."
        count := count + 1
  unless count > 0 do throwError "No theorems found."
  logInfo m!"Checked {count} theorem declarations across {modules.size} modules."
