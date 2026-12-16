import Quantum.Resolvent

/-! # A polynomial filter on the marginal spectrum -/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable [DecidableEq K]

def filterOp (q : Polynomial ℝ) (P : Mat K) (u : ℝ) :=
  cfc (fun x => let z := x/(x+u); z * q.eval z * rfun u x) P

def scaled (q : Polynomial ℝ) (r : ℝ) (Z : Op K) (u : ℝ) :=
  r • (lift (filterOp q (marginal Z) u) * Z * lift (filterOp q (marginal Z) u))

end
end QuantumCDS.Uniform
