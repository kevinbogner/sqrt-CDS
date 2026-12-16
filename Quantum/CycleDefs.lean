import Quantum.Resolvent

/-!
# A cycle of ordered qubit blocks

Use a common phase for all edges. Its highest Fourier coefficient in
the trace of the nth power selects the two walks which go once around
the cycle. The base has trace n before dividing by the cycle length.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable {n : ℕ} [NeZero n]

def base (n : ℕ) (Z : Op K) : Mat (Fin n × K) :=
  fun i j => if i.1 = j.1 then marginal Z i.2 j.2 else 0

def forward (w : Fin n → Symbol) (Z : Op K) : Mat (Fin n × K) :=
  fun i j => if i.1 + 1 = j.1 then piece Z (w i.1) i.2 j.2 else 0

def backward (w : Fin n → Symbol) (Z : Op K) : Mat (Fin n × K) :=
  fun i j => if j.1 + 1 = i.1 then piece Z (flip (w j.1)) i.2 j.2 else 0

def direction (w : Fin n → Symbol) (z : ℂ) (Z : Op K) : Mat (Fin n × K) :=
  (1/2 : ℝ) • (z • forward w Z + star z • backward w Z)

def cycle (w : Fin n → Symbol) (z : ℂ) (t : ℝ) (Z : Op K) : Mat (Fin n × K) :=
  (n:ℝ)⁻¹ • (base n Z - t • direction w z Z)

end
end QuantumCDS.Uniform
