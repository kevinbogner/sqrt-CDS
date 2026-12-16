import Quantum.Operator

/-! Binary tests used for the Holevo-information bound. -/
namespace QuantumCDS.Tests
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
variable {K : Type} [Fintype K] [DecidableEq K]

def mid (A B : Matrix K K ℂ) := (1/2 : ℝ) • (A + B)
def diff (A B : Matrix K K ℂ) := (1/2 : ℝ) • (A - B)
def pencil (A B : Matrix K K ℂ) (t : ℝ) := diff A B - t • mid A B

def mass (A B : Matrix K K ℂ) (t : ℝ) : ℝ :=
  if h : (pencil A B t).IsHermitian then ∑ i, max (h.eigenvalues i) 0 else 0

def count (A B : Matrix K K ℂ) (u t : ℝ) : ℝ :=
  if h : (pencil A B t).IsHermitian then ∑ i, if t * u < h.eigenvalues i then (1:ℝ) else 0
  else 0

def score (A B : Matrix K K ℂ) (t : ℝ) := mass A B t + mass B A t

def WeightedBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
      (w : Source L R) (e : BitEncoders n L R X Y U V) (t : ℝ), 0 < t → t < 1 →
      g ≤ |bias (fun x y => score (bitMessage w e x y 0) (bitMessage w e x y 1) t)| →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V
end
end QuantumCDS.Tests
