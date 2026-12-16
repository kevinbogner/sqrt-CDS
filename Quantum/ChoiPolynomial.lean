import Quantum.Choi

/-!
# Trace polynomials on qubit blocks

Each term takes the real part of a trace of a nonempty product of
blocks. The list and the coefficients are uniform in the size of K.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Letter := Q × Q

def word {K : Type} [Fintype K] [DecidableEq K] (Z : Op K) (w : List Letter) :
    Matrix K K ℂ := (w.map (fun p => block Z p.1 p.2)).prod

structure TracePolynomial where
  m : ℕ
  coeff : Fin m → ℝ
  words : Fin m → List Letter
  ne_nil : ∀ i, words i ≠ []

def TracePolynomial.apply {K : Type} [Fintype K] [DecidableEq K]
    (p : TracePolynomial) (Z : Op K) : ℝ :=
  ∑ i, p.coeff i * (word Z (p.words i)).trace.re

def PolynomialApproximation : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ p : TracePolynomial,
    (∀ (K : Type) [Fintype K] [DecidableEq K] (Z U : Op K),
      0 ≤ Z → Z ≤ 2 → Feasible U →
      eval Z U - ξ*(Z.trace.re + (Uᴴ*U).trace.re) ≤ p.apply Z ∧
        p.apply Z ≤ opt Z + ξ*Z.trace.re) ∧
    (∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Fintype K] [DecidableEq K] (Z Y : Op K),
        ‖Z‖ ≤ M → ‖Y‖ ≤ M → |p.apply Z - p.apply Y| ≤ C * nuclear (Z-Y))

end
end QuantumCDS.Choi
