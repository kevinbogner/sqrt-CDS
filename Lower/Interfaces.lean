import Statement

/-! Auxiliary information costs and estimates used in the classical proof. -/
namespace ExplicitCDS
noncomputable section

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]

/-- Uniform mean over the input pairs with inner product b. -/
def classMean (b : Bool) (f : Word n → Word n → ℝ) : ℝ :=
  let cells := Finset.univ.filter fun z : Word n × Word n => ip z.1 z.2 = b
  (∑ z ∈ cells, f z.1 z.2) / cells.card

namespace Scheme
variable (p : Scheme n R A B)

def distance (x y : Word n) : ℝ :=
  (∑ z, |p.transcript x y false z - p.transcript x y true z|) / 2

/-- Information in bits about R given by the transcript at fixed inputs
and a fixed secret. Terms of zero mass contribute zero. -/
def info (x y : Word n) (s : Bool) : ℝ :=
  ∑ r, p.prior.mass r * ∑ z, p.localLaw x y s r z *
    Real.logb 2 (p.localLaw x y s r z / p.transcript x y s z)

/-- Conditional mutual information I(R ; A,B | X,Y,S) when the secret
is fair and the input pair is uniform conditional on inner product b. -/
def classInfo (b : Bool) : ℝ :=
  classMean b fun x y => (p.info x y false + p.info x y true) / 2

end Scheme

/-- Every fixed positive gap between the two class means of the
distinguishing distance forces all three lower bounds. -/
def InformationBound : Prop :=
  ∀ g : ℝ, 0 < g → g ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R A B : Type) [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B),
    g ≤ classMean true p.distance - classMean false p.distance →
      (∀ b, c * Real.sqrt n ≤ p.classInfo b) ∧
      c * Real.sqrt n ≤ p.communication ∧ c * Real.sqrt n ≤ p.tapeEntropy

/-- Fixed correctness and simulator errors with a positive distinguishing gap. -/
def FixedErrorBound : Prop :=
  ∀ e d : ℝ, 0 ≤ e → 0 ≤ d → e + d < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R A B : Type) [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B),
    p.Errors e d →
      (∀ b, c * Real.sqrt n ≤ p.classInfo b) ∧
      c * Real.sqrt n ≤ p.communication ∧ c * Real.sqrt n ≤ p.tapeEntropy

end
end ExplicitCDS
