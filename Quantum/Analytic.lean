import Quantum.Operator
import Quantum.Dimension

/-!
# Cost accounting for the recovery theorem

All the intermediate mathematical statements in this file are
propositions. A reduction that still needs a premise states it as a
theorem argument. No mathematical statement is postulated.
-/
namespace QuantumCDS
noncomputable section
open Real Finset Filter

def Scale (n : ℕ) (b : ℝ) : Prop := 1 ≤ b ∧ Real.logb 2 ((n:ℝ)+2) ≤ b

/-- A nonzero Walsh coefficient of the spectrum's entropy deficit. -/
def EntropyBound : Prop :=
  ∀ h c : ℝ, 0 < h → 1 ≤ c → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n A B), Prepared M c b →
      h ≤ |bias (fun x y => deficit (M x y))| → d * Real.sqrt n ≤ b

/-- A test is a finite family of entropy deficits with a bound on the
sum of the absolute coefficients, uniform over the output sizes. -/
def Entropic (n : ℕ) (f : Word n → Word n → ℝ) (c b : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (M : Table n A B), Prepared M c b ∧ f = fun x y => deficit (M x y)

def DecoderApproximation : Prop :=
  ∀ η c : ℝ, 0 < η → η < 1 / 10 → 1 ≤ c →
    ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
    ∀ n : ℕ, ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n (Q × A) B), Prepared M c b →
    ∃ (m : ℕ) (a : Fin m → ℝ) (f : Fin m → Word n → Word n → ℝ),
      (∑ i, |a i|) ≤ K ∧ (∀ i, Entropic n (f i) C b) ∧
      ∀ x y, |best (M x y) - ∑ i, a i * f i x y| ≤ η

def RecoveryBound : Prop :=
  ∀ h c : ℝ, 0 < h → 1 ≤ c → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n (Q × A) B), Prepared M c b →
      h ≤ |bias (fun x y => best (M x y))| → d * Real.sqrt n ≤ b

theorem bias_combo {m n : ℕ} (a : Fin m → ℝ) (f : Fin m → Word n → Word n → ℝ) :
    bias (fun x y => ∑ i, a i * f i x y) = ∑ i, a i * bias (f i) := by
  have ha (x y : Word n) :
      (if ip x y then -(∑ i, a i * f i x y) else ∑ i, a i * f i x y) =
      ∑ i, a i * (if ip x y then -f i x y else f i x y) := by
    split <;> simp_all only [mul_neg, sum_neg_distrib]
  unfold bias mean
  simp only [ha, ← mul_div_assoc, mul_sum, ← sum_div]
  congr 1
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

theorem recovery_of_entropy (hd : DecoderApproximation) (he : EntropyBound) :
    RecoveryBound := by
  intro h c hh hc
  let η := min (h/4) (1/20)
  obtain ⟨C,K,hC,hK,H⟩ := hd η c (by unfold η; positivity)
    ((min_le_right _ _).trans_lt (by norm_num)) hc
  obtain ⟨d,hpos,n₀,h₀⟩ := he (h/(2*K)) C (by positivity) hC
  refine ⟨d,hpos,n₀,?_⟩
  intro n hn b hb A B _ _ _ _ M hm hM
  obtain ⟨m,a,f,ha,hf,hcomp⟩ := H n b hb A B M hm
  have hgood := abs_sub_abs_le_abs_sub (bias (fun x y => best (M x y)))
    (bias (fun x y => ∑ i, a i * f i x y))
  have hl := hgood.trans (bias_lipschitz hcomp)
  rw [bias_combo] at hl
  by_contra ht
  have hs (i : Fin m) : |bias (f i)| ≤ h / (2*K) := by
    apply le_of_not_gt
    intro hi
    obtain ⟨A',B',_,_,_,_,T,hT,hf'⟩ := hf i
    rw [hf'] at hi
    exact ht (h₀ n hn b hb A' B' T hT hi.le)
  have he' : |∑ i, a i * bias (f i)| ≤ h / 2 := by
    calc
      _ ≤ ∑ i, |a i * bias (f i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a i| * (h / (2*K)) := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hs i) (abs_nonneg _)
      _ = (∑ i, |a i|) * (h / (2*K)) := (sum_mul ..).symm
      _ ≤ K * (h / (2*K)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = h / 2 := by field_simp
  have hη : η ≤ h/4 := min_le_left _ _
  linarith

end
end QuantumCDS
