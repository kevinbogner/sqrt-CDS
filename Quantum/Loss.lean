import Quantum.LossInterpolation
import Quantum.LossPolar

/-!
# Subadditivity of the operator error

For each truncation level, the sum of the truncated singular values is the
minimum of the cost of a rank term and a nuclear norm term. We prove the
lower estimate by projecting onto the right kernel of the rank term and
testing the remaining matrix against a polar contraction. The opposite
estimate uses the singular value decomposition. Finite interpolation then
passes from truncations to square roots.
-/

namespace QuantumCDS
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

omit [DecidableEq I] in
lemma rank_sum_le (A B : Matrix I I ℂ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma in_basis_norm {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (M : Matrix I I ℂ) :
    ‖(V M)ᴴ * A * V M‖ ≤ 1 := by
  apply product _ (V_norm M)
  apply product _ ha
  rw [l2_opNorm_conjTranspose]
  exact V_norm M

/-- A contraction onto the right kernel, with the complementary trace
equal to the rank. -/
lemma kernel (J : Matrix I I ℂ) :
    ∃ Q : Matrix I I ℂ, ‖Q‖ ≤ 1 ∧ ‖1-Q‖ ≤ 1 ∧ J * Q = 0 ∧
      (1-Q).trace.re = J.rank := by
  let h := posSemidef_conjTranspose_mul_self J
  let p : I → ℝ := fun i => if h.isHermitian.eigenvalues i ≠ 0 then 1 else 0
  let q : I → ℝ := fun i => 1 - p i
  have hp (i : I) : p i = 1 ∨ p i = 0 := by unfold p; split <;> simp
  have hn {s : I → ℝ} (hs : ∀ i, |s i| ≤ 1) : ‖V J * D s * (V J)ᴴ‖ ≤ 1 := by
    apply product (product (V_norm J) (D_norm hs))
    rw [l2_opNorm_conjTranspose]
    exact V_norm J
  have hc : 1 - V J * D q * (V J)ᴴ = V J * D p * (V J)ᴴ := by
    apply sub_eq_iff_eq_add.mpr
    rw [← add_mul, ← mul_add, D_add]
    simp [q, D, V_star]
  refine ⟨V J * D q * (V J)ᴴ, hn (fun i => ?_), ?_, ?_, ?_⟩
  · rcases hp i with h | h <;> simp [q, h]
  · rw [hc]
    apply hn
    intro i
    rcases hp i with h | h <;> simp [h]
  · rw [← mul_assoc, ← mul_assoc, vanishes, zero_mul]
    intro i
    by_cases hz : h.isHermitian.eigenvalues i = 0
    · simp [singular, q, p, hz]
    · simp [q, p, hz]
  · rw [hc, trace_mul_cycle, star_V, one_mul, D, trace_diagonal, Complex.re_sum,
      ← rank_conjTranspose_mul_self J, h.isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    simp only [Complex.ofReal_re, p, Finset.sum_boole]

def cap (M : Matrix I I ℂ) (t : ℝ) : ℝ := ∑ i, min (singular M i) t

private lemma weighted_min (s t q : ℝ) (hq : q ≤ 1) (hc : 1 - q ≤ 1) :
    min s t ≤ t * (1 - q) + s * q := by
  have hq0 : 0 ≤ q := by linarith
  calc
    _ = min s t * (1 - q) + min s t * q := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0)

lemma cap_le (J R : Matrix I I ℂ) (t : ℝ) :
    cap (J+R) t ≤ t * J.rank + nuclear R := by
  obtain ⟨Q,hq,hc,hj,ht⟩ := kernel J
  let M := J + R
  let q := (V M)ᴴ * Q * V M
  let p := (V M)ᴴ * (1-Q) * V M
  have hp : p = 1 - q := by
    unfold p q
    rw [mul_sub, mul_one, sub_mul, star_V]
  have htrace : (∑ i, (p i i).re) = (J.rank : ℝ) := by
    have H : p.trace = (1-Q).trace := by
      rw [show p = _ from rfl, trace_mul_cycle, V_star, one_mul]
    rw [← ht, ← H]
    simp [trace, Complex.re_sum]
  have htest : (∑ i, singular M i * (q i i).re) ≤ nuclear R := by
    change (∑ i, singular M i * (((V M)ᴴ * Q * V M) i i).re) ≤ _
    rw [← polar_trace, mul_assoc, show M * Q = R * Q by rw [show M = J+R from rfl,
      add_mul, hj, zero_add], ← mul_assoc, trace_mul_cycle]
    exact re_trace_mul_le_nuclear (product hq (polar_norm M)) R
  calc
    cap M t ≤ ∑ i, (t * (p i i).re + singular M i * (q i i).re) := by
      apply Finset.sum_le_sum
      intro i _
      have hqi : (q i i).re ≤ 1 := entry_re (in_basis_norm hq M) i i
      have hpi : (p i i).re ≤ 1 := entry_re (in_basis_norm hc M) i i
      rw [hp, Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] at hpi ⊢
      exact weighted_min _ _ _ hqi hpi
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htrace]
      exact add_le_add le_rfl htest

lemma form_rank (M : Matrix I I ℂ) (s : I → ℝ) :
    (form M s).rank ≤ (Finset.univ.filter (fun i => s i ≠ 0)).card := by
  unfold form
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [D, rank_diagonal, Fintype.card_subtype]
  simp

/-- Keeping the large singular values in the rank term attains the bound. -/
lemma split_at (M : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ J R : Matrix I I ℂ, M = J + R ∧ t * J.rank + nuclear R ≤ cap M t := by
  let high := fun i => if t < singular M i then singular M i else 0
  let low := fun i => if t < singular M i then 0 else singular M i
  refine ⟨form M high, form M low, ?_, ?_⟩
  · have hs : (fun i => high i + low i) = singular M := by
      funext i
      unfold high low
      split <;> simp
    rw [form, form, ← add_mul, ← mul_add, D_add, hs]
    exact (reconstruct M).symm
  · have hr : nuclear (form M low) ≤ ∑ i, low i := by
      rw [← polar_nuclear]
      apply trace_form_le _ (polar_norm _)
      intro i
      unfold low
      split
      · exact le_rfl
      · exact sn M i
    refine (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (form_rank M high)) ht)
      hr).trans ?_
    rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases ha : t < singular M i
    · simp [high, low, ha, min_eq_right ha.le, (ht.trans_lt ha).ne']
    · simp [high, low, ha, min_eq_left (le_of_not_gt ha)]

lemma cap_add_le (A B : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    cap (A+B) t ≤ cap A t + cap B t := by
  obtain ⟨J,R,ha,ha'⟩ := split_at A ht
  obtain ⟨K,S,hb,hb'⟩ := split_at B ht
  have hc : A + B = J + K + (R + S) := by rw [ha,hb]; abel
  rw [hc]
  refine (cap_le _ _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (rank_sum_le J K)) ht
  rw [Nat.cast_add] at h
  linarith only [h, nuclear_add_le R S, ha', hb']

end Loss

/-- Rotfel'd subadditivity at exponent one half. -/
lemma loss_add_le (A B : Matrix I I ℂ) : loss (A+B) ≤ loss A + loss B := by
  unfold loss
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Loss.sqrt_sums _ _ _ (Loss.sn (A+B)) (Loss.sn A) (Loss.sn B)
    (fun _ ht => Loss.cap_add_le A B ht)) (Nat.cast_nonneg _)

end
end QuantumCDS
