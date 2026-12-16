import Quantum.GeometryWords

/-! # A sparse truncation of the exact tensor expansion

For each coordinate write the ideal table as the approximant plus its
error. Every term we discard contains many error factors. Their small
loss compensates for the number of terms. Each retained term has just
a few expensive factors. Its selection cost is paid at the middle sites.
-/
namespace QuantumCDS.Geometry
open Matrix Finset Real
noncomputable section

def keep (t : ℕ) : Finset (Finset (Fin t)) :=
  univ.powerset.filter fun S => S.card ≤ t/65536

lemma cost_keep (t : ℕ) : logb 2 ((keep t).card : ℝ) ≤ t/3000 := by
  let a := (2:ℝ)^16
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hk : 0 < (keep t).card := card_pos.mpr ⟨∅, by simp [keep]⟩
  have he : (∑ S ∈ (univ : Finset (Fin t)).powerset, a⁻¹ ^ S.card) = (a⁻¹+1)^t := by
    have H := Finset.prod_add (fun _ => a⁻¹) (fun _ => (1:ℝ)) (univ : Finset (Fin t))
    simpa using H.symm
  have h : ((keep t).card : ℝ) ≤ a^(t/65536) * (a⁻¹+1)^t := by
    rw [← he,mul_sum]
    calc
      _ = ∑ _ ∈ keep t, (1:ℝ) := by simp
      _ ≤ ∑ S ∈ keep t, a^(t/65536) * a⁻¹ ^ S.card := by
        refine sum_le_sum fun S hS => ?_
        rw [inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
        exact pow_le_pow_right₀ ha (mem_filter.mp hS).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hc : logb 2 (a⁻¹+1) ≤ 1/30000 := by
    rw [logb,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    have ll := log_le_sub_one_of_pos (by positivity : 0 < a⁻¹+1)
    unfold a at *
    linarith [log_two_gt_d9]
  have hw : (↑(t/65536:ℕ) : ℝ) * 65536 ≤ t := by exact_mod_cast Nat.div_mul_le_self t 65536
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h).trans
  rw [logb_mul (by positivity) (by positivity), logb_pow 2 a,logb_pow 2 (a⁻¹+1),
    show logb 2 a = 16 by unfold a; simp [logb_pow]]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) t)]

def tolerance : ℝ := ((2:ℝ)^64)⁻¹ ^ 65536

lemma tol_pos : 0 < tolerance := by unfold tolerance; positivity
lemma tol_le : tolerance ≤ 1 := pow_le_one₀ (by positivity)
  (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

variable {t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

lemma term_small {L R : Fin t → Matrix I I ℂ} (hl : ∀ i, loss (L i) ≤ 2)
    (hr : ∀ i, loss (R i) ≤ tolerance) {S : Finset (Fin t)} (hS : S ∉ keep t) :
    loss (term L R S) ≤ (2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t := by
  have hs : t ≤ 65536 * S.card := by simp [keep] at hS; omega
  have hd : tolerance^S.card ≤ ((2:ℝ)^64)⁻¹ ^ t := by
    rw [tolerance,← pow_mul]
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hs
  rw [term,tensor_loss]
  calc
    _ ≤ ∏ i : Fin t, ((2:ℝ) * (if i ∈ S then tolerance else 1)) := by
      refine prod_le_prod₀ (fun _ _ => loss_nonneg _) fun i _ => ?_
      split
      · linarith [hr i,tol_pos]
      · simpa using hl i
    _ = (2:ℝ)^t * tolerance^S.card := by
      rw [prod_mul_distrib,prod_ite_mem]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

def truncated (L R : Fin t → Matrix I I ℂ) := ∑ S ∈ keep t, term L R S

lemma loss_discard {L R : Fin t → Matrix I I ℂ} (hl : ∀ i, loss (L i) ≤ 2)
    (hr : ∀ i, loss (R i) ≤ tolerance) :
    loss (tensor (fun i => R i + L i) - truncated L R) ≤ ((2:ℝ)^62)⁻¹ ^ t := by
  let D := (univ : Finset (Fin t)).powerset \ keep t
  have hh : keep t ⊆ (univ : Finset (Fin t)).powerset := filter_subset _ _
  rw [tensor_expand,truncated,← sum_sdiff_eq_sub hh]
  apply (Estimate.loss_sum_le _ _).trans
  have hk : (D.card : ℝ) ≤ (2:ℝ)^t := by
    exact_mod_cast (card_le_card (sdiff_subset (s := (univ : Finset (Fin t)).powerset)
      (t := keep t))).trans_eq (by simp)
  calc
    _ ≤ ∑ _ ∈ D, (2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t :=
      sum_le_sum fun _ h => term_small hl hr (mem_sdiff.mp h).2
    _ = D.card * ((2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^t * (2^t * ((2:ℝ)^64)⁻¹ ^ t) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow]; congr 1; norm_num

end
end QuantumCDS.Geometry
