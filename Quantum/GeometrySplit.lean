import Quantum.GeometrySmall
import Quantum.ProjectionNuclear

/-! # Splitting off large singular values before the wire argument -/
namespace QuantumCDS.Geometry
open Matrix Finset Real Loss
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

lemma truncate_loss (M : Matrix I I ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ J : Matrix I I ℂ, a * J.rank ≤ ∑ i, √(singular M i) ∧
      (∑ i, ∑ j, ‖(M-J) i j‖^2) ≤ (Fintype.card I : ℝ)*(a^2)^2 := by
  let high (i : I) := if a^2 < singular M i then singular M i else 0
  let low (i : I) := if a^2 < singular M i then 0 else singular M i
  let mask (i : I) : ℝ := if a^2 < singular M i then 0 else 1
  let J := form M high
  refine ⟨J,?_,?_⟩
  · have hr : (J.rank : ℝ) ≤ ((univ.filter (fun i => high i ≠ 0)).card : ℝ) :=
      Nat.cast_le.mpr (form_rank M high)
    apply (mul_le_mul_of_nonneg_left hr ha.le).trans
    rw [← sum_boole, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : a^2 < singular M i
    · have h0 := lt_trans (sq_pos_of_pos ha) h
      simpa [high,h,h0.ne'] using (Real.le_sqrt_of_sq_le h.le)
    · simp [high,h,Real.sqrt_nonneg]
  have hsub : M-J = form M low := by
    have hs : (fun i => low i + high i) = singular M := by
      funext i
      unfold low high
      split <;> simp
    apply sub_eq_iff_eq_add.mpr
    rw [show J = form M high from rfl,form,form,← add_mul,← mul_add,D_add,hs]
    exact (reconstruct M).symm
  have he : (M-J) * V M = M * V M * D mask := by
    have hs : (fun i => singular M i * mask i) = low := by
      funext i
      unfold low mask
      split <;> simp
    rw [hsub,form,mul_assoc,star_V,mul_one,← U_mul, mul_assoc,D_mul,hs]
  have hg : ((M-J) * V M)ᴴ * ((M-J) * V M) = D (fun i => low i ^ 2) := by
    rw [he,conjTranspose_mul,D_star,← mul_assoc,mul_assoc (D mask),Loss.gram,D_mul,D_mul]
    congr 1
    funext i
    unfold mask low
    split <;> simp
  have hn (i) : 0 ≤ low i := by unfold low; split <;> simp [sn]
  rw [← singular_sum_sq, sum_singular_of_gram (V_star M) hn hg (fun x => x^2)]
  have hs : ∀ i, low i ^ 2 ≤ (a ^ 2) ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (hn _) ?_ 2
    unfold low
    split <;> [positivity; linarith]
  simpa using sum_le_sum (s := univ) (fun i _ => hs i)

lemma split_small [Nonempty I] {t : ℕ} (ht : 1 ≤ t) (M : Matrix I I ℂ)
    (h : loss M ≤ ((2:ℝ)^62)⁻¹ ^ t) :
    ∃ J : Matrix I I ℂ, (2:ℕ)^(10*t)*J.rank ≤ Fintype.card I ∧
      (∑ i, ∑ j, ‖(M-J) i j‖^2) ≤ (Fintype.card I : ℝ)*(((2:ℝ)^40)⁻¹)^2 := by
  obtain ⟨J,hr,he⟩ := truncate_loss M (show 0 < ((2:ℝ)^20)⁻¹ by positivity)
  have hn : (0:ℝ) < Fintype.card I := by positivity
  rw [loss,div_le_iff₀ hn] at h
  refine ⟨J,?_,he.trans_eq (by norm_num)⟩
  have ht' : (2:ℝ)^(10*t) * 2^20 ≤ (2^62)^t := by
    rw [← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp := hr.trans h
  rw [inv_pow,inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)] at hp
  have hw : (2:ℝ)^(10*t)*J.rank ≤ Fintype.card I := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^20)
    linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) J.rank)]
  exact_mod_cast hw

end
end QuantumCDS.Geometry
