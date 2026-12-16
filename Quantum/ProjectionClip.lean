import Quantum.ProjectionSigns

/-!
# Clipping the sign projections

Clip each factor separately to preserve a rank-one factorization. The
fourth moment controls both the lost first moment and the second moment
of the product. The threshold is on the squared norm.
-/
namespace QuantumCDS.Projection
open Finset
open scoped BigOperators
noncomputable section

def clip (T : ℝ) (x : ℂ) : ℂ := if ‖x‖ ^ 2 ≤ T then x else 0

variable {T : ℝ}

private theorem clip_le (hT : 0 ≤ T) (x : ℂ) : ‖clip T x‖ ^ 2 ≤ T := by
  unfold clip
  split
  · assumption
  · simpa

theorem clip_bound (hT : 0 ≤ T) (x y : ℂ) : ‖clip T x * clip T y‖ ≤ T := by
  rw [norm_mul]
  nlinarith [clip_le hT x, clip_le hT y, sq_nonneg (‖clip T x‖ - ‖clip T y‖)]

private theorem clip_sq (T : ℝ) (x y : ℂ) :
    2 * ‖clip T x * clip T y‖ ^ 2 ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 := by
  unfold clip
  split_ifs <;> simp only [norm_mul, norm_zero] <;>
    nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2), sq_nonneg (‖x‖ ^ 2), sq_nonneg (‖y‖ ^ 2)]

private theorem clip_loss (x y : ℂ) :
    T * ‖x*y - clip T x * clip T y‖ ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 := by
  by_cases hh : ‖x‖ ^ 2 ≤ T ∧ ‖y‖ ^ 2 ≤ T
  · simp only [clip, hh.1, hh.2, ↓reduceIte, sub_self, norm_zero, mul_zero]
    positivity
  have he : clip T x * clip T y = 0 := by
    by_cases h : ‖x‖ ^ 2 ≤ T
    · simp [clip, show ¬ ‖y‖ ^ 2 ≤ T from fun hy => hh ⟨h,hy⟩]
    · simp [clip,h]
  rw [he, sub_zero, norm_mul]
  let M := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ M := le_max_left _ _
  have hy : ‖y‖ ≤ M := le_max_right _ _
  have hm := (norm_nonneg _).trans hx
  have ht : T ≤ M^2 := by
    by_contra! h
    exact hh ⟨(pow_le_pow_left₀ (norm_nonneg _) hx 2).trans h.le,
      (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans h.le⟩
  calc
    _ ≤ M^2 * (M*M) := mul_le_mul ht
      (mul_le_mul hx hy (norm_nonneg _) hm) (by positivity) (sq_nonneg _)
    _ = M^4 := by ring
    _ ≤ _ := by
      unfold M
      rcases le_total ‖x‖ ‖y‖ with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)

variable {K : Type} [Fintype K] [DecidableEq K] {u v : K → ℂ}

private theorem fourth_sum (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) :
    (𝔼 σ, (‖signs u univ σ‖ ^ 4 + ‖signs v univ σ‖ ^ 4)) ≤ 6 := by
  rw [expect_add_distrib]
  apply le_trans (add_le_add (signs_fourth u univ) (signs_fourth v univ))
  have hu' := pow_le_pow_left₀ (by positivity : 0 ≤ ∑ k, ‖u k‖ ^ 2) hu 2
  have hv' := pow_le_pow_left₀ (by positivity : 0 ≤ ∑ k, ‖v k‖ ^ 2) hv 2
  linarith

theorem clipped_second (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) (T : ℝ) :
    (𝔼 σ, ‖clip T (signs u univ σ) * clip T (signs v univ σ)‖ ^ 2) ≤ 3 := by
  have h := expect_le_expect (s := univ) (fun σ _ =>
    clip_sq T (signs u univ σ) (signs v univ σ))
  rw [← mul_expect] at h
  linarith [fourth_sum hu hv]

theorem clipped_bias (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1)
    (hT : 0 ≤ T) :
    T * ‖(∑ k, u k * v k) - (𝔼 σ, clip T (signs u univ σ) * clip T (signs v univ σ))‖ ≤ 6 := by
  rw [← signs_bilinear u v univ, ← expect_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hT)
  rw [mul_expect]
  exact (expect_le_expect (fun _ _ => clip_loss _ _)).trans (fourth_sum hu hv)

end
end QuantumCDS.Projection
