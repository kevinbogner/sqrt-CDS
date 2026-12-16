import Mathlib

/-!
# Moments of finite random sign projections

A uniform sign vector gives an unbiased rank-one estimator for a bilinear
pairing. Flipping one sign at a time proves the second and fourth moment
bounds with no restriction on the dimension.
-/

namespace QuantumCDS.Projection
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

def signs (u : K → ℂ) (s : Finset K) (σ : K → Bool) : ℂ :=
  ∑ i ∈ s, if σ i then u i else -u i

private def flip (i : K) (σ : K → Bool) : K → Bool :=
  fun k => if i = k then !σ k else σ k

omit [Fintype K] in
private theorem flip_twice (i : K) (σ : K → Bool) : flip i (flip i σ) = σ := by
  funext k
  by_cases h : i = k <;> simp [flip,h]

private theorem pair_average {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    (i : K) (f : (K → Bool) → E) :
    (𝔼 σ, (f σ + f (flip i σ))) = (𝔼 σ, f σ) + (𝔼 σ, f σ) := by
  let e : Equiv.Perm (K → Bool) := ⟨flip i, flip i, flip_twice i, flip_twice i⟩
  rw [expect_add_distrib]
  exact congrArg ((𝔼 σ, f σ) + ·) (Fintype.expect_equiv e (fun σ => f (flip i σ)) f (fun _ => rfl))

omit [Fintype K] in
private theorem signs_pair (u : K → ℂ) {s : Finset K} {i : K} (hi : i ∉ s) (σ : K → Bool) :
    signs u (insert i s) σ =
      (signs u s σ + if σ i then u i else -u i) ∧
    signs u (insert i s) (flip i σ) =
      (signs u s σ - if σ i then u i else -u i) := by
  have he : signs u s (flip i σ) = signs u s σ := by
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [flip, hij]
  have h (τ : K → Bool) : signs u (insert i s) τ =
      signs u s τ + if τ i then u i else -u i := by
    rw [signs, sum_insert hi, add_comm, signs]
  rw [h, h, he]
  cases hs : σ i <;> simp [flip, hs, sub_eq_add_neg]

theorem signs_bilinear (u v : K → ℂ) (s : Finset K) :
    (𝔼 σ, signs u s σ * signs v s σ) = ∑ i ∈ s, u i * v i := by
  induction s using Finset.induction_on with
  | empty => simp [signs]
  | @insert i s hi ih =>
    have h := pair_average i (fun σ => signs u (insert i s) σ * signs v (insert i s) σ)
    have pair (σ : K → Bool) :
        signs u (insert i s) σ * signs v (insert i s) σ +
        signs u (insert i s) (flip i σ) * signs v (insert i s) (flip i σ) =
        2 * (u i * v i + signs u s σ * signs v s σ) := by
      rw [(signs_pair u hi σ).1, (signs_pair v hi σ).1,
          (signs_pair u hi σ).2, (signs_pair v hi σ).2]
      cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    simp only [pair, ← mul_expect, expect_add_distrib, Fintype.expect_const, ih] at h
    rw [sum_insert hi]
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [h, two_mul]

private theorem norm_pair (x y : ℂ) :
    ‖x+y‖ ^ 2 + ‖x-y‖ ^ 2 = 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem signs_second (u : K → ℂ) (s : Finset K) :
    (𝔼 σ, ‖signs u s σ‖ ^ 2) = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signs]
  | @insert i s hi ih =>
    have h := pair_average i (fun σ => ‖signs u (insert i s) σ‖ ^ 2)
    have pair (σ : K → Bool) :
        ‖signs u (insert i s) σ‖ ^ 2 + ‖signs u (insert i s) (flip i σ)‖ ^ 2 =
        2 * (‖u i‖ ^ 2 + ‖signs u s σ‖ ^ 2) := by
      rw [(signs_pair u hi σ).1, (signs_pair u hi σ).2, norm_pair]
      cases σ i <;> simp
    simp only [pair, ← mul_expect, expect_add_distrib, Fintype.expect_const, ih] at h
    rw [sum_insert hi]
    linarith

private theorem fourth_pair (x y : ℂ) :
    ‖x+y‖ ^ 4 + ‖x-y‖ ^ 4 ≤
      2 * (‖y‖ ^ 4 + 6 * ‖y‖ ^ 2 * ‖x‖ ^ 2 + ‖x‖ ^ 4) := by
  have h := sq_le_sq.mpr ((Complex.abs_re_le_norm (x * conj y)).trans_eq
    (abs_of_nonneg (norm_nonneg _)).symm)
  rw [norm_mul, Complex.norm_conj] at h
  rw [pow_mul ‖x+y‖ 2 2, pow_mul ‖x-y‖ 2 2, Complex.sq_norm,
    Complex.sq_norm (x-y), Complex.normSq_add, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  linarith

theorem signs_fourth (u : K → ℂ) (s : Finset K) :
    (𝔼 σ, ‖signs u s σ‖ ^ 4) ≤ 3 * (∑ i ∈ s, ‖u i‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signs]
  | @insert i s hi ih =>
    have h :
        (𝔼 σ, (‖signs u (insert i s) σ‖ ^ 4 + ‖signs u (insert i s) (flip i σ)‖ ^ 4)) ≤
        (𝔼 σ, 2 * (‖u i‖ ^ 4 + 6 * ‖u i‖ ^ 2 * ‖signs u s σ‖ ^ 2 + ‖signs u s σ‖ ^ 4)) := by
      refine expect_le_expect fun σ _ => ?_
      rw [(signs_pair u hi σ).1, (signs_pair u hi σ).2]
      apply le_trans (fourth_pair _ _)
      cases σ i <;> simp
    rw [pair_average i (fun σ => ‖signs u (insert i s) σ‖ ^ 4)] at h
    simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, signs_second] at h
    rw [sum_insert hi]
    linarith [sq_nonneg (‖u i‖ ^ 2)]

end
end QuantumCDS.Projection
