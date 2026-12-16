import Quantum.ProjectionClip
import Quantum.ProjectionComplex

/-!
# Dimension-free approximation of a bilinear table

Each random sign vector gives two scalar projections. We clip the factors
separately, estimate the resulting bias, and choose a common short sample
that works for all pairs. The length does not depend on the dimension K.
-/
namespace QuantumCDS
open Finset Projection
open scoped BigOperators

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem approx_inner_at (u : I → K → ℂ) (v : J → K → ℂ)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) (hv : ∀ j, ∑ k, ‖v j k‖ ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m)
    (hmul : Real.log (2 + 4*(Fintype.card I : ℝ)*(Fintype.card J : ℝ)) ≤ m * a^2/256) :
    ∃ (A : I → Fin m → ℂ) (B : J → Fin m → ℂ),
      ∀ i j, ‖(∑ k, u i k * v j k) - (∑ l, A i l * B j l)‖ ≤ a := by
  classical
  let z (p : I × J) (σ : K → Bool) :=
    clip (12/a) (signs (u p.1) univ σ) * clip (12/a) (signs (v p.2) univ σ)
  have hc : Real.log (2 + 4*(Fintype.card (I × J) : ℝ)) ≤ m * a^2/256 := by
    simpa only [Fintype.card_prod, Nat.cast_mul, mul_assoc] using hmul
  obtain ⟨p,hp⟩ := sample_complex z ha (fun _ _ => clip_bound (by positivity) _ _)
    (fun ij => clipped_second (hu ij.1) (hv ij.2) _) hm hc
  refine ⟨fun i l => clip (12/a) (signs (u i) univ (p l)) / m,
          fun j l => clip (12/a) (signs (v j) univ (p l)), fun i j => ?_⟩
  have he : ‖(∑ k, u i k * v j k) - (𝔼 σ, z (i,j) σ)‖ ≤ a/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 12/a)
    have h := clipped_bias (hu i) (hv j) (by positivity : 0 ≤ 12/a)
    exact h.trans_eq (by field_simp; ring)
  have he' := hp (i,j)
  rw [Fintype.expect_eq_sum_div_card (fun l => z (i,j) (p l)), Fintype.card_fin] at he'
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 σ, z (i,j) σ) _).trans
    ((add_le_add he he').trans_eq (by ring))

theorem approx_inner (u : I → K → ℂ) (v : J → K → ℂ)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) (hv : ∀ j, ∑ k, ‖v j k‖ ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) (_ha1 : a < 1) :
    ∃ (m : ℕ) (A : I → Fin m → ℂ) (B : J → Fin m → ℂ),
      (m : ℝ) ≤ 1 + 256 * Real.log (2 + 4*(Fintype.card I : ℝ)*(Fintype.card J : ℝ)) / a^2 ∧
      ∀ i j, ‖(∑ k, u i k * v j k) - (∑ l, A i l * B j l)‖ ≤ a := by
  let N := 2 + 4*(Fintype.card I : ℝ)*(Fintype.card J : ℝ)
  let m := ⌈256 * Real.log N / a^2⌉₊
  have hN : 1 < N := by
    unfold N
    exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_add_of_nonneg_right (by positivity))
  have hl := Real.log_pos hN
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmul : Real.log N ≤ m * a^2 / 256 := by
    have hc : 256 * Real.log N / a^2 ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at hc
    linarith
  obtain ⟨A,B,h⟩ := approx_inner_at u v hu hv ha hm hmul
  refine ⟨m,A,B,?_,h⟩
  rw [add_comm]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 256 * Real.log N / a^2)).le

end QuantumCDS
