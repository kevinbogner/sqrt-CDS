import Quantum.FlatMass

/-!
# Flattening local eigenvalues with uniform padding

For dimension d and row set A use the common dimension
`(card A + 1) * (d + 1)`. The finite logarithmic partition loses
at most ε of the edge weight. Each row is copied enough times to make
its normalized weight bounded by a fixed power of the input dimension.
-/
namespace QuantumCDS.Flat
open Finset

private theorem scale_bound {d N : ℕ} {u : ℝ} (hd : 1 ≤ (d:ℝ)) (hu : 1 ≤ u) :
    (2:ℝ)^(N * Real.logb 2 (u*(d:ℝ)^3)) * (d+1) ≤
      (2:ℝ)^((1+N*(3+Real.logb 2 u))*(1+Real.logb 2 d)) := by
  have hd' : 0 < (d:ℝ) := by linarith
  have hu' : 0 < u := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hlog : N * Real.logb 2 (u*(d:ℝ)^3) + (1 + Real.logb 2 d) ≤
      (1+N*(3+Real.logb 2 u))*(1+Real.logb 2 d) := by
    rw [Real.logb_mul hu'.ne' (by positivity), Real.logb_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (mul_nonneg (Real.logb_nonneg hb hu) (Real.logb_nonneg hb hd)), Nat.cast_nonneg (α := ℝ) N]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hb.le hlog)
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) hd']
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem coarsen {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ (A E : Type) [Fintype A] [Fintype E], ∃ D : ℕ, 1 ≤ D ∧
        ∀ (l : A → ℝ) (r : E → ℝ) (W : A → E → ℝ),
          (∀ a, 0 ≤ l a) → (∀ e, 0 ≤ r e) → (∀ a e, 0 ≤ W a e) →
          (∑ a, l a) ≤ d → (∑ e, r e) ≤ d → (∑ a, ∑ e, W a e) ≤ 1 →
          (∀ a e, l a = 0 → W a e = 0) → (∀ a e, r e = 0 → W a e = 0) →
          (∀ e, (∑ a, W a e / l a) ≤ 2*(d:ℝ)^2) →
          (∀ a, (∑ e, W a e / r e) ≤ 2*(d:ℝ)^2) →
          ∃ (m : A → ℕ) (k : E → ℕ), (∀ a, 1 ≤ m a) ∧ (∀ e, 1 ≤ k e) ∧
            (∑ a, m a) ≤ D ∧ (∀ a, l a * D ≤ (2:ℝ)^(C*(1+Real.logb 2 d))*m a) ∧
            (∑ a, ∑ e, if m a = k e then 0 else W a e) ≤ ε := by
  let N := ⌈2/ε⌉₊
  let u := 8/ε
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNu : 2 ≤ (N:ℝ)*ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hu : 1 < u := (lt_div_iff₀ hε).mpr (by linarith)
  refine ⟨1 + N*(3+Real.logb 2 u), ?_, ?_⟩
  · have := Real.logb_pos (by norm_num : (1:ℝ) < 2) hu
    exact le_add_of_nonneg_right (by positivity)
  intro d hd A E _ _
  let n := Fintype.card A + 1
  refine ⟨n*(d+1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
  intro l r W hl hr hw hl' hr' hw' hl0 hr0 hi hj
  let T := u*(d:ℝ)^3
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hT : 1 < T := hu.trans_le (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hd'))
  have hsize : 1 + N/T * (4*(d:ℝ)^3) ≤ N*ε := by
    have hh : N/T * (4*(d:ℝ)^3) = N*ε/2 := by unfold T u; field_simp; ring
    linarith
  obtain ⟨s,hs⟩ := good_shift n hN hT hsize l r W hl hr hw hl' hr' hw' hl0 hr0 hi hj
  refine ⟨fun a => copies n T s (l a), fun e => copies n T s (r e),
    fun _ => copies_pos _ _ _ _, fun _ => copies_pos _ _ _ _, ?_, ?_, hs⟩
  · have hc : (Fintype.card A : ℝ) ≤ n := by unfold n; simp
    have hsum : (∑ a, (copies n T s (l a) : ℝ)) ≤ n*((d:ℝ)+1) := by
      calc
        _ ≤ ∑ a, ((n:ℝ)*l a + 1) := sum_le_sum fun a _ => copies_le n hT s (hl a)
        _ = n*(∑ a, l a) + (Fintype.card A : ℝ) := by
          simp [sum_add_distrib, ← mul_sum]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hsum
  · intro a
    push_cast
    calc
      _ = l a * n * ((d:ℝ)+1) := by ring
      _ ≤ ((2:ℝ)^(N*Real.logb 2 T) * (copies n T s (l a) : ℝ)) * (d+1) :=
        mul_le_mul_of_nonneg_right (le_copies n hT s (hl a)) (by positivity)
      _ = (2:ℝ)^(N*Real.logb 2 T) * (d+1) * (copies n T s (l a) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (scale_bound hd' hu.le) (by positivity)

end QuantumCDS.Flat
