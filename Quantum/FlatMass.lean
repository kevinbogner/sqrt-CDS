import Quantum.FlatShift

/-!
# Separated mass

For pairs within a factor T of each other we count at most one bad
shift. For distant pairs the two weighted inverse sums give a tail
bound. This avoids integrating the distance between logarithms.
-/
namespace QuantumCDS.Flat
open Finset

variable {N : ℕ} {T x y w : ℝ}

private theorem near_mass (n N : ℕ) (hT : 1 < T) (hx : 0 < x) (hy : 0 < y)
    (hw : 0 ≤ w) (hxy : x ≤ T*y) (hyx : y ≤ T*x) :
    (∑ s : Fin N, if copies n T s x = copies n T s y then 0 else w) ≤ w := by
  by_cases h : ∃ t : Fin N, copies n T t x ≠ copies n T t y
  · obtain ⟨t, ht⟩ := h
    rw [sum_eq_single t]
    · simp [ht]
    · intro s _ hst
      exact ite_eq_left (by
        by_contra hs
        exact hst (separated_unique n hT hx hy hxy hyx hs ht))
    · simp
  · push Not at h
    simpa [h] using hw

private theorem edge_mass (n N : ℕ) (hT : 1 < T) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hx0 : x = 0 → w = 0) (hy0 : y = 0 → w = 0) :
    (∑ s : Fin N, if copies n T s x = copies n T s y then 0 else w) ≤
      w + N/T * (x*(w/y) + y*(w/x)) := by
  have ht : 0 < T := by linarith
  rcases eq_or_lt_of_le hx with h|hx'
  · simp [hx0 h.symm]
  rcases eq_or_lt_of_le hy with h|hy'
  · simp [hy0 h.symm]
  by_cases h : x ≤ T*y ∧ y ≤ T*x
  · exact (near_mass n N hT hx' hy' hw h.1 h.2).trans (le_add_of_nonneg_right (by positivity))
  have hfar : T * w ≤ x*(w/y) + y*(w/x) := by
    rcases not_and_or.mp h with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc
        T*w = T*y*(w/y) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      calc
        T*w = T*x*(w/x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  calc
    _ ≤ ∑ _s : Fin N, w := sum_le_sum fun s _ => by split <;> simp [hw]
    _ = N/T * (T*w) := by simp; field_simp
    _ ≤ _ := le_add_of_nonneg_of_le hw (mul_le_mul_of_nonneg_left hfar (by positivity))

variable {A E : Type} [Fintype A] [Fintype E] {d : ℕ}

private theorem inverse_sum (l : A → ℝ) (r : E → ℝ) (W : A → E → ℝ)
    (hl : ∀ a, 0 ≤ l a) (hl' : (∑ a, l a) ≤ d)
    (hinv : ∀ a, (∑ e, W a e / r e) ≤ 2*(d:ℝ)^2) :
    (∑ a, ∑ e, l a * (W a e / r e)) ≤ 2*(d:ℝ)^3 := by
  calc
    _ = ∑ a, l a * (∑ e, W a e / r e) := by simp only [mul_sum]
    _ ≤ ∑ a, l a * (2*(d:ℝ)^2) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinv a) (hl a)
    _ = (∑ a, l a) * (2*(d:ℝ)^2) := (sum_mul _ _ _).symm
    _ ≤ d * (2*(d:ℝ)^2) := mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by ring

theorem good_shift (n : ℕ) {ε : ℝ} (hN : 0 < N) (hT : 1 < T)
    (hsize : 1 + N/T * (4*(d:ℝ)^3) ≤ N*ε) (l : A → ℝ) (r : E → ℝ) (W : A → E → ℝ)
    (hl : ∀ a, 0 ≤ l a) (hr : ∀ e, 0 ≤ r e) (hw : ∀ a e, 0 ≤ W a e)
    (hl' : (∑ a, l a) ≤ d) (hr' : (∑ e, r e) ≤ d) (hw' : (∑ a, ∑ e, W a e) ≤ 1)
    (hl0 : ∀ a e, l a = 0 → W a e = 0) (hr0 : ∀ a e, r e = 0 → W a e = 0)
    (hi : ∀ e, (∑ a, W a e / l a) ≤ 2*(d:ℝ)^2)
    (hj : ∀ a, (∑ e, W a e / r e) ≤ 2*(d:ℝ)^2) :
    ∃ s : Fin N, (∑ a, ∑ e, if copies n T s (l a) = copies n T s (r e) then 0 else W a e) ≤ ε := by
  have ht : 0 < T := by linarith
  let f (s : Fin N) (a : A) (e : E) :=
    if copies n T s (l a) = copies n T s (r e) then 0 else W a e
  have hfar : (∑ a, ∑ e, (l a*(W a e/r e) + r e*(W a e/l a))) ≤ 4*(d:ℝ)^3 := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun a e => r e*(W a e/l a))]
    linarith [inverse_sum l r W hl hl' hj, inverse_sum r l (fun e a => W a e) hr hr' hi]
  have hsum : (∑ s, ∑ a, ∑ e, f s a e) ≤ ∑ _s : Fin N, ε := by
    calc
      _ = ∑ a, ∑ e, ∑ s, f s a e := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a, ∑ e, (W a e + N/T * (l a*(W a e/r e) + r e*(W a e/l a))) :=
        sum_le_sum fun a _ => sum_le_sum fun e _ =>
          edge_mass n N hT (hl a) (hr e) (hw a e) (hl0 a e) (hr0 a e)
      _ ≤ 1 + N/T * (4*(d:ℝ)^3) := by
        simp only [sum_add_distrib, ← mul_sum]
        exact add_le_add hw' (mul_le_mul_of_nonneg_left (by simpa only [sum_add_distrib,
          ← mul_sum] using hfar) (by positivity))
      _ ≤ _ := by simpa using hsize
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨s,hs⟩

end QuantumCDS.Flat
