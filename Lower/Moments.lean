import Lower.Trials

/-! A finite form of inverse sampling. The reciprocal of the time just
before the last required hit estimates the success probability. -/
namespace ExplicitCDS.Hit
open Finset
noncomputable section

/-- Value of the estimator for k+1 hits, with the last hit at time t+1.
At impossible early times it is extended to one. -/
def estimate (k t : ℕ) : ℝ := if t ≤ k then 1 else (k : ℝ) / t

variable {p : ℝ}

@[simp] theorem estimate_zero (k : ℕ) : estimate k 0 = 1 := by simp [estimate]

theorem estimate_nonneg (k t : ℕ) : 0 ≤ estimate k t := by
  unfold estimate
  split <;> positivity

theorem estimate_le (k t : ℕ) : estimate k t ≤ 1 := by
  unfold estimate
  split
  · exact le_rfl
  · rename_i h
    exact div_le_one_of_le₀ (by exact_mod_cast le_of_not_ge h) (by positivity)

theorem estimate_anti (k : ℕ) : Antitone (estimate k) := by
  intro i j h
  by_cases hi : i ≤ k
  · rw [show estimate k i = 1 by simp [estimate, hi]]
    exact estimate_le _ _
  · have hj : ¬ j ≤ k := by omega
    simp only [estimate, hi, hj, ↓reduceIte]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast h)

theorem estimate_succ (k i : ℕ) (h : k ≤ i) :
    estimate (k+1) (i+1) = ((k:ℝ)+1)/(i+1) := by
  rcases h.eq_or_lt with rfl | lt
  · simp [estimate, div_self (show (k:ℝ)+1 ≠ 0 by positivity)]
  · simp [estimate, not_le.mpr lt]

theorem early (p : ℝ) (k t : ℕ) (ht : t < k) : hit p k t = 0 := by
  simp [hit, atom, Nat.choose_eq_zero_of_lt ht]

theorem shift (p : ℝ) (k i : ℕ) :
    hit p (k+1) (i+1) * estimate (k+1) (i+1) = p * hit p k i := by
  by_cases h : k ≤ i
  · rw [estimate_succ k i h]
    have hc : ((i:ℝ)+1) * i.choose k = ((i+1).choose (k+1) : ℝ) * (k+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq i k
    unfold hit atom
    rw [Nat.add_sub_add_right, pow_succ]
    field_simp
    linear_combination -p ^ 2 * p ^ k * (1 - p) ^ (i-k) * hc
  · rw [early p _ _ (by omega : i+1 < k+1), early p _ _ (by omega : i < k)]
    ring

theorem first (p : ℝ) (k L : ℕ) :
    ∑ i ∈ range (L+1), hit p (k+1) i * estimate (k+1) i = p * cdf p (k+1) L := by
  rw [sum_range_succ', early p (k+1) 0 (by omega), zero_mul, add_zero]
  simp_rw [shift]
  rw [← mul_sum, sum_hit]

theorem shift_sq (hp : p ∈ Set.Icc (0:ℝ) 1) (k i : ℕ) :
    hit p (k+2) (i+1) * estimate (k+2) (i+1)^2 ≤
      (1+1/((k:ℝ)+1)) * p * (hit p (k+1) i * estimate (k+1) i) := by
  rw [sq, ← mul_assoc, shift]
  by_cases h : k+1 ≤ i
  · have h' : estimate (k+2) (i+1) ≤ (1+1/((k:ℝ)+1)) * estimate (k+1) i := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [estimate_succ (k+1) _ (by omega), show k+1+j = (k+j)+1 by omega,
          estimate_succ k _ (by omega)]
      push_cast
      field_simp
      nlinarith
    have := mul_le_mul_of_nonneg_left h' (mul_nonneg hp.1 (hit_nonneg hp (k+1) i))
    convert this using 1
    ring
  · rw [early p _ _ (by omega : i < k+1)]
    simp

theorem second (hp : p ∈ Set.Icc (0:ℝ) 1) (k L : ℕ) :
    (∑ i ∈ range (L+1), hit p (k+2) i * estimate (k+2) i ^ 2) ≤
      (1+1/((k:ℝ)+1)) * p^2 := by
  rw [sum_range_succ', early p (k+2) 0 (by omega), zero_mul, add_zero]
  refine le_trans (sum_le_sum (fun i _ => shift_sq hp k i)) ?_
  rw [← mul_sum]
  cases L with
  | zero =>
    rw [range_zero, sum_empty, mul_zero]
    positivity
  | succ L =>
    rw [first]
    calc
      _ = (1+1/((k:ℝ)+1)) * p^2 * cdf p (k+1) L := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (cdf_mem hp _ _).2

end
end ExplicitCDS.Hit
