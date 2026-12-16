import Quantum.Estimate

/-!
# Scalar dyadic inequalities for entropy estimation

At each dimensionless eigenvalue we control the rounded logarithm,
the geometric sum of the large terms, and the sum of variances of the
small terms. The inequalities include zero eigenvalues.
-/

namespace QuantumCDS.Estimate
open Finset
noncomputable section

def low (x : ℝ) (j : ℕ) := if x ≤ 2 ^ j then x else 0
def high (x : ℝ) (j : ℕ) := if x ≤ 2 ^ j then 0 else x

lemma low_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ low x j := by
  unfold low
  split <;> simp [hx]

lemma high_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ high x j := by
  unfold high
  split <;> simp [hx]

lemma low_add_high (x : ℝ) (j : ℕ) : low x j + high x j = x := by
  unfold low high
  split <;> simp

lemma entropy_lower {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hl
  have hh := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at hh
  linarith

private lemma entropy_floor {x : ℝ} (hx : 0 ≤ x) : -(3/4) ≤ x * Real.logb 2 x := by
  have hl := entropy_lower (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at hl
  have hs := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg x)
  rw [mul_sub, ← mul_assoc, Real.mul_self_sqrt hx] at hs
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  nlinarith [Real.log_two_gt_d9, Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1/2)]

private lemma log_pow_two (m : ℕ) : Real.logb 2 ((2:ℝ)^m) = m := by
  rw [Real.logb_pow, Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one]

lemma entropy_upper {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : x ≤ 2 ^ m) :
    x * Real.logb 2 x ≤ x * m := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left
    ((Real.logb_le_logb_of_le (by norm_num) h hm).trans_eq (log_pow_two m)) hx

private lemma pow_le {j m : ℕ} (hj : j ∈ range (m+1)) : (2:ℝ)^j ≤ 2^m :=
  pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hj))

lemma rounded {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : x ≤ 2 ^ m) :
    x * Real.logb 2 x ≤ ∑ j ∈ range m, high x j ∧
    ∑ j ∈ range m, high x j ≤ x * Real.logb 2 x + x + 3/4 := by
  induction m with
  | zero =>
    have hu := entropy_upper hx hm
    simp only [Nat.cast_zero, mul_zero] at hu
    rw [sum_range_zero]
    exact ⟨hu, by linarith [entropy_floor hx]⟩
  | succ m ih =>
    by_cases h : x ≤ 2 ^ m
    · simpa [sum_range_succ, high, h] using ih h
    · have he : ∑ j ∈ range (m+1), high x j = x * (m+1 : ℕ) := by
        calc
          _ = ∑ _j ∈ range (m+1), x := by
            refine sum_congr rfl fun j hj => ?_
            exact ite_eq_right (fun h' => h (h'.trans (pow_le hj)))
          _ = _ := by simp [mul_comm]
      rw [he]
      refine ⟨entropy_upper hx hm, ?_⟩
      have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by positivity) (le_of_not_ge h)
      rw [log_pow_two] at hl
      push_cast
      linarith [mul_le_mul_of_nonneg_left hl hx]

private lemma partial_low {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : x ≤ 2 ^ m) :
    (∑ j ∈ range m, low x j ^ 2 / 2 ^ j) + 2 * x^2 / 2^m ≤ 2*x := by
  induction m with
  | zero =>
    simp only [sum_range_zero, zero_add, pow_zero, div_one] at *
    nlinarith
  | succ m ih =>
    by_cases h : x ≤ 2^m
    · rw [sum_range_succ, show low x m = x from ite_eq_left h, pow_succ (2:ℝ) m]
      have he : 2 * x ^ 2 / (2 ^ m * 2) = x ^ 2 / (2^m : ℝ) := by ring
      rw [he]
      rw [add_assoc, ← two_mul, ← mul_div_assoc]
      exact ih h
    · have he : ∑ j ∈ range (m+1), low x j ^ 2 / 2 ^ j = 0 := by
        apply sum_eq_zero
        intro j hj
        have h' : ¬ x ≤ 2 ^ j := fun hj' => h (hj'.trans (pow_le hj))
        simp [low, h']
      rw [he, zero_add, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hm hx]

lemma low_bound {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : x ≤ 2 ^ m) :
    (∑ j : Fin m, low x j.val ^ 2 / 2 ^ j.val) ≤ 2*x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => low x j ^ 2 / 2 ^ j)]
  exact (le_add_of_nonneg_right (by positivity)).trans (partial_low hx hm)

private lemma geometric (m : ℕ) :
    ∑ j ∈ range (m+1), Real.sqrt (2^j) ≤ 24/7 * Real.sqrt (2^m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ _ (m+1), pow_succ, Real.sqrt_mul (by positivity)]
    have hs : (24/17:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (2 ^ m))]

lemma high_bound {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ j : Fin m, Real.sqrt (2^j.val) * Real.sqrt (high x j.val) ≤ 24/7 * x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.sqrt (2^j) * Real.sqrt (high x j))]
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    by_cases h : x ≤ 2^m
    · simpa [sum_range_succ, high, h] using ih
    · calc
        _ = (∑ j ∈ range (m+1), Real.sqrt (2^j)) * Real.sqrt x := by
          rw [sum_mul]
          refine sum_congr rfl fun j hj => ?_
          have h' : ¬ x ≤ 2 ^ j := fun hj' => h (hj'.trans (pow_le hj))
          simp [high, h']
        _ ≤ 24/7 * Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right ((geometric m).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge h)) (by norm_num)))
            (Real.sqrt_nonneg _)
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hx]

end
end QuantumCDS.Estimate
