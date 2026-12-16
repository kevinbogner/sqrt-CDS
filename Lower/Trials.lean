import Mathlib

/-! Probability of k or more successes by trial t, and the time of the
last required success. All formulas use finite sums. -/
namespace ExplicitCDS.Hit
open Finset
noncomputable section

/-- Probability of at least k hits in t trials. -/
def cdf (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | k + 1, t + 1 => p * cdf p k t + (1 - p) * cdf p (k + 1) t

/-- Probability of exactly k hits in t trials. -/
def atom (p : ℝ) (k t : ℕ) : ℝ :=
  (t.choose k : ℝ) * p ^ k * (1 - p) ^ (t - k)

/-- Probability the (k+1)-st hit is at position t+1. -/
def hit (p : ℝ) (k t : ℕ) : ℝ := p * atom p k t

variable {p q : ℝ}

@[simp] theorem zero_cdf (p : ℝ) (t : ℕ) : cdf p 0 t = 1 := by rw [cdf]
@[simp] theorem cdf_zero (p : ℝ) (k : ℕ) : cdf p (k+1) 0 = 0 := by rw [cdf]

theorem cdf_mem (hp : p ∈ Set.Icc (0:ℝ) 1) (k t : ℕ) : cdf p k t ∈ Set.Icc (0:ℝ) 1 := by
  induction t generalizing k with
  | zero => cases k <;> simp
  | succ t ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [cdf]
      have h := ih k
      have h' := ih (k+1)
      constructor
      · exact add_nonneg (mul_nonneg hp.1 h.1) (mul_nonneg (sub_nonneg.mpr hp.2) h'.1)
      · nlinarith [mul_le_mul_of_nonneg_left h.2 hp.1,
                   mul_le_mul_of_nonneg_left h'.2 (sub_nonneg.mpr hp.2)]

theorem atom_step (p : ℝ) (k t : ℕ) :
    atom p (k+1) (t+1) = p * atom p k t + (1-p) * atom p (k+1) t := by
  unfold atom
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
  by_cases h : k + 1 ≤ t
  · have eq : t - k = t - (k+1) + 1 := by omega
    rw [eq, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : t < k + 1)]
    push_cast
    ring

theorem atom_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (k t : ℕ) : 0 ≤ atom p k t := by
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem hit_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (k t : ℕ) : 0 ≤ hit p k t :=
  mul_nonneg hp.1 (atom_nonneg hp k t)

theorem cdf_diff (p : ℝ) (k t : ℕ) : cdf p k t - cdf p (k+1) t = atom p k t := by
  induction t generalizing k with
  | zero => cases k <;> simp [atom]
  | succ t ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [zero_cdf, atom, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        one_mul, Nat.sub_zero] at h
      rw [cdf, cdf, zero_cdf]
      simp only [atom, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        pow_succ]
      rw [← h]
      ring
    | succ k =>
      rw [cdf, cdf, atom_step, ← ih k, ← ih (k+1)]
      ring

theorem cdf_step (p : ℝ) (k t : ℕ) :
    cdf p (k+1) (t+1) = cdf p (k+1) t + hit p k t := by
  rw [cdf, hit, ← cdf_diff]
  ring

theorem sum_hit (p : ℝ) (k L : ℕ) :
    ∑ i ∈ range L, hit p k i = cdf p (k+1) L := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih, cdf_step]

theorem cdf_time (hp : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : Monotone (cdf p k) := by
  apply monotone_nat_of_le_succ
  intro t
  cases k with
  | zero => simp
  | succ k => rw [cdf_step]; exact le_add_of_nonneg_right (hit_nonneg hp k t)

theorem cdf_mono (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hpq : p ≤ q) (k t : ℕ) : cdf p k t ≤ cdf q k t := by
  induction t generalizing k with
  | zero => cases k <;> simp
  | succ t ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [cdf, cdf]
      have hdiff := atom_nonneg hq k t
      rw [← cdf_diff] at hdiff
      nlinarith [mul_le_mul_of_nonneg_left (ih k) hp.1,
                 mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hp.2),
                 mul_nonneg (sub_nonneg.mpr hpq) hdiff]

/-- At most k successes can arrive while there have been fewer than k. -/
theorem sum_miss (hp : p ∈ Set.Icc (0:ℝ) 1) (k L : ℕ) :
    (∑ i ∈ range L, p * (1 - cdf p k i)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq (i : ℕ) : p * (1 - cdf p (k+1) i) = p * (1 - cdf p k i) + hit p k i := by
      rw [hit, ← cdf_diff]
      ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_hit, Nat.cast_succ]
    exact add_le_add ih (cdf_mem hp _ _).2

theorem miss (hp : p ∈ Set.Icc (0:ℝ) 1) (k L : ℕ) :
    (L + 1 : ℝ) * (p * (1 - cdf p k L)) ≤ k := by
  have h : (∑ _i ∈ range (L+1), p * (1 - cdf p k L)) ≤ k := by
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_miss hp k (L+1))
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (cdf_time hp k (Nat.le_of_lt_succ (mem_range.mp hi))) _) hp.1
  simpa using h

end
end ExplicitCDS.Hit
