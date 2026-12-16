import Lower.Moments

/-! A common random threshold turns the two frequency estimates into
a test of the smaller probability. Working with CDFs keeps the threshold
distribution finite. -/
namespace ExplicitCDS.Hit
open Finset
noncomputable section

/-- Average f at the deadlines induced by a decreasing sequence of
thresholds a, with every deadline capped at T. -/
def layers (a : ℕ → ℝ) (T : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range T, (a i - a (i+1)) * f (i+1)) + a T * f T

theorem layers_const (a : ℕ → ℝ) (T : ℕ) (c : ℝ) :
    layers a T (fun _ => c) = a 0 * c := by
  unfold layers
  rw [← sum_mul, sum_range_sub', sub_mul, sub_add_cancel]

theorem layers_mono {a : ℕ → ℝ} (ha : Antitone a) (hn : ∀ i, 0 ≤ a i)
    {T : ℕ} {f g : ℕ → ℝ} (h : ∀ i, i ≤ T → f i ≤ g i) :
    layers a T f ≤ layers a T g := by
  unfold layers
  refine add_le_add (sum_le_sum fun i hi => ?_) (mul_le_mul_of_nonneg_left (h T le_rfl) (hn T))
  exact mul_le_mul_of_nonneg_left (h (i+1) (mem_range.mp hi))
    (sub_nonneg.mpr (ha (Nat.le_succ i)))

theorem layers_cdf (a : ℕ → ℝ) (p : ℝ) (k T : ℕ) :
    layers a T (cdf p (k+1)) = ∑ i ∈ range T, hit p k i * a i := by
  induction T with
  | zero => simp [layers]
  | succ T ih =>
    unfold layers at *
    rw [sum_range_succ, sum_range_succ, ← ih, cdf_step]
    ring

private theorem tangent (a p δ : ℝ) :
    (2*δ*p+2*p)*a - a^2 - (1+δ^2)*p^2 ≤ 2*δ*p * min p a := by
  rcases le_total p a with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (a - p - δ*p)]
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (a - p), sq_nonneg (δ*p)]

variable {p q δ e : ℝ} {k L : ℕ}

/-- The expected estimate clipped at its true mean is close to that mean. -/
theorem clipped (hp : p ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (he : 0 ≤ e)
    (hk : 1/((k:ℝ)+1) ≤ δ^2)
    (hL : (1+δ)*((k:ℝ)+2) ≤ δ*e*((L:ℝ)+1)) :
    (1-δ)*p-e ≤ layers (fun i => min p (estimate (k+2) i)) (L+1) (cdf p (k+3)) := by
  rw [layers_cdf]
  rcases hp.1.eq_or_lt with h|h
  · subst p
    have hz (i : ℕ) : min 0 (estimate (k+2) i) = 0 := min_eq_left (estimate_nonneg _ _)
    simp [hz, he]
  have h1 := miss hp (k+2) L
  push_cast at h1
  have hm : (1+δ) * (p - p * cdf p (k+2) L) ≤ δ*e := by
    apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)+1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+δ by positivity)]
  have hs : (∑ i ∈ range (L+1), hit p (k+2) i * estimate (k+2) i ^ 2) ≤
      (1+δ^2)*p^2 :=
    (second hp k L).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hl := sum_le_sum (s:=range (L+1)) fun i _ =>
    mul_le_mul_of_nonneg_left (tangent (estimate (k+2) i) p δ)
      (hit_nonneg hp (k+2) i)
  simp_rw [mul_sub, mul_left_comm (hit p (k+2) _) (2*δ*p+2*p),
           mul_left_comm (hit p (k+2) _) (2*δ*p),
           mul_comm (hit p (k+2) _) ((1+δ^2)*p^2), sum_sub_distrib] at hl
  rw [← mul_sum, ← mul_sum, ← mul_sum, first, sum_hit] at hl
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ*p by positivity)
  have hc := mul_le_mul_of_nonneg_left (cdf_mem hp (k+3) (L+1)).2
    (show 0 ≤ (1+δ^2)*p^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hm hp.1]

/-- Probability of the simultaneous test. -/
def overlap (k L : ℕ) (p q : ℝ) : ℝ :=
  layers (estimate (k+2)) (L+1) fun t => cdf p (k+3) t * cdf q (k+3) t

theorem overlap_symm (k L : ℕ) (p q : ℝ) : overlap k L p q = overlap k L q p := by
  unfold overlap
  simp_rw [mul_comm (cdf p _ _) (cdf q _ _)]

theorem overlap_left (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (k L : ℕ) : overlap k L p q ≤ p := by
  have h := layers_mono (estimate_anti (k+2)) (estimate_nonneg (k+2))
    (T:=L+1) (g:=cdf p (k+3)) (f:=fun t => cdf p (k+3) t * cdf q (k+3) t)
    (fun t _ => mul_le_of_le_one_right (cdf_mem hp _ t).1 (cdf_mem hq _ t).2)
  rw [layers_cdf, first] at h
  exact h.trans (mul_le_of_le_one_right hp.1 (cdf_mem hp _ _).2)


private theorem tangent_weight {a b u v : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (huv : u ≤ v) (hu : 0 ≤ u) : 2 * b * u - b * 1 ≤ a * (u * v) := by
  nlinarith [mul_nonneg hb (sq_nonneg (u-1)),
    mul_nonneg (sub_nonneg.mpr ha) (mul_self_nonneg u),
    mul_nonneg (mul_nonneg (hb.trans ha) hu) (sub_nonneg.mpr huv)]

theorem square_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hpq : p ≤ q) (k L : ℕ) :
    2 * layers (fun i => min p (estimate (k+2) i)) (L+1) (cdf p (k+3)) - p ≤
      overlap k L p q := by
  let a := estimate (k+2)
  let b := fun i => min p (a i)
  have he : layers b (L+1) (fun _ => 1) = p := by
    rw [layers_const]
    simp [b, a, min_eq_left hp.2]
  change 2 * layers b (L+1) (cdf p (k+3)) - p ≤ _
  conv_lhs => rhs; rw [← he]
  unfold overlap layers
  rw [mul_add, add_sub_add_comm, mul_sum, ← sum_sub_distrib]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · rw [← mul_assoc]
    have hi : a (i+1) ≤ a i := estimate_anti _ (Nat.le_succ i)
    refine tangent_weight ?_ ?_ (cdf_mono hp hq hpq _ _) (cdf_mem hp _ _).1
    · exact sub_nonneg.mpr (min_le_min_left _ hi)
    · unfold b
      change min p (a i) - min p (a (i+1)) ≤ a i - a (i+1)
      rcases le_total p (a (i+1)) with h|h
      · rw [min_eq_left h, min_eq_left (h.trans hi)]
        linarith
      · rw [min_eq_right h]
        exact sub_le_sub (min_le_right _ _) le_rfl
  · rw [← mul_assoc]
    exact tangent_weight (le_min hp.1 (estimate_nonneg _ _)) (min_le_right _ _)
      (cdf_mono hp hq hpq _ _) (cdf_mem hp _ _).1

theorem overlap_bounds (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (he : 0 ≤ e)
    (hk : 1/((k:ℝ)+1) ≤ δ^2)
    (hL : (1+δ)*((k:ℝ)+2) ≤ δ*e*((L:ℝ)+1)) :
    (1-2*δ)*min p q-2*e ≤ overlap k L p q ∧ overlap k L p q ≤ min p q := by
  constructor
  · rcases le_total p q with h|h
    · rw [min_eq_left h]
      linarith [square_lower hp hq h k L, clipped hp hδ he hk hL]
    · rw [min_eq_right h, overlap_symm]
      linarith [square_lower hq hp h k L, clipped hq hδ he hk hL]
  · exact le_min (overlap_left hp hq k L) (by rw [overlap_symm]; exact overlap_left hq hp k L)

end
end ExplicitCDS.Hit
