import Lower.Clipping

/-! Relative entropy bounds the loss of mass at large likelihood ratios.
We use an elementary finite variational inequality, including zero atoms. -/
namespace ExplicitCDS.Law
open Finset Real
open scoped Classical
noncomputable section

variable {Z : Type} [Fintype Z] (u v : Law Z)

def kl := u.avg fun z => logb 2 (u.mass z / v.mass z)

def ac : Prop := ∀ z, 0 < u.mass z → 0 < v.mass z

theorem log_price {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h)
    (hab : 0 < a → 0 < b) :
    log 2 * (a * logb 2 h - a * logb 2 (a/b)) ≤ b*h - a := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa using mul_nonneg hb hh.le
  have hb' := hab ha
  have ht := log_le_sub_one_of_pos (show 0 < b*h/a by positivity)
  rw [log_div (by positivity) ha.ne', log_mul hb'.ne' hh.ne'] at ht
  have hc := mul_le_mul_of_nonneg_right ht ha.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hc
  rw [logb_div ha.ne' hb'.ne']
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine le_trans (le_of_eq ?_) hc
  unfold logb
  field_simp
  ring

theorem price (hac : u.ac v) {h : Z → ℝ} (hh : ∀ z, 0 < h z) :
    log 2 * (u.avg (fun z => logb 2 (h z)) - u.kl v) ≤ v.avg h - 1 := by
  have hl := sum_le_sum (s:=univ) fun z _ =>
    log_price (u.nonneg z) (v.nonneg z) (hh z) (hac z)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, u.total] at hl
  exact hl

theorem kl_nonneg (hac : u.ac v) : 0 ≤ u.kl v := by
  have h := u.price v hac (h:=fun _ => 1) (fun _ => zero_lt_one)
  simp only [avg_const, logb_one, zero_sub, sub_self] at h
  nlinarith [log_two_gt_d9]

/-- An event rare under v cannot carry much mass under u with low
relative entropy. The constant 4 is for binary logarithms. -/
theorem rare (hac : u.ac v) (E : Z → Prop) {K : ℕ} (hK : 0 < K)
    (hE : (K:ℝ) * v.avg (fun z => flag (E z)) ≤ 2) :
    logb 2 K * u.avg (fun z => flag (E z)) ≤ u.kl v + 4 := by
  let h := fun z => if E z then (K:ℝ) else 1
  have hl : ∀ z, 0 < h z := by intro z; unfold h; split <;> positivity
  have he : u.avg (fun z => logb 2 (h z)) =
      logb 2 K * u.avg (fun z => flag (E z)) := by
    rw [← mul_avg]
    refine u.avg_congr fun z => ?_
    by_cases hz : E z <;> simp [h, flag, hz]
  have hv : v.avg h ≤ 1 + (K:ℝ) * v.avg (fun z => flag (E z)) := by
    rw [← mul_avg, ← v.avg_const 1, ← avg_add]
    refine v.avg_mono fun z => ?_
    by_cases hz : E z <;> simp [h, flag, hz]
  have ht := u.price v hac hl
  rw [he] at ht
  apply le_of_mul_le_mul_left _ (show 0 < log 2 from log_pos (by norm_num))
  linarith [log_two_gt_d9]

theorem entropy_bound :
    u.avg (fun z => logb 2 (1/u.mass z)) ≤ logb 2 (Fintype.card Z) := by
  have := u.nonempty
  have hZ : (0:ℝ) < Fintype.card Z := by positivity
  let ν : Law Z := ⟨fun _ => 1 / Fintype.card Z, fun _ => by positivity,
    by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hZ.ne']⟩
  have h : u.ac ν := fun _ _ => one_div_pos.mpr hZ
  have he : u.kl ν = logb 2 (Fintype.card Z) - u.avg (fun z => logb 2 (1/u.mass z)) := by
    conv_rhs => lhs; rw [← u.avg_const (logb 2 (Fintype.card Z))]
    rw [← avg_sub]
    refine sum_congr rfl fun z _ => ?_
    rcases (u.nonneg z).eq_or_lt with h0|h0
    · simp [← h0]
    change u.mass z * logb 2 (u.mass z / (1 / (Fintype.card Z : ℝ))) = _
    dsimp only
    rw [one_div, div_inv_eq_mul, logb_mul h0.ne' hZ.ne', one_div, logb_inv]
    ring
  linarith [kl_nonneg u ν h]

end
end ExplicitCDS.Law
