import Quantum.ScaleProfile

/-!
# Comparing cutoff integrals to a logarithm

The low and high tails cost at most one each. On the middle interval
the integrand is at most 1/u. For the lower bound we retain only an
interval on which both filtered factors are large.
-/
namespace QuantumCDS.Uniform.Profile
noncomputable section
open Real Set MeasureTheory Filter

variable {a b c d δ : ℝ} {f : ℝ → ℝ}

lemma pos_segment (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi (0 : ℝ) := by
  simp [uIcc, Icc_subset_Ioi_iff, ha, hb]

lemma integrable (ha : 0 < a) (hb : 0 < b) (hf : Good f) : IntervalIntegrable f volume a b :=
  (hf.mono (pos_segment ha hb)).intervalIntegrable

lemma one_div_good : Good (fun u : ℝ => 1/u) :=
  continuousOn_const.div continuousOn_id (fun _ hu => (show (0:ℝ) < _ from hu).ne')

lemma log_int (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, 1/u) = log (b/a) := by
  exact integral_one_div (fun h => lt_irrefl (0:ℝ) (pos_segment ha hb h))

lemma tail_int (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, a/u^2) ≤ 1 := by
  have hf : Good (fun u => a/u^2) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun _ hu => pow_ne_zero _
      (show (0:ℝ) < _ from hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(a/u)) _
    (integrable ha hb hf), div_self ha.ne']
  · linarith [div_pos ha hb]
  intro x hx
  have h : 0 < x := pos_segment ha hb hx
  have he := (hasDerivAt_const x a).div (hasDerivAt_id' x) h.ne'
  convert he.neg using 1
  simp [neg_div]

lemma avg_upper (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1) (hf : Good f)
    (h : ∀ u, 0 < u → f u ≤ 1/(δ*a) ∧ f u ≤ 1/u ∧ f u ≤ a/u^2) :
    ∀ᶠ T in atTop, avg f T ≤ 2 - log δ := by
  have hx := mul_pos hd ha
  have hy := mul_le_of_le_one_left ha.le hd'
  filter_upwards [eventually_ge_atTop (0:ℝ), cutoff_down.eventually (gt_mem_nhds hx),
    cutoff_up.eventually (eventually_ge_atTop a)] with T hT hlu hur
  change (T+1)⁻¹ < δ*a at hlu
  change a ≤ T+1 at hur
  have hl : 0 < (T+1)⁻¹ := by positivity
  have hr : 0 < T+1 := by positivity
  have h₁ : (∫ u in (T+1)⁻¹..(δ*a), f u) ≤ 1 := by
    refine (intervalIntegral.integral_mono_on hlu.le (integrable hl hx hf)
      (g := fun _ => 1/(δ*a)) intervalIntegrable_const
      (fun u hu => (h u (hl.trans_le hu.1)).1)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc, mul_one]
    exact (div_le_one hx).mpr (by linarith)
  have h₂ : (∫ u in (δ*a)..a, f u) ≤ -log δ := by
    refine (intervalIntegral.integral_mono_on hy (integrable hx ha hf)
      (integrable hx ha one_div_good) (fun u hu => (h u (hx.trans_le hu.1)).2.1)).trans_eq ?_
    rw [log_int hx ha, log_div ha.ne' hx.ne', log_mul hd.ne' ha.ne']
    ring
  have h₃ : (∫ u in a..(T+1), f u) ≤ 1 := by
    have hg : Good (fun u => a/u^2) :=
      continuousOn_const.div (continuousOn_id.pow _) (fun _ hu => pow_ne_zero _
        (show (0:ℝ) < _ from hu).ne')
    exact (intervalIntegral.integral_mono_on hur (integrable ha hr hf)
      (integrable ha hr hg) (fun u hu => (h u (ha.trans_le hu.1)).2.2)).trans (tail_int ha hr)
  rw [avg, ← intervalIntegral.integral_add_adjacent_intervals
    (integrable hl ha hf) (integrable ha hr hf),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable hl hx hf) (integrable hx ha hf)]
  linarith

lemma avg_lower (ha : 0 < a) (hab : a ≤ b) (c : ℝ) (hf : Good f)
    (hn : ∀ u, 0 < u → 0 ≤ f u) (h : ∀ u ∈ Icc a b, c ≤ f u * u) :
    ∀ᶠ T in atTop, c * log (b/a) ≤ avg f T := by
  have hb := ha.trans_le hab
  filter_upwards [eventually_ge_atTop (0:ℝ), cutoff_down.eventually (gt_mem_nhds ha),
    cutoff_up.eventually (eventually_ge_atTop b)] with T hT hlu hur
  change (T+1)⁻¹ < a at hlu
  change b ≤ T+1 at hur
  have hc : Good (fun u : ℝ => c*(1/u)) := continuousOn_const.mul one_div_good
  have he : (∫ u in a..b, c*(1/u)) ≤ ∫ u in a..b, f u := by
    apply intervalIntegral.integral_mono_on hab (integrable ha hb hc) (integrable ha hb hf)
    intro u hu
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (ha.trans_le hu.1)).mpr (h u hu)
  rw [intervalIntegral.integral_const_mul, log_int ha hb] at he
  refine he.trans (intervalIntegral.integral_mono_interval hlu.le hab hur ?_
    (cutoff_integrable hT hf))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hn u (lt_trans (by positivity) hu.1)

end
end QuantumCDS.Uniform.Profile
