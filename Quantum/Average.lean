import Quantum.Uniform

/-!
# Integrals over positive cutoffs

Only finite interval integrals are used. The two scalar limits evaluate
the entropy primitive and control the total error in trace moments.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Real

abbrev Good (f : ℝ → ℝ) := ContinuousOn f (Set.Ioi 0)

variable {T : ℝ} {f g : ℝ → ℝ}

theorem cutoff_order (hT : 0 ≤ T) : (T+1)⁻¹ ≤ T+1 := by
  have h : 1 ≤ T + 1 := by linarith
  exact (inv_le_one_of_one_le₀ h).trans h

theorem cutoff_positive (hT : 0 ≤ T) : Set.uIcc (T+1)⁻¹ (T+1) ⊆ Set.Ioi (0:ℝ) := by
  rw [Set.uIcc_of_le (cutoff_order hT)]
  exact fun _ h => lt_of_lt_of_le (by positivity) h.1

theorem cutoff_integrable (hT : 0 ≤ T) (hf : Good f) :
    IntervalIntegrable f volume (T+1)⁻¹ (T+1) :=
  (hf.mono (cutoff_positive hT)).intervalIntegrable

theorem avg_eq (hT : 0 ≤ T) (h : ∀ u, 0 < u → f u = g u) : avg f T = avg g T :=
  intervalIntegral.integral_congr (fun u hu => h u (cutoff_positive hT hu))

theorem avg_le (hT : 0 ≤ T) (hf : Good f) (hg : Good g)
    (h : ∀ u, 0 < u → f u ≤ g u) : avg f T ≤ avg g T :=
  intervalIntegral.integral_mono_on (cutoff_order hT) (cutoff_integrable hT hf)
    (cutoff_integrable hT hg) (fun u hu => h u (lt_of_lt_of_le (by positivity) hu.1))

theorem avg_add (hT : 0 ≤ T) (hf : Good f) (hg : Good g) :
    avg (fun u => f u + g u) T = avg f T + avg g T :=
  intervalIntegral.integral_add (cutoff_integrable hT hf) (cutoff_integrable hT hg)

theorem avg_sub (hT : 0 ≤ T) (hf : Good f) (hg : Good g) :
    avg (fun u => f u - g u) T = avg f T - avg g T :=
  intervalIntegral.integral_sub (cutoff_integrable hT hf) (cutoff_integrable hT hg)

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    avg (fun u => a * f u) T = a * avg f T := intervalIntegral.integral_const_mul _ _

omit [Fintype I] in
theorem avg_sum {f : I → ℝ → ℝ} (s : Finset I) (hT : 0 ≤ T) (hf : ∀ i, Good (f i)) :
    avg (fun u => ∑ i ∈ s, f i u) T = ∑ i ∈ s, avg (f i) T :=
  intervalIntegral.integral_finsetSum (fun i _ => cutoff_integrable hT (hf i))

theorem avg_bound (hT : 0 ≤ T) (hf : Good f) (hg : Good g)
    (h : ∀ u, 0 < u → |f u| ≤ g u) : |avg f T| ≤ avg g T := by
  have hn := avg_le (f := fun u => -1 * f u) hT (continuousOn_const.mul hf) hg
    (fun u hu => by simpa using (neg_le_abs _).trans (h u hu))
  rw [avg_mul, neg_one_mul] at hn
  exact abs_le.mpr ⟨neg_le.mp hn,avg_le hT hf hg (fun u hu => (le_abs_self _).trans (h u hu))⟩

theorem cutoff_up : Tendsto (fun T : ℝ => T+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

theorem cutoff_down : Tendsto (fun T : ℝ => (T+1)⁻¹) atTop (𝓝 0) := cutoff_up.inv_tendsto_atTop

variable {a : ℝ}

theorem shift_log_good (ha : 0 ≤ a) : Good (fun u => log (a + u)) :=
  (continuousOn_const.add continuousOn_id).log fun _ h => (add_pos_of_nonneg_of_pos ha h).ne'

private theorem log_correction (ha : 0 ≤ a) :
    Tendsto (fun u => (a + u) * log (a + u) - (a + u) * log u) atTop (𝓝 a) := by
  have ht : Tendsto (fun u : ℝ => a + a*(a/u)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := a)).div_atTop (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hh := log_le_sub_one_of_pos (show 0 < u / (a+u) by positivity)
    rw [log_div hu.ne' (by positivity)] at hh
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ a+u by positivity)
    rw [mul_sub (a+u) (u/(a+u)), mul_div_cancel₀ _ (by positivity : a+u ≠ 0)] at he
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hh := log_le_sub_one_of_pos (show 0 < (a+u)/u by positivity)
    rw [log_div (by positivity) hu.ne', add_div, div_self hu.ne', add_sub_cancel_right] at hh
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ a+u by positivity)
    rw [add_mul a u (a/u), mul_div_cancel₀ _ hu.ne'] at he
    linarith

theorem avg_log_limit (ha : 0 ≤ a) :
    Tendsto (fun T => avg (fun u => log (a+u)) T -
      ((T+1)*log (T+1) - (T+1)) - a * (1+log (T+1))) atTop (𝓝 (-(a*log a))) := by
  have h := (log_correction ha).comp cutoff_up
  have hd : Tendsto (fun T : ℝ => a+(T+1)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add cutoff_down
  have hh := (h.sub (continuous_mul_log.continuousAt.tendsto.comp hd)).sub
    ((tendsto_const_nhds (x := a)).sub cutoff_down)
  simp only [Function.comp_def, sub_zero, show a - a*log a - a = -(a * log a) by ring] at hh
  refine hh.congr' (Eventually.of_forall fun T => ?_)
  simp only [avg]
  rw [intervalIntegral.integral_comp_add_left, integral_log]
  ring

theorem mass_good (ha : 0 ≤ a) : Good (fun u => (a / (a + u)) ^ 2) :=
  (continuousOn_const.div (continuousOn_const.add continuousOn_id)
    (fun _ h => (add_pos_of_nonneg_of_pos ha h).ne')).pow _

theorem avg_mass_limit (ha : 0 ≤ a) :
    Tendsto (avg (fun u => (a / (a + u)) ^ 2)) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with rfl|ha
  · convert (show Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds) using 1
    funext T
    simp [avg]
  have hup : Tendsto (fun T : ℝ => a+(T+1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ cutoff_up
  have hdn : Tendsto (fun T : ℝ => a+(T+1)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add cutoff_down
  have h := ((tendsto_const_nhds (x := a^2)).div hdn ha.ne').sub
    ((tendsto_const_nhds (x := a^2)).div_atTop hup)
  rw [sub_zero, sq, mul_div_cancel_left₀ _ ha.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -(a^2 / (a+u))) _ (cutoff_integrable hT (mass_good ha.le))]
  · simp only [Pi.div_apply]; ring
  intro u hu
  have hu' : 0 < u := cutoff_positive hT hu
  have hd := (hasDerivAt_const u (a^2)).div ((hasDerivAt_id' u).const_add a) (by positivity)
  convert hd.neg using 1
  field_simp
  ring

end
end QuantumCDS.Uniform
