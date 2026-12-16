import Quantum.Tests
import Quantum.LogDet

/-!
# Integrating the two spectral counts

At a fixed shift u the thresholds run up to an absolute eigenvalue.
At a fixed threshold t the shifts run up to a positive eigenvalue divided by t.
These two interval lengths give the entropy difference and the testing formula.
-/

namespace QuantumCDS.Tests
noncomputable section
open MeasureTheory Set Filter Topology Matrix QuantumCDS.Uniform
open scoped MatrixOrder ComplexOrder

private def weight (t : ℝ) : ℝ := t / (1 - t^2)

private lemma threshold_integral {z : ℝ} (hz : |z| < 1) :
    IntegrableOn (fun t => weight t * (if t < |z| then 1 else 0)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, weight t * (if t < |z| then 1 else 0)) =
      -Real.log (1 - z^2) / 2 := by
  have he : EqOn (fun t => weight t * (if t < |z| then 1 else 0))
      ((Ioo 0 |z|).indicator weight) (Ioo 0 1) := by
    intro t ht
    simp [Set.indicator, ht.1]
  have hi (x : ℝ) (hx : x ∈ uIcc 0 |z|) : 0 < 1 - x^2 := by
    rw [uIcc_of_le (abs_nonneg z)] at hx
    nlinarith [hx.1, hx.2.trans_lt hz]
  have hc : ContinuousOn weight (uIcc 0 |z|) :=
    continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun x hx => (hi x hx).ne'
  have hg := hc.intervalIntegrable (μ := volume)
  have ho : IntegrableOn weight (Ioo 0 |z|) :=
    (hg.1).mono_set Ioo_subset_Ioc_self
  rw [integrableOn_congr_fun he measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo he]
  refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr ho).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
    (Ioo_subset_Ioo_right hz.le), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (abs_nonneg z)]
  have hd (x : ℝ) (hx : x ∈ uIcc 0 |z|) :
      HasDerivAt (fun y => -Real.log (1 - y^2) / 2) (weight x) x := by
    have d := ((((hasDerivAt_id' x).pow 2).const_sub 1).log (hi x hx).ne').neg.div_const 2
    convert d using 1
    simp only [weight, Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg, sq_abs]
  simp

private lemma shift_integral (z : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => if t * u < z then (1:ℝ) else 0) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), if t * u < z then (1:ℝ) else 0) = max z 0 / t := by
  have he : EqOn (fun u => if t * u < z then (1:ℝ) else 0)
      ((Ioo 0 (z/t)).indicator (fun _ => (1:ℝ))) (Ioi 0) := by
    intro u hu
    simp [Set.indicator, mem_Ioi.mp hu, lt_div_iff₀ ht, mul_comm t u]
  rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he]
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 (z/t)) :=
    (continuousOn_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr hi).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, mul_one, sub_zero]
  rcases le_total z 0 with h|h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h ht.le),zero_div]
  · rw [max_eq_left h,max_eq_left (div_nonneg h ht.le)]

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℂ}

private lemma integrate_count (A B : Matrix K K ℂ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => count A B u t) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), count A B u t) = mass A B t / t := by
  by_cases h : (pencil A B t).IsHermitian
  · simp only [count, mass, dite_eq_left h]
    refine ⟨integrable_finsetSum _ (fun i _ => (shift_integral _ ht).1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (shift_integral _ ht).1), Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => (shift_integral _ ht).2
  · simp [count, mass, h]

private lemma count_right (A B : Matrix K K ℂ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in 𝓝[>] u, count A B v t = count A B u t := by
  by_cases h : (pencil A B t).IsHermitian
  · simp only [count, dite_eq_left h]
    have aux (z : ℝ) : ∀ᶠ v in 𝓝[>] u, (if t*v < z then (1:ℝ) else 0) =
        (if t*u < z then (1:ℝ) else 0) := by
      by_cases hz : t*u < z
      · have hu : u < z/t := (lt_div_iff₀ ht).mpr (by rwa [mul_comm])
        filter_upwards [nhdsGT_basis u |>.mem_of_mem hu] with v hv
        rw [ite_eq_left hz, ite_eq_left (show t*v < z by rw [mul_comm]; exact (lt_div_iff₀ ht).mp hv.2)]
      · filter_upwards [self_mem_nhdsWithin] with v hv
        have hv' : u < v := hv
        rw [ite_eq_right hz, ite_eq_right (not_lt.mpr ((le_of_not_gt hz).trans (mul_le_mul_of_nonneg_left hv'.le ht.le)))]
    filter_upwards [Filter.eventually_all.mpr (fun i => aux (h.eigenvalues i))] with v hv
    exact Finset.sum_congr rfl fun i _ => hv i
  · simp [count, h]

def layers (A B : Matrix K K ℂ) (u t : ℝ) :=
  weight t * (count A B u t + count B A u t)

def logGap (A B : Matrix K K ℂ) (u : ℝ) :=
  shifted (mid A B) u - (shifted A u + shifted B u) / 2

def payoff (A B : Matrix K K ℂ) (t : ℝ) := score A B t / (1 - t^2)

theorem layers_right (A B : Matrix K K ℂ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in 𝓝[>] u, layers A B v t = layers A B u t := by
  filter_upwards [count_right A B u ht, count_right B A u ht] with v hv hv'
  rw [layers, layers, hv, hv']

theorem layers_nn (A B : Matrix K K ℂ) (u : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ layers A B u t := by
  have hn (C D : Matrix K K ℂ) : 0 ≤ count C D u t := by
    unfold count
    split
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  have hd : 0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
  exact mul_nonneg (div_nonneg ht.1.le hd.le) (add_nonneg (hn A B) (hn B A))

theorem layers_shift (A B : Matrix K K ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun u => layers A B u t) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), layers A B u t) = payoff A B t := by
  obtain ⟨i₁,h₁⟩ := integrate_count A B ht.1
  obtain ⟨i₂,h₂⟩ := integrate_count B A ht.1
  refine ⟨(Integrable.add i₁ i₂).const_mul _, ?_⟩
  simp only [layers, integral_const_mul, integral_add i₁ i₂, h₁, h₂, weight, payoff, score]
  have h := ht.1
  have hd : 0 < 1 - t^2 := by nlinarith [ht.2]
  field_simp

theorem layers_threshold {u : ℝ}
    (hs : ∃ f : K → ℝ, (∀ i, |f i| < 1) ∧
      logGap A B u = (∑ i, -Real.log (1 - (f i)^2)/2) ∧
      ∀ t : ℝ, 0 < t → t < 1 → count A B u t + count B A u t =
        ∑ i, if t < |f i| then (1:ℝ) else 0) :
    IntegrableOn (layers A B u) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, layers A B u t) = logGap A B u := by
  obtain ⟨f, hf, he, hc⟩ := hs
  have heq : EqOn (layers A B u)
      (fun t => ∑ i, weight t * (if t < |f i| then (1:ℝ) else 0)) (Ioo 0 1) := by
    intro t ht
    rw [layers, hc t ht.1 ht.2, Finset.mul_sum]
  rw [integrableOn_congr_fun heq measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo heq, he]
  exact ⟨integrable_finsetSum _ (fun i _ => (threshold_integral (hf i)).1),
    (integral_finsetSum _ (fun i _ => (threshold_integral (hf i)).1)).trans
      (Finset.sum_congr rfl fun i _ => (threshold_integral (hf i)).2)⟩

theorem gap_limit (ha : density A) (hb : density B) :
    Tendsto (avg (logGap A B)) atTop
      (𝓝 (Real.log 2 * (entropy (mid A B) - (entropy A + entropy B) / 2))) := by
  have hm : density (mid A B) := by
    refine ⟨(ha.1.add hb.1).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
    rw [mid, trace_smul, trace_add, ha.2, hb.2, Complex.real_smul]
    norm_num
  have hl := entropy_limit hm.1.nonneg ha.1.nonneg (hm.2.trans ha.2.symm)
  have hr := entropy_limit hm.1.nonneg hb.1.nonneg (hm.2.trans hb.2.symm)
  have hh := (hl.add hr).const_mul (1/2 : ℝ)
  simp only [deficit] at hh
  convert hh.congr' _ using 2
  · ring
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [← avg_add (f := fun u => shifted (mid A B) u - shifted A u)
    (g := fun u => shifted (mid A B) u - shifted B u) hT
    ((shifted_good hm.1.nonneg).sub (shifted_good ha.1.nonneg))
    ((shifted_good hm.1.nonneg).sub (shifted_good hb.1.nonneg)), ← avg_mul]
  apply avg_eq hT
  intros
  unfold logGap
  ring

end
end QuantumCDS.Tests
