import Quantum.Average

/-!
# Integrating a family of step functions

The layers are constant immediately to the right of each positive cutoff.
Sampling them on successively finer grids gives joint measurability.
Nonnegativity then lets us check integrability in the easier order.
-/

namespace QuantumCDS.Tests
open Filter Function MeasureTheory Set Topology

noncomputable section

/-- The first grid point strictly to the right of a positive cutoff. -/
private def nextGrid (n : ℕ) (u : ℝ) : ℝ :=
  (⌊u * (n + 1 : ℝ)⌋₊ + 1 : ℝ) / (n + 1 : ℝ)

private theorem nextGrid_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => nextGrid n u) atTop (𝓝[>] u) := by
  have hlo (n : ℕ) : u < nextGrid n u :=
    (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (Nat.lt_floor_add_one _)
  have hhi (n : ℕ) : nextGrid n u ≤ u + 1 / (n + 1 : ℝ) := by
    rw [nextGrid, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have ht : Tendsto (fun n : ℕ => u + 1 / (n + 1 : ℝ)) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (hlo n).le) hhi, Eventually.of_forall hlo⟩

private theorem measurable_layers (F : ℝ → ℝ → ℝ)
    (hR : ∀ u t, 0 < u → t ∈ Ioo (0 : ℝ) 1 → ∀ᶠ v in 𝓝[>] u, F v t = F u t)
    (hf : ∀ u, 0 < u → IntegrableOn (F u) (Ioo 0 1)) :
    AEStronglyMeasurable (uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n p => F (nextGrid n p.1) p.2) ?_ ?_
  · intro n
    have eval : Measurable (fun z : (ℕ → ℝ) × ℕ => z.1 z.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    have rows : AEMeasurable (fun t (k : ℕ) => F ((k + 1 : ℝ) / (n + 1 : ℝ)) t)
        (volume.restrict (Ioo 0 1)) :=
      AEMeasurable.of_eval fun k => (hf _ (by positivity)).integrable.aemeasurable
    have index : Measurable (fun p : ℝ × ℝ => ⌊p.1 * (n + 1 : ℝ)⌋₊) :=
      (measurable_fst.mul_const _).nat_floor
    exact (eval.comp_aemeasurable (rows.comp_snd.prodMk index.aemeasurable)).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact tendsto_const_nhds.congr' (((nextGrid_tendsto hp.1).eventually
      (hR _ _ hp.1 hp.2)).mono fun _ hn => hn.symm)

private theorem avg_limit {G : ℝ → ℝ} (hg : IntegrableOn G (Ioi 0)) :
    Tendsto (Uniform.avg G) atTop (𝓝 (∫ u in Ioi (0 : ℝ), G u)) := by
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
      (fun T : ℝ => Ioi (T + 1)⁻¹ ∩ Iic (T + 1)) :=
    (aecover_Ioi_of_Ioi Uniform.cutoff_down).inter (aecover_Iic Uniform.cutoff_up)
  refine (hc.integral_tendsto_of_countably_generated hg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hsub : Ioc (T + 1)⁻¹ (T + 1) ⊆ Ioi (0 : ℝ) :=
    fun _ hu => lt_trans (by positivity) hu.1
  rw [Uniform.avg, intervalIntegral.integral_of_le (Uniform.cutoff_order hT),
    Ioi_inter_Iic, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]

/-- Integrate first in the layer parameter or first in the cutoff.
The bound on the integral of each layer gives a finite integral over the product. -/
theorem layer_swap (F : ℝ → ℝ → ℝ) (G H : ℝ → ℝ)
    (h0 : ∀ u t, 0 < u → t ∈ Ioo (0 : ℝ) 1 → 0 ≤ F u t)
    (hR : ∀ u t, 0 < u → t ∈ Ioo (0 : ℝ) 1 → ∀ᶠ v in 𝓝[>] u, F v t = F u t)
    (hG : ∀ u, 0 < u → IntegrableOn (F u) (Ioo 0 1) ∧ (∫ t in Ioo (0 : ℝ) 1, F u t) = G u)
    (hH : ∀ t, t ∈ Ioo (0 : ℝ) 1 → IntegrableOn (fun u => F u t) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), F u t) = H t)
    (hbound : ∀ t, t ∈ Ioo (0 : ℝ) 1 → H t ≤ 1) :
    IntegrableOn H (Ioo 0 1) ∧ Tendsto (Uniform.avg G) atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, H t)) := by
  have hm := measurable_layers F hR (fun u hu => (hG u hu).1)
  have hi : Integrable (uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hH t ht).1
    · refine (integrable_const (1 : ℝ)).mono' hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      apply le_trans _ (hbound t ht)
      rw [← (hH t ht).2]
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.norm_of_nonneg (h0 u t hu ht)
  have hg : (fun u => ∫ t in Ioo (0 : ℝ) 1, F u t) =ᵐ[volume.restrict (Ioi 0)] G :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hG u hu).2
  have hh : (fun t => ∫ u in Ioi (0 : ℝ), F u t) =ᵐ[volume.restrict (Ioo 0 1)] H :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hH t ht).2
  refine ⟨hi.integral_prod_right.congr hh, ?_⟩
  rw [← integral_congr_ae hh, ← integral_integral_swap hi, integral_congr_ae hg]
  exact avg_limit (hi.integral_prod_left.congr hg)

end
end QuantumCDS.Tests
