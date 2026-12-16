import Quantum.ScaleDefs
import Quantum.ChoiDirect
import Quantum.ProjectionNuclear

/-! # Integrating recovery scores without a measurable family of decoders

We integrate the optimal score together with all the eigenvalue budgets
of the decoder marginal. The allowable joint vectors form a convex cone.
Continuous functions with values there have integrals in its closure.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

lemma avg_in_cone {ι : Type} [Fintype ι] {C : Set (ι → ℝ)}
    (hc : Convex ℝ C) (hs : ∀ a : ℝ, 0 ≤ a → ∀ p ∈ C, a • p ∈ C)
    (f : ℝ → ι → ℝ) (hf : ∀ i, Good (fun u => f u i))
    (hm : ∀ u, 0 < u → f u ∈ C) {T : ℝ} (hT : 0 < T) :
    (fun i => avg (fun u => f u i) T) ∈ closure C := by
  let S := Set.Ioc (T+1)⁻¹ (T+1)
  have he : (T+1)⁻¹ < T+1 := lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith)) (by linarith)
  have hs₀ : volume S ≠ 0 := by
    rw [show S = Set.Ioc (T+1)⁻¹ (T+1) from rfl,Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr he)).ne'
  have hs₁ : volume S ≠ ⊤ := by unfold S; rw [Real.volume_Ioc]; finiteness
  have ha : ∀ᵐ u ∂volume.restrict S, f u ∈ C :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun u hu => hm u (lt_trans (by positivity) hu.1))
  have hi (i) : IntegrableOn (fun u => f u i) S volume :=
    (cutoff_integrable hT.le (hf i)).1
  have hI : IntegrableOn f S volume := integrable_pi_iff.mpr hi
  have h := hc.set_average_mem_closure hs₀ hs₁ ha hI
  rw [setAverage_eq] at h
  have hp : 0 < volume.real S := ENNReal.toReal_pos hs₀ hs₁
  have hm' : MapsTo (fun p => volume.real S • p) C C := fun _ h => hs _ hp.le _ h
  have h' := hm'.closure (by fun_prop) h
  dsimp only at h'
  rw [smul_inv_smul₀ hp.ne'] at h'
  convert h' using 1
  funext i
  rw [avg,intervalIntegral.integral_of_le he.le,eval_integral (μ := volume.restrict S)
    (f := f) hi]

variable {K : Type} [Fintype K] [DecidableEq K] {Z : Op K}

lemma opt_continuous : Continuous (opt (K := K)) := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let E (Y : Op K) := (Fintype.card (Q × K) : ℝ) * ∑ i, ∑ j, ‖(Y-X) i j‖ ^ 2
  have h : Continuous E := by unfold E; simp only [Matrix.sub_apply]; fun_prop
  have ht : E X < ε^2 := by simp [E,sq_pos_of_pos hε]
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds ht)] with Y hY
  rw [Real.dist_eq]
  have hle : nuclear (Y-X)^2 < ε^2 := (nuclear_sq_le (Y-X)).trans_lt hY
  exact (opt_lipschitz Y X).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hle)

theorem scaled_opt_good (hz : 0 ≤ Z) (q : Polynomial ℝ) (r : ℝ) :
    Good fun u => opt (scaled q r Z u) :=
  opt_continuous.comp_continuousOn (scaled_cont hz q r)

end
end QuantumCDS.Uniform
