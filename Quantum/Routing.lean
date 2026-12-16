import Quantum.Ensemble
import Quantum.Reduction
import Quantum.Spectrum

/-!
# From a correlation lower bound to entanglement of formation

To take the infimum, fix *any* decomposition of the shared state and
use the same decoders on each component. A linear minorant of the
component entropy as a function of its success makes the averaging
step work even for decompositions with zero-probability components.
-/

namespace QuantumCDS
open Finset
noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] {n : ℕ}

omit [DecidableEq R] in
private theorem mean_minorant (v : Source L R) (e : Encoders n L R X Y U V)
    (d : Decoders n X Y U V) (b t : ℝ)
    (h : ∀ u : Pure L R, b * (mean (win u e d) - t) ≤ entropy (left (Source.pure u))) :
    b * (success v e d - t) ≤ ∑ i, v.p i * entropy (left (Source.pure (v.state i))) := by
  calc
    _ = ∑ i, v.p i * (b * (mean (win (v.state i) e d) - t)) := by
      unfold success
      conv_lhs => rhs; rhs; rw [← one_mul t, ← v.total, sum_mul]
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (v.nonneg _)

/-- The price of a successful protocol on an arbitrary mixed resource.
The conclusion allows unlimited message size and private workspace. -/
theorem routing_of_local (main : LocalBound) : RoutingBound := by
  intro a ha
  let γ := 1/4 - a
  have hγ : 0 < γ := sub_pos.mpr ha
  obtain ⟨c, hc, m, H⟩ := main (γ/4) (by positivity)
  obtain ⟨k, hk⟩ := side_threshold (ε := γ/4) (by positivity)
  refine ⟨c*(γ/2), by positivity, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e d hsuccess
  have hs := (hk n (le_of_max_le_left hn)).2
  let t := 3/4 + γ/2
  let b := c * Real.sqrt n
  have hb : 0 ≤ b := by unfold b; positivity
  have hcost (u : Pure L R) :
      b * (mean (win u e d) - t) ≤ entropy (left (Source.pure u)) := by
    by_cases h : t ≤ mean (win u e d)
    · have hcor : γ / 4 ≤ |bias (optimal (Source.pure u) e)| := by
        apply le_trans _ (neg_le_abs _)
        unfold t at h
        linarith [pure_designated u e d]
      have hcharge := (H n (le_of_max_le_right hn) L R X Y U V (Source.pure u) e hcor).1
      have ht : 0 ≤ t := by unfold t; positivity
      have hsmall : mean (win u e d) - t ≤ 1 := by linarith [pure_success_le u e d]
      exact (mul_le_of_le_one_right hb hsmall).trans (hcharge.trans (min_le_left _ _))
    · exact (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (le_of_not_ge h))).trans
        (left_entropy_nonneg _)
  apply le_csInf
  · exact ⟨_, w, rfl, rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  simp_rw [← left_pure]
  apply le_trans _ (mean_minorant v e d b t hcost)
  rw [success_eq e d hv]
  calc
    _ = b * (γ/2) := by unfold b; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold t γ; linarith) hb

end
end QuantumCDS
