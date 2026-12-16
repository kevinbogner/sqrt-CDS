import Quantum.EntropyRank
import Quantum.PureEntropy
import Quantum.EntropyConcave

/-!
# Comparing routing costs

Every pure decomposition has average marginal entropy at most either
entropy of the mixture. The formation cost takes the infimum over
these decompositions, and each marginal entropy is bounded above by
the logarithm of its own rank.
-/

namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

theorem left_mixture (w : Source L R) :
    (∑ i, w.p i • left (Source.pure (w.state i))) = left w := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, left, pure_density_entry]
  conv_rhs => unfold Source.density
  simp only [mul_sum, mul_assoc]
  rw [sum_comm]

theorem right_mixture (w : Source L R) :
    (∑ i, w.p i • right (Source.pure (w.state i))) = right w := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, right, pure_density_entry]
  conv_rhs => unfold Source.density
  simp only [mul_sum, mul_assoc]
  rw [sum_comm]

variable [DecidableEq L] [DecidableEq R]

omit [DecidableEq R] in
theorem formation_le_average (w : Source L R) :
    formation w ≤ ∑ i, w.p i * entropy (left (Source.pure (w.state i))) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    simp_rw [← left_pure]
    exact sum_nonneg fun i _ => mul_nonneg (v.nonneg i) (left_entropy_nonneg _)
  · exact ⟨w,rfl, by simp only [left_pure]⟩

theorem formation_le_shared (w : Source L R) : formation w ≤ shared w := by
  refine (formation_le_average w).trans (le_min ?_ ?_)
  · have h := entropy_concave w.p w.nonneg w.total
      (fun i => left (Source.pure (w.state i))) (fun _ => left_psd _)
    rw [left_mixture] at h
    exact h
  · have h := entropy_concave w.p w.nonneg w.total
      (fun i => right (Source.pure (w.state i))) (fun _ => right_psd _)
    rw [right_mixture] at h
    simp_rw [pure_entropy_eq]
    exact h

theorem resource_order (w : Source L R) : formation w ≤ shared w ∧
    shared w ≤ Real.logb 2 (min (left w).rank (right w).rank) := by
  refine ⟨formation_le_shared w, ?_⟩
  rcases min_choice ((left w).rank : ℝ) ((right w).rank : ℝ) with h|h
  · rw [h]
    exact (min_le_left _ _).trans (entropy_le_log_rank (left_psd w) (left_trace w))
  · rw [h]
    exact (min_le_right _ _).trans (entropy_le_log_rank (right_psd w) (right_trace w))

end
end QuantumCDS
