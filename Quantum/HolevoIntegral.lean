import Quantum.Layer
import Quantum.Pencil
import Quantum.Threshold
import Quantum.WeightedMass

/-!
# Binary Holevo information as an integral of testing probabilities

This is the symmetric binary case of the integral representation of quantum
relative entropy (Frenkel, arXiv:2208.12194). The argument by positive
shifts, inertia and interchange of integrals also appears in Yoeli and
Gour (arXiv:2612.06196). We prove the identity for arbitrary density
matrices, including those with a kernel.
-/

namespace QuantumCDS.Tests
noncomputable section
open MeasureTheory Set Filter Matrix
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℂ}

private lemma mass_nn (A B : Matrix K K ℂ) (t : ℝ) : 0 ≤ mass A B t := by
  unfold mass
  split
  · exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  · exact le_rfl

theorem payoff_abs (ha : density A) (hb : density B) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    |payoff A B t| ≤ 1 := by
  have hd : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]
  have hs : 0 ≤ score A B t := add_nonneg (mass_nn A B t) (mass_nn B A t)
  rw [payoff, abs_of_nonneg (div_nonneg hs hd.le), div_le_iff₀ hd, score]
  nlinarith [mass_le ha hb ht.1 ht.2, mass_le hb ha ht.1 ht.2, ht.1, ht.2]

theorem holevo_integral (ha : density A) (hb : density B) :
    IntegrableOn (payoff A B) (Ioo 0 1) ∧
    Real.log 2 * (entropy (mid A B) - (entropy A + entropy B) / 2) =
      ∫ t in Ioo (0:ℝ) 1, payoff A B t := by
  obtain ⟨hi,hl⟩ := layer_swap (layers A B) (logGap A B) (payoff A B)
    (fun u _ _ ht => layers_nn A B u ht)
    (fun u _ _ ht => layers_right A B u ht.1)
    (fun _ hu => layers_threshold (pencil_spectrum ha hb hu))
    (fun _ ht => layers_shift A B ht)
    (fun _ ht => (le_abs_self _).trans (payoff_abs ha hb ht))
  exact ⟨hi, tendsto_nhds_unique (gap_limit ha hb) hl⟩

end
end QuantumCDS.Tests
