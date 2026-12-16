import Quantum.Rigidity
import Quantum.Common
import Quantum.Message
import Quantum.Prior
import Quantum.Budget
import Quantum.Diamond
import Quantum.ChoiProof
import Quantum.ScaleProof
import Quantum.Moments
import Quantum.Helstrom
import Quantum.Weighted
import Quantum.LayerBias
import Quantum.HolevoIntegral
import Quantum.MixedDiamond
import Direct.Sampling
import Direct.HardSignal
import Direct.HardList
import Direct.Info
import Lower.Errors

/-!
# Proofs of Theorem 1 and Lemmas 2 and 3

The matrix Walsh estimate in Lemma 3 bounds the optimal probability of
recovering half of a Bell pair. We use that bound both for Theorem 1
and to prove the Holevo-information statement in Lemma 2.
-/

namespace QuantumCDS

theorem entropy_bound : EntropyBound := entropy_of_rigidity operator_rigidity

theorem representation : Representation :=
  Uniform.finish (Uniform.scale_approx Choi.polynomial_approximation Uniform.moments)

theorem decoder_approximation : DecoderApproximation :=
  decoder_of_representation representation

theorem recovery_bound : RecoveryBound :=
  recovery_of_entropy decoder_approximation entropy_bound

theorem dimension_bound : DimensionBound :=
  dimension_of_recovery recovery_bound prior_preparation message_preparation

theorem local_bound : LocalBound := local_of_dimension dimension_bound

theorem disclosure_bound : DisclosureBound := disclosure_of_local local_bound

theorem bit_bound : BitBound := bit_of_disclosure disclosure_bound

theorem qubit_bound : QubitBound := qubit_of_disclosure disclosure_bound

theorem routing_bound : RoutingBound := routing_of_local local_bound

theorem diamond_routing_bound : DiamondRoutingBound := diamond_of_routing routing_bound

end QuantumCDS

namespace ExplicitCDS
open Direct

/-- Encode a sampled difference of transcript laws in a diagonal state. -/
theorem signal_lower : HardSignal :=
  signal_bound sampling (hard_list QuantumCDS.recovery_bound)

theorem information : InformationBound := information_of_signal signal_lower

end ExplicitCDS

namespace SqrtCDS

/-- Classical CDS. The two bounds hold for the same protocol with private coins. -/
theorem classicalCDS : ExplicitCDS.ClassicalLowerBound :=
  ExplicitCDS.imperfect_of_information ExplicitCDS.information

open QuantumCDS

/-- On ones the decoder forces trace distance at least 4/5. On zeros
the common simulator bounds the distance by 1/5. -/
theorem quantumBit : BitLowerBound := by
  obtain ⟨c, hc, m, H⟩ := bit_bound (4/5 - 1/5) (by norm_num)
  refine ⟨c, hc, max 1 m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn₁, hnm⟩ := max_le_iff.mp hn
  apply H n hnm L R X Y U V w e
  refine sub_le_sub (classMean_lower hn₁ ?_) (classMean_upper hn₁ ?_)
  · intro x y hxy
    obtain ⟨d, hd⟩ := h.1 x y hxy
    have hh := recover_le_optimal (Selector.source w) (Selector.enc e) x y d
    rw [Selector.recover_enc, bitGuess, Fin.sum_univ_two] at hh
    rw [Selector.distance_eq]
    linarith [hd 0, hd 1]
  · intro x y hxy
    obtain ⟨σ, _, _, hs⟩ := h.2 x y hxy
    rw [bitDistance_eq]
    have ht := Estimate.nuclear_sub_le (bitMessage w e x y 0 - σ) (bitMessage w e x y 1 - σ)
    rw [sub_sub_sub_cancel_right] at ht
    linarith [hs 0, hs 1]

/-- The trace-norm tests include arbitrary mixed reference inputs. -/
theorem quantumQubit : QubitLowerBound := by
  obtain ⟨c, hc, m, H⟩ := qubit_bound (1/10) (1/10) (by norm_num)
  refine ⟨c, hc, m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w p h
  exact H n hn L R X Y U V w p
    (((diamond_equivalence n L R X Y U V w p).2 _ _).mp h)

/-- The diamond error may vary over the input pairs. Only its mean is bounded. -/
theorem routing : RoutingLowerBound := by
  obtain ⟨c, hc, m, H⟩ := diamond_routing_bound (1/10) (by norm_num)
  refine ⟨c, hc, m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w p d err h hmean
  exact H n hn L R X Y U V w p d err
    (fun x y => (routing_iff w p x y d _).mp (h x y)) hmean

theorem theorem1 : Theorem1 :=
  ⟨classicalCDS, quantumBit, quantumQubit, routing⟩

/-- Lemma 2. Integrate the two biased binary tests, then choose a threshold
whose Walsh coefficient stays large. All message and prior dimensions remain
free in the choice of threshold bound. -/
theorem holevo : HolevoBound := by
  intro g hg
  obtain ⟨ε, hε, pick⟩ := Tests.extract g hg
  obtain ⟨c, hc, n₀, lower⟩ := Tests.weighted_bound local_bound ε hε
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e h
  let A (x y : Word n) := bitMessage w e x y 0
  let B (x y : Word n) := bitMessage w e x y 1
  let I (x y : Word n) := QuantumCDS.holevo (A x y) (B x y)
  let f (x y : Word n) := Tests.payoff (A x y) (B x y)
  have ha (x y) : density (A x y) := Helstrom.message_density w e x y 0
  have hb (x y) : density (B x y) := Helstrom.message_density w e x y 1
  have hi (x y) := Tests.holevo_integral (ha x y) (hb x y)
  have hI : g ≤ |bias I| := by
    simpa only [bias, walsh, ite_mul, neg_one_mul, one_mul, A, B, I] using h
  obtain ⟨t, ht, ht', htest⟩ := pick n I f (fun x y => (hi x y).1)
    (fun x y _ hs => Tests.payoff_abs (ha x y) (hb x y) hs) (fun x y => (hi x y).2) hI
  apply lower n hn L R X Y U V w e t ht ht'
  have hd : 0 < 1 - t^2 := by nlinarith
  simpa only [f, A, B, Tests.payoff, div_mul_cancel₀ _ hd.ne'] using htest

/-- Lemma 3. Once c √n ≥ 2, the extra bit in log₂(1+r) costs at most
half the lower bound. -/
theorem matrixWalsh : MatrixWalshBound := by
  obtain ⟨c, δ, hc, hδ, H⟩ := mean_operator_rigidity
  obtain ⟨k, hk⟩ := exists_nat_ge ((2 / c) ^ 2)
  refine ⟨c / 2, δ, by positivity, hδ, k, ?_⟩
  intro n hn r A B _ _ _ _ _ _ M hr hm
  have h := H n r A B M hr hm
  have hs : 2 / c ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (hk.trans (Nat.cast_le.mpr hn))
  have htwo : 2 ≤ Real.sqrt n * c := (div_le_iff₀ hc).mp hs
  have hr' : 1 ≤ (r : ℝ) := by
    cases r with
    | zero => norm_num at h; linarith
    | succ r => exact_mod_cast Nat.succ_pos r
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < 1 + (r : ℝ)) (by linarith : 1 + (r : ℝ) ≤ 2 * r)
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at hu
  linarith

end SqrtCDS
