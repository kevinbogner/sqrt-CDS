import Quantum.Bell
import Quantum.ClassMean
import Quantum.Routing

/-! # The unhalved diamond error and recovery advantage -/
namespace QuantumCDS
noncomputable section
open Finset
variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem delivered_bell (w : Source L R) (p : Operations n L R X Y U V)
    (d : Decoders n X Y U V) (x y : Word n) :
    delivered w p d x y bell bellTest = ∑ i, w.p i * win (w.state i) p.bellEnc d x y := by
  refine sum_congr rfl fun i _ => congrArg (w.p i * ·) ?_
  unfold win
  rw [Operations.out_bell]
  split
  · exact decoded_bell _ _
  · exact decoded_bell (swap _) _

theorem mean_delivered (w : Source L R) (p : Operations n L R X Y U V)
    (d : Decoders n X Y U V) :
    mean (fun x y => delivered w p d x y bell bellTest) = success w p.bellEnc d := by
  simp only [mean, delivered_bell, success, ← mul_div_assoc, mul_sum, ← sum_div]
  congr 1
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- Only the maximally entangled test input and the Bell projection
are needed from the full operational condition. -/
theorem raw_to_infidelity (w : Source L R) (p : Operations n L R X Y U V)
    (d : Decoders n X Y U V) (err : Word n → Word n → ℝ)
    (h : ∀ x y, rawErrorAtMost w p d x y (err x y)) :
    1 - success w p.bellEnc d ≤ mean err / 2 := by
  have H (x y : Word n) : 1 - delivered w p d x y bell bellTest ≤ err x y / 2 := by
    have hu := h x y Q bell bell_norm bellTest
    rw [bell_success] at hu
    linarith [neg_le_abs (delivered w p d x y bell bellTest - 1)]
  have hs := mean_mono H
  have he (f : Word n → Word n → ℝ) :
      mean (fun x y => 1 - f x y) = 1 - mean f := by
    conv_rhs => lhs; rw [← mean_const n 1]
    simp only [mean, sum_sub_distrib, sub_div]
  rw [he, mean_delivered] at hs
  simpa only [mean, ← sum_div, div_right_comm _ 2 ((4:ℝ)^n)] using hs

theorem diamond_of_routing (hr : RoutingBound) : DiamondRoutingBound := by
  intro ε hε
  obtain ⟨c,hc,m,H⟩ := hr (ε/2) (by linarith)
  refine ⟨c,hc,m,?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w p d err h ha
  exact H n hn L R X Y U V w p.bellEnc d
    ((raw_to_infidelity w p d err h).trans (by linarith))

theorem qubit_gap {u v : ℝ} (hn : 1 ≤ n) (w : Source L R)
    (p : Operations n L R X Y U V) (h : QubitErrors w p u v) :
    3/4 - (u+v)/2 ≤ classMean true (optimal w p.bellEnc) -
      classMean false (optimal w p.bellEnc) := by
  have h₁ : 1-u/2 ≤ classMean true (optimal w p.bellEnc) := by
    apply classMean_lower hn
    intro x y he
    obtain ⟨d,hd⟩ := h.1 x y he
    have ht := hd Q bell bell_norm bellTest
    simp only [Operations.out_bell, decoded_bell, bell_success] at ht
    apply le_trans _ (recover_le_optimal w p.bellEnc x y d)
    change 2 * |recover w p.bellEnc x y d - 1| ≤ u at ht
    linarith [neg_le_abs (recover w p.bellEnc x y d - 1)]
  have h₀ : classMean false (optimal w p.bellEnc) ≤ 1/4 + v/2 := by
    apply classMean_upper hn
    intro x y he
    obtain ⟨K, inst, m, hm, hs⟩ := h.2 x y he
    refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
    rintro _ ⟨d,rfl⟩
    have ht := hs Q bell bell_norm (decoderTest d)
    rw [simulator_quarter m hm d] at ht
    simp only [Operations.out_bell, decoderTest_score] at ht
    change 2 * |recover w p.bellEnc x y d - 1/4| ≤ v at ht
    linarith [le_abs_self (recover w p.bellEnc x y d - 1/4)]
  linarith

theorem qubit_of_disclosure (main : DisclosureBound) : QubitBound := by
  intro u v huv
  obtain ⟨c,hc,m,H⟩ := main (3/4 - (u+v)/2) (by linarith)
  refine ⟨c,hc,max 1 m,?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w p h
  exact H n (le_of_max_le_right hn) L R X Y U V w p.bellEnc
    (qubit_gap (le_of_max_le_left hn) w p h)

end
end QuantumCDS
