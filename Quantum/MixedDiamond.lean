import Quantum.Mixed
import Quantum.MessageMatrix
import Quantum.Diamond

/-!
# The operational and trace norm versions of diamond error

Use one common comparison for the selected receiver, the authorized
decoder and the independent simulator. In particular the simulator state
has the same amplitude matrix for all inputs and reference systems at
each fixed classical pair.
-/

namespace QuantumCDS
open Finset Matrix Choi
open scoped ComplexOrder
noncomputable section

variable {L R X Y U V Z : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] [Fintype Z] {n : ℕ}
variable (w : Source L R) (p : Operations n L R X Y U V) (x y : Word n)

theorem ideal_density (ξ : Z → Q → ℂ) (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1) :
    density (vectorState ξ) :=
  ⟨vector_positive ξ, by rw [vector_trace,hξ,Complex.ofReal_one]⟩

theorem routed_density (d : Decoders n X Y U V) (ξ : Z → Q → ℂ)
    (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1) : density (routedState w p d x y ξ) := by
  apply mixture_density
  intro i
  split
  · exact ⟨decode_positive _ _, by rw [decode_trace, out_norm, hξ, Complex.ofReal_one]⟩
  · refine ⟨decode_positive _ _, ?_⟩
    rw [decode_trace]
    conv_lhs => arg 1; arg 2; ext z; rw [sum_comm]
    rw [out_norm, hξ, Complex.ofReal_one]

theorem routed_pair (d : Decoders n X Y U V) (ξ : Z → Q → ℂ) (h : Effect Z Q) :
    pair (routedState w p d x y ξ) h.matrix = delivered w p d x y ξ h := by
  rw [routedState, mixture_pair, delivered]
  refine sum_congr rfl fun i _ => ?_
  split <;> rw [decoded_pair]

theorem recovered_density (d : Decoder (U × V)) (ξ : Z → Q → ℂ)
    (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1) : density (recoveredState w p x y d ξ) := by
  apply mixture_density
  intro i
  exact ⟨decode_positive _ _, by rw [decode_trace, out_norm, hξ, Complex.ofReal_one]⟩

theorem recovered_pair (d : Decoder (U × V)) (ξ : Z → Q → ℂ) (h : Effect Z Q) :
    pair (recoveredState w p x y d ξ) h.matrix =
      ∑ i, w.p i * decoded (p.out x y (w.state i) ξ) d h := by
  rw [recoveredState, mixture_pair]
  simp only [decoded_pair]

theorem routing_iff (d : Decoders n X Y U V) (ε : ℝ) :
    routingError w p d x y ε ↔ rawErrorAtMost w p d x y ε := by
  classical
  constructor
  · intro hm Z _ ξ hξ h
    have hu := (mixed_close_iff _ _ (routed_density w p x y d) ideal_density ε).mp
      (hm Z) ξ hξ h
    rwa [routed_pair, ← vector_pair] at hu
  · intro ht Z _ _
    apply (mixed_close_iff _ _ (routed_density w p x y d) ideal_density ε).mpr
    intro ξ hξ h
    rw [routed_pair, ← vector_pair]
    exact ht Z ξ hξ h

theorem diamond_equivalence : DiamondEquivalence := by
  classical
  intro n L R X Y U V _ _ _ _ _ _ _ _ w p
  refine ⟨fun d x y ε => routing_iff w p x y d ε, ?_⟩
  intro u v
  constructor
  · rintro ⟨h₁,h₀⟩
    constructor
    · intro x y he
      obtain ⟨d,hd⟩ := h₁ x y he
      refine ⟨d, fun Z _ ξ hξ h => ?_⟩
      have hh := (mixed_close_iff _ _ (recovered_density w p x y d) ideal_density u).mp
        (hd Z) ξ hξ h
      rwa [recovered_pair, ← vector_pair] at hh
    · intro x y he
      obtain ⟨K,_,m,hm,hs⟩ := h₀ x y he
      refine ⟨K,inferInstance,m,hm,fun Z _ ξ hξ h => ?_⟩
      have hh := (mixed_close_iff _ _ (message_density w p x y)
        (simulated_density m hm) v).mp (hs Z) ξ hξ h
      rwa [message_pair, simulated_pair] at hh
  · rintro ⟨h₁,h₀⟩
    constructor
    · intro x y he
      obtain ⟨d,hd⟩ := h₁ x y he
      refine ⟨d, fun Z _ _ => ?_⟩
      apply (mixed_close_iff _ _ (recovered_density w p x y d) ideal_density u).mpr
      intro ξ hξ h
      rw [recovered_pair, ← vector_pair]
      exact hd Z ξ hξ h
    · intro x y he
      obtain ⟨K,_,m,hm,hs⟩ := h₀ x y he
      refine ⟨K,inferInstance,m,hm,fun Z _ _ => ?_⟩
      apply (mixed_close_iff _ _ (message_density w p x y) (simulated_density m hm) v).mpr
      intro ξ hξ h
      rw [message_pair, simulated_pair]
      exact hs Z ξ hξ h

end
end QuantumCDS
