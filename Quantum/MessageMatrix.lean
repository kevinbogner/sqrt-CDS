import Quantum.DecodedMatrix

/-! # The real and simulated message states

Both states include the untouched reference. In the simulated state we
trace out the input qubit and the simulator's purifying register.
-/
namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {L R X Y U V Z : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] [Fintype Z] {n : ℕ}

theorem message_density (w : Source L R) (p : Operations n L R X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1) :
    density (messageState w p x y ξ) := by
  refine ⟨posSemidef_sum _ fun i _ =>
    (posSemidef_sum _ fun _ _ => vector_positive _).smul (w.nonneg i), ?_⟩
  have ht (v : Pure L R) :
      (∑ t, vectorState (fun z b => p.out x y v ξ z t b)).trace = 1 := by
    simp only [trace_sum, vector_trace, ← Complex.ofReal_sum]
    rw [sum_comm, out_norm, hξ, Complex.ofReal_one]
  rw [messageState, trace_sum]
  simp only [trace_smul, ht, Complex.real_smul, mul_one, ← Complex.ofReal_sum, w.total,
    Complex.ofReal_one]

theorem message_pair (w : Source L R) (p : Operations n L R X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) (h : Effect Z (U × V)) :
    Choi.pair (messageState w p x y ξ) h.matrix =
      ∑ i, w.p i * ∑ t, h.prob (fun z b => p.out x y (w.state i) ξ z t b) := by
  simp only [messageState, vector_pair, Choi.pair, Matrix.sum_mul, Matrix.smul_mul,
    trace_sum, trace_smul, Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul]

variable {K : Type} [Fintype K]

theorem simulated_density (m : K → Y → ℂ) (hm : (∑ k, ∑ t, ‖m k t‖ ^ 2) = 1)
    (ξ : Z → Q → ℂ) (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1) :
    density (simulatedState m ξ) := by
  refine ⟨posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => vector_positive _, ?_⟩
  simp only [simulatedState, trace_sum, vector_trace, ← Complex.ofReal_sum, norm_mul, mul_pow]
  have hi (i : Q) : (∑ k, ∑ z, ∑ t, ‖ξ z i‖ ^ 2 * ‖m k t‖ ^ 2) = ∑ z, ‖ξ z i‖ ^ 2 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, hm, mul_one]
  simp_rw [hi]
  rw [sum_comm, hξ, Complex.ofReal_one]

theorem simulated_pair (m : K → Y → ℂ) (ξ : Z → Q → ℂ) (h : Effect Z Y) :
    Choi.pair (simulatedState m ξ) h.matrix =
      ∑ i, ∑ k, h.prob (fun z b => ξ z i * m k b) := by
  simp only [simulatedState, vector_pair, Choi.pair, Matrix.sum_mul, trace_sum, Complex.re_sum]

end
end QuantumCDS
