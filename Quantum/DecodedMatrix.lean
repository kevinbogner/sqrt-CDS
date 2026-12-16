import Quantum.TraceDuality
import Quantum.Basis

/-! # States after encoding and decoding

For a fixed pure input, the discarded registers index a sum of vector
states. Taking the trace recovers the input norm. Pairing this sum with
an effect gives the operational outcome probability.
-/
namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y]

theorem vector_positive (v : Z → Y → ℂ) : (vectorState v).PosSemidef :=
  posSemidef_vecMulVec_self_star (fun i : Z × Y => v i.1 i.2)

theorem vector_hermitian (v : Z → Y → ℂ) : (vectorState v).IsHermitian :=
  (vector_positive v).isHermitian

theorem vector_trace (v : Z → Y → ℂ) :
    (vectorState v).trace = ((∑ z, ∑ y, ‖v z y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, vectorState, Fintype.sum_prod_type, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

theorem vector_pair (v : Z → Y → ℂ) (h : Effect Z Y) :
    h.prob v = Choi.pair (vectorState v) h.matrix :=
  effect_evaluation Z Y h v

theorem decode_positive (v : Z → X → Y → ℂ) (d : Decoder Y) :
    (decodeState v d).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => vector_positive _

theorem decode_hermitian (v : Z → X → Y → ℂ) (d : Decoder Y) :
    (decodeState v d).IsHermitian :=
  (decode_positive v d).isHermitian

theorem decode_trace (v : Z → X → Y → ℂ) (d : Decoder Y) :
    (decodeState v d).trace = ((∑ z, ∑ t, ∑ y, ‖v z t y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [decodeState, trace_sum, vector_trace, ← Complex.ofReal_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simpa only [Fintype.sum_prod_type_right] using d.op.preserves (v z t)

theorem decoded_pair (v : Z → X → Y → ℂ) (d : Decoder Y) (h : Effect Z Q) :
    decoded v d h = Choi.pair (decodeState v d) h.matrix := by
  simp only [decoded, vector_pair, decodeState, Choi.pair, Matrix.sum_mul, trace_sum, Complex.re_sum]

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

theorem out_norm (p : Operations n L R X Y U V) (x y : Word n) (v : Pure L R)
    (ξ : Z → Q → ℂ) :
    (∑ z, ∑ t, ∑ u, ‖p.out x y v ξ z t u‖ ^ 2) = ∑ z, ∑ s, ‖ξ z s‖ ^ 2 := by
  refine sum_congr rfl fun z _ => ?_
  let a (i : Q × L) (r : R) := ξ z i.1 * v.amp i.2 r
  have he (t : X × Y) (u : U × V) :
      p.out x y v ξ z t u = Compression.pair (p.a x) (p.b y) a (t.1,u.1) (t.2,u.2) := by
    simp only [Operations.out, Compression.pair, a, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ i, ∑ j, ‖Compression.pair (p.a x) (p.b y) a i j‖ ^ 2 := by
      simp only [he, Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ r, ‖a i r‖ ^ 2 := Compression.pair_preserves _ _ _
    _ = _ := by
      simp only [a, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
        v.normalized, mul_one]

end
end QuantumCDS
