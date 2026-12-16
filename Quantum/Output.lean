import Quantum.Operator
import Quantum.Optimal

/-!
# Density matrices of local channel outputs

The sum over an input ensemble and a discarded environment gives a
positive matrix of unit trace. Its optimized matrix score agrees with
the amplitude definition, for the same set of allowed decoders.
-/
namespace QuantumCDS
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
open Matrix
open scoped ComplexOrder

namespace Output
abbrev D (U V : Type) := (Q × U) × V

def gram (z : A → ℂ) : Matrix A A ℂ := vecMulVec z (star z)

def unpack (v : Wave X (U × V)) (i : X) (p : D U V) := v p.1.1 i (p.1.2,p.2)

variable (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)

theorem expand :
    output w e x y =
      ∑ i, w.p i • ∑ t, gram (unpack (e.wave (w.state i) x y) t) := by
  ext i j
  simp only [output, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, gram,
    vecMulVec_apply, Pi.star_apply, unpack]

theorem gram_trace (v : Wave X (U × V)) :
    (∑ i, gram (unpack v i)).trace = (mass v : ℂ) := by
  rw [trace_sum]
  simp only [gram, trace_vecMulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, mass, Complex.ofReal_sum]
  conv_rhs => rw [sum_comm]
  simp only [D, Fintype.sum_prod_type, unpack]

def contraction (d : Decoder (U × V)) (M : Matrix (D U V) (D U V) ℂ) : ℂ :=
  ∑ j : d.Env, ∑ s : Q, ∑ u : U × V, ∑ t : Q, ∑ v : U × V,
    d.op.amp (s,j) u * M ((s,u.1),u.2) ((t,v.1),v.2) * star (d.op.amp (t,j) v)

variable (d : Decoder (U × V))

theorem contraction_sum (f : A → Matrix (D U V) (D U V) ℂ) :
    contraction d (∑ i, f i) = ∑ i, contraction d (f i) := by
  unfold contraction
  simp only [Matrix.sum_apply, mul_sum, sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext j; rw [sum_comm]
    arg 2; ext s; rw [sum_comm]
    arg 2; ext u; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]

theorem contraction_smul (c : ℝ) (M : Matrix (D U V) (D U V) ℂ) :
    contraction d (c • M) = (c : ℂ) * contraction d M := by
  simp only [contraction, Matrix.smul_apply, Complex.real_smul, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype X] in
theorem contraction_gram (v : Wave X (U × V)) (i : X) :
    contraction d (gram (unpack v i)) =
      ((∑ j : d.Env, ‖∑ s, ∑ u, d.op.amp (s,j) u * v s i u‖ ^ 2 : ℝ) : ℂ) := by
  rw [contraction, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [star_sum, star_mul, mul_sum, gram, vecMulVec_apply, Pi.star_apply, unpack]
  refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
  ring
end Output

open Output
variable (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)

theorem output_density : density (output w e x y) := by
  rw [expand]
  constructor
  · exact posSemidef_sum _ fun i _ =>
      (posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _).smul (w.nonneg i)
  · rw [trace_sum]
    simp only [trace_smul, gram_trace, Encoders.wave, encode_mass, Complex.ofReal_one,
      Complex.real_smul, mul_one, ← Complex.ofReal_sum, w.total]

theorem response_eq (d : Decoder (U × V)) :
    response (output w e x y) d = recover w e x y d := by
  change (contraction d (output w e x y)).re / 2 = _
  rw [expand]
  simp only [contraction_sum, contraction_smul, contraction_gram, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, recover, score, ← mul_div_assoc, ← sum_div]

theorem best_eq : best (output w e x y) = optimal w e x y := by
  rw [best, optimal, show response (output w e x y) = recover w e x y from funext (response_eq w e x y)]

end
end QuantumCDS
