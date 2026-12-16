import Quantum.HelstromSpectral
import Quantum.Basis
import Quantum.Output
import Quantum.Choi

/-!
# Helstrom's theorem for bit disclosure

The two diagonal blocks of the decoder Choi matrix form a binary
measurement. Conversely every binary measurement can be realized by a
decoder. Applying the spectral optimization to the difference of the
two message states gives the operational distance.
-/
namespace QuantumCDS
open Matrix Choi Finset
open scoped MatrixOrder ComplexOrder

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

namespace Helstrom

theorem outcome_nonneg (d : Decoder U) (s : Q) : 0 ≤ block (choi d) s s :=
  ((choi_nonneg d).posSemidef.submatrix (s, ·)).nonneg

theorem outcome_le [DecidableEq U] (d : Decoder U) : block (choi d) 0 0 ≤ 1 :=
  (le_add_of_nonneg_right (outcome_nonneg d 1)).trans_eq (choi_marginal d)

theorem decoder_of_effect [DecidableEq U] (F : Matrix U U ℂ) (h : 0 ≤ F) (h' : F ≤ 1) :
    ∃ d : Decoder U, block (choi d) 0 0 = F := by
  let W := includeAt 0 F + includeAt 1 (1-F)
  have hw : 0 ≤ W := add_nonneg (includeAt_nonneg _ h) (includeAt_nonneg _ (sub_nonneg.mpr h'))
  have hm : marginal W = 1 := by
    rw [marginal_add, marginal_includeAt,marginal_includeAt,add_sub_cancel]
  obtain ⟨d,hd⟩ := of_marginal hw hm
  refine ⟨d,?_⟩
  rw [hd]
  ext i j
  simp [W,block,includeAt]

theorem gram_prob (d : Decoder U) (s : Q) (v : U → ℂ) :
    pair (Output.gram v) (block (choi d) s s) =
      ∑ j : d.Env, ‖∑ i, d.op.amp (s,j) i * v i‖ ^ 2 := by
  have he : (Output.gram v * block (choi d) s s).trace =
      ((∑ j : d.Env, ‖∑ i, d.op.amp (s,j) i * v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Output.gram,vecMulVec_apply,
      Pi.star_apply,block,submatrix_apply,choi,rows,of_apply,conjTranspose_apply,
      Finset.mul_sum,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,
      star_sum, star_mul, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  rw [pair,he,Complex.ofReal_re]

private theorem wave_trace (e : BitEncoders n L R X Y U V) (x y : Word n) (s : Q)
    (v : Pure L R) : (∑ t, ∑ u, ‖e.wave v x y s t u‖ ^ 2) = 1 := by
  refine Eq.trans ?_ ((Compression.pair_preserves (e.a x s) (e.b y s) v.amp).trans v.normalized)
  simp only [Fintype.sum_prod_type, BitEncoders.wave, Compression.pair]
  exact sum_congr rfl fun _ _ => sum_comm

variable (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n)

theorem message_expand (s : Q) :
    bitMessage w e x y s = ∑ h, w.p h • ∑ t, Output.gram (e.wave (w.state h) x y s t) := by
  ext i j
  simp only [bitMessage,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Output.gram,
    vecMulVec_apply,Pi.star_apply]

theorem message_density (s : Q) : density (bitMessage w e x y s) := by
  rw [message_expand]
  refine ⟨posSemidef_sum _ fun h _ =>
    (posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _).smul (w.nonneg h), ?_⟩
  have he (v : Pure L R) :
      (∑ t, Output.gram (e.wave v x y s t)).trace = 1 := by
    have hh := congrArg Complex.ofReal (wave_trace e x y s v)
    simp only [Complex.ofReal_sum,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self] at hh
    rw [trace_sum]
    simp only [Output.gram,trace_vecMulVec,dotProduct,Pi.star_apply,Complex.star_def]
    simpa only [mul_comm] using hh
  rw [trace_sum]
  simp only [trace_smul,he,Complex.real_smul,mul_one,← Complex.ofReal_sum,w.total,Complex.ofReal_one]

theorem correct_eq (d : Decoder (U × V)) (s : Q) :
    bitCorrect w e x y d s = pair (bitMessage w e x y s) (block (choi d) s s) := by
  rw [message_expand,pair,Matrix.sum_mul,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul,Complex.real_smul,Complex.re_ofReal_mul,Matrix.sum_mul,
    trace_sum,Complex.re_sum]
  exact congrArg (w.p i * ·) (sum_congr rfl fun t _ => (gram_prob d s _).symm)

variable [DecidableEq U] [DecidableEq V]

theorem guess_eq (d : Decoder (U × V)) :
    bitGuess w e x y d = (1 + pair (bitMessage w e x y 0 - bitMessage w e x y 1)
      (block (choi d) 0 0)) / 2 := by
  have hh : block (choi d) 1 1 = 1 - block (choi d) 0 0 :=
    (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (choi_marginal d)))
  rw [bitGuess,Fin.sum_univ_two,correct_eq,correct_eq,hh,pair_sub',pair_one,
    (message_density w e x y 1).2,Complex.one_re,pair_sub]
  ring

theorem optimum :
    sSup (Set.range (bitGuess w e x y)) =
      (1 + nuclear (bitMessage w e x y 0 - bitMessage w e x y 1) / 2) / 2 := by
  let A := bitMessage w e x y 0 - bitMessage w e x y 1
  have h0 := message_density w e x y 0
  have h1 := message_density w e x y 1
  have ha : A.IsHermitian := h0.1.isHermitian.sub h1.1.isHermitian
  have ht : A.trace = 0 := by unfold A; rw [trace_sub,h0.2,h1.2,sub_self]
  have hmax : ∀ r ∈ Set.range (bitGuess w e x y), r ≤ (1+nuclear A/2)/2 := by
    rintro _ ⟨d,rfl⟩
    rw [guess_eq]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (upper ha ht (outcome_nonneg d 0) (outcome_le d)) _) (by norm_num)
  obtain ⟨F,hF,hF',he⟩ := attain ha ht
  obtain ⟨d,hd⟩ := decoder_of_effect F hF hF'
  refine le_antisymm (csSup_le ⟨_,d,rfl⟩ hmax)
    (le_trans ?_ (le_csSup ⟨_,hmax⟩ (Set.mem_range_self d)))
  rw [guess_eq,hd,he]

end Helstrom

theorem bitDistance_eq (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) [DecidableEq U] [DecidableEq V] :
    bitDistance w e x y = nuclear (bitMessage w e x y 0 - bitMessage w e x y 1) / 2 := by
  rw [bitDistance,Helstrom.optimum]
  ring

end QuantumCDS
