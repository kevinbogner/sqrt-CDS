import Quantum.Helstrom
import Quantum.BitErrors

/-!
# Unhalved trace norm and binary tests

The effect of a contraction is its Gram matrix. Conversely, use one
outcome of a binary measurement to realize the maximizing projector.
This gives the factor of two for any reference and output spaces.
-/
namespace QuantumCDS
open Matrix Choi Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

namespace Effect
variable {Z Y : Type} [Fintype Z] [Fintype Y]

def rows (h : Effect Z Y) : Matrix h.K (Z × Y) ℂ := fun k i => h.amp k i.1 i.2

theorem matrix_eq (h : Effect Z Y) : h.matrix = h.rowsᴴ * h.rows := rfl

theorem nonneg (h : Effect Z Y) : 0 ≤ h.matrix :=
  (posSemidef_conjTranspose_mul_self h.rows).nonneg

private theorem norm_sq {I : Type} [Fintype I] (v : I → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem quadratic (h : Effect Z Y) (v : Z × Y → ℂ) :
    star v ⬝ᵥ h.matrix *ᵥ v = (h.prob (fun z y => v (z,y)) : ℂ) := by
  rw [matrix_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, norm_sq]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, prob, rows]

theorem le_one [DecidableEq Z] [DecidableEq Y] (h : Effect Z Y) : h.matrix ≤ 1 := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨PosSemidef.one.isHermitian.sub
    h.nonneg.posSemidef.isHermitian, ?_⟩
  intro v
  rw [sub_mulVec, dotProduct_sub, one_mulVec, quadratic, norm_sq, sub_nonneg,
    Fintype.sum_prod_type]
  exact ⟨h.contraction (fun z y => v (z,y)), rfl⟩

def ofDecoder (d : Decoder (Z × Y)) : Effect Z Y where
  K := d.Env
  amp j z y := d.op.amp (0,j) (z,y)
  contraction v := by
    have hh := (d.outcome 0).contraction (fun _ i => v i.1 i.2)
    simpa only [Fintype.sum_unique, Fintype.sum_prod_type, Decoder.outcome] using! hh

theorem realize [DecidableEq Z] [DecidableEq Y] {F : Matrix (Z × Y) (Z × Y) ℂ}
    (h : 0 ≤ F) (h' : F ≤ 1) : ∃ t : Effect Z Y, t.matrix = F := by
  obtain ⟨d,hd⟩ := Helstrom.decoder_of_effect F h h'
  exact ⟨ofDecoder d, hd⟩

end Effect

theorem effect_evaluation : EffectEvaluation := by
  intro Z Y _ _ h v
  let u := fun i : Z × Y => v i.1 i.2
  change h.prob v = (vecMulVec u (star u) * h.matrix).trace.re
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec,
    Effect.quadratic, Complex.ofReal_re]

theorem trace_duality : TraceDuality := by
  intro Z Y _ _ _ _ ρ σ hρ hσ he ε
  have hh := hρ.sub hσ
  have ht : (ρ-σ).trace = 0 := by rw [trace_sub,he,sub_self]
  constructor
  · intro hn h
    have hp := Helstrom.upper hh ht h.nonneg h.le_one
    have hu := Helstrom.upper hh ht (sub_nonneg.mpr h.le_one)
      (sub_le_self (1 : Matrix (Z × Y) (Z × Y) ℂ) h.nonneg)
    rw [pair_sub',pair_one,ht,Complex.zero_re] at hu
    change 2 * |pair (ρ-σ) h.matrix| ≤ ε
    have ha : |pair (ρ-σ) h.matrix| ≤ nuclear (ρ-σ)/2 := abs_le.mpr ⟨by linarith, hp⟩
    linarith
  · intro h
    obtain ⟨F,hF,hF',hf⟩ := Helstrom.attain hh ht
    obtain ⟨t,rfl⟩ := Effect.realize hF hF'
    have hc : 2 * |pair (ρ-σ) t.matrix| ≤ ε := h t
    rw [hf] at hc
    linarith [le_abs_self (nuclear (ρ-σ)/2)]

theorem trace_of_bit (main : BitBound) : BitTraceBound := by
  intro g hg
  obtain ⟨c,hc,m,H⟩ := main g hg
  refine ⟨c,hc,m,?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e h
  have he : bitDistance w e = bitTraceDistance w e :=
    funext fun x => funext fun y => bitDistance_eq w e x y
  exact H n hn L R X Y U V w e (by rw [he]; exact h)

end
end QuantumCDS
