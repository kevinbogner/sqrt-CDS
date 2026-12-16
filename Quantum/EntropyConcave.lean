import Quantum.Spectrum

/-!
# Entropy of a mixture

In an eigenbasis of the average, the diagonal of each summand is
obtained from its eigenvalues by a doubly stochastic matrix. Scalar
concavity applies with the mixture weights times these overlaps.
-/
namespace QuantumCDS
open Matrix Finset Real
open scoped ComplexOrder
noncomputable section

variable {L I : Type} [Fintype L] [Fintype I] [DecidableEq L]

namespace Mixture

def wt (U : unitaryGroup L ℂ) (i j : L) : ℝ := ‖U.val i j‖ ^ 2

theorem row (U : unitaryGroup L ℂ) (i : L) : (∑ j, wt U i j) = 1 := by
  apply Complex.ofReal_injective
  have he : U.val * U.valᴴ = 1 := U.property.2
  have h := congrFun (congrFun he i) i
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply_eq,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum] at h
  exact h

theorem col (U : unitaryGroup L ℂ) (j : L) : (∑ i, wt U i j) = 1 := by
  have he : U.valᴴ * U.val = 1 := U.property.1
  have h := congrFun (congrFun he j) j
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply_eq,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum] at h
  apply Complex.ofReal_injective
  exact h

theorem entry (V : unitaryGroup L ℂ) {ρ : Matrix L L ℂ} (h : ρ.IsHermitian) (k : L) :
    (V.valᴴ * ρ * V.val) k k =
      ((∑ j, wt (star V * h.eigenvectorUnitary) k j * h.eigenvalues j : ℝ) : ℂ) := by
  let W := star V * h.eigenvectorUnitary
  have he : V.valᴴ * ρ * V.val =
      W.val * diagonal (fun j => (h.eigenvalues j : ℂ)) * W.valᴴ := by
    conv_lhs => arg 1; arg 2; rw [h.spectral_theorem]
    change V.valᴴ * (h.eigenvectorUnitary.val * _ * h.eigenvectorUnitary.valᴴ) * V.val =
      V.valᴴ * h.eigenvectorUnitary.val * _ * (V.valᴴ * h.eigenvectorUnitary.val)ᴴ
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rfl
  rw [he, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply, mul_right_comm,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  rfl

theorem to_nat_log {ρ : Matrix L L ℂ} (h : ρ.PosSemidef) :
    entropy ρ * log 2 = ∑ i, negMulLog (h.isHermitian.eigenvalues i) := by
  rw [entropy, dite_eq_left h.isHermitian, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  rw [negMulLog_eq_neg,Real.logb]
  field_simp

end Mixture
open Mixture

theorem entropy_concave (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : I → Matrix L L ℂ) (hρ : ∀ i, (ρ i).PosSemidef) :
    ∑ i, p i * entropy (ρ i) ≤ entropy (∑ i, p i • ρ i) := by
  let M := ∑ i, p i • ρ i
  have hm : M.PosSemidef := Matrix.posSemidef_sum _ fun i _ => (hρ i).smul (hp i)
  let V := hm.isHermitian.eigenvectorUnitary
  let U := fun i => star V * (hρ i).isHermitian.eigenvectorUnitary
  let a := fun (r : I × L) => (hρ r.1).isHermitian.eigenvalues r.2
  let w := fun k (r : I × L) => p r.1 * wt (U r.1) k r.2
  have hw (k : L) : ∑ r, w k r = 1 := by
    simp only [Fintype.sum_prod_type, w, ← mul_sum, Mixture.row, mul_one, hs]
  have hev (k : L) : ∑ r, w k r * a r = hm.isHermitian.eigenvalues k := by
    have hc := hm.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at hc
    have he : (V.valᴴ * M * V.val) k k = (hm.isHermitian.eigenvalues k : ℂ) :=
      (congrFun (congrFun hc k) k).trans (diagonal_apply_eq _ _)
    apply Complex.ofReal_injective
    rw [← he]
    conv_rhs => unfold M
    simp only [Fintype.sum_prod_type,w,a,mul_assoc,← mul_sum,Complex.ofReal_sum,
      Complex.ofReal_mul,Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc,entry V (hρ i).isHermitian,Complex.ofReal_sum]
    simp only [Complex.ofReal_mul,U]
  have hj (k : L) : (∑ r, w k r * negMulLog (a r)) ≤ negMulLog (hm.isHermitian.eigenvalues k) := by
    rw [← hev]
    exact concaveOn_negMulLog.le_map_sum (w := w k) (p := a)
      (fun r _ => mul_nonneg (hp _) (sq_nonneg _)) (hw k)
      (fun r _ => (hρ _).eigenvalues_nonneg _)
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
  rw [to_nat_log hm,sum_mul]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => hj k)
  conv_rhs => rw [sum_comm]
  simp only [Fintype.sum_prod_type, w, a, ← sum_mul, ← mul_sum, Mixture.col, mul_one]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, to_nat_log (hρ i)]

end
end QuantumCDS
