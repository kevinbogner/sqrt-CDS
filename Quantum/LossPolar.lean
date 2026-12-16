import Quantum.LossBasic

/-!
# A singular factorization and trace duality

The normalized columns of a matrix in a right singular basis give a
contraction, with zero columns for zero singular values. This avoids
choosing an orthonormal completion of the left singular vectors.
-/

namespace QuantumCDS
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

lemma product {A B : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 := by
  calc
    _ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B
    _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma entry_re {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (i j : I) : (A i j).re ≤ 1 := by
  have hb := (PiLp.norm_apply_le _ i).trans (l2_opNorm_mulVec A (EuclideanSpace.single j 1))
  have hc : ‖A i j‖ ≤ ‖A‖ := by
    simpa [EuclideanSpace.single, mulVec_single_one, col] using hb
  exact (Complex.re_le_norm _).trans (hc.trans ha)

lemma D_norm {s : I → ℝ} (h : ∀ i, |s i| ≤ 1) : ‖D s‖ ≤ 1 := by
  rw [D, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa [Real.norm_eq_abs] using h

lemma norm_of_gram {A : Matrix I I ℂ} (h : ‖Aᴴ * A‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

lemma V_norm (M : Matrix I I ℂ) : ‖V M‖ ≤ 1 := by
  apply norm_of_gram
  rw [star_V]
  simpa [D] using (D_norm (s := fun _ : I => 1) (by simp))

lemma vanishes (M : Matrix I I ℂ) (s : I → ℝ) (h : ∀ i, singular M i * s i = 0) :
    M * V M * D s = 0 := by
  apply conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, D_star, ← mul_assoc, mul_assoc (D s), gram, D_mul, D_mul]
  have hz : (fun i => (s i * singular M i ^ 2) * s i) = (fun _ => (0 : ℝ)) := by
    funext i
    rw [sq, mul_assoc, mul_assoc, h, mul_zero, mul_zero]
  rw [hz]
  simp [D]

def U (M : Matrix I I ℂ) : Matrix I I ℂ :=
  M * V M * D (fun i => (singular M i)⁻¹)

lemma star_U_M (M : Matrix I I ℂ) : (U M)ᴴ * (M * V M) = D (singular M) := by
  rw [U, conjTranspose_mul, D_star, mul_assoc, gram, D_mul]
  congr 1
  funext i
  by_cases h : singular M i = 0
  · simp [h]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

lemma U_norm (M : Matrix I I ℂ) : ‖U M‖ ≤ 1 := by
  apply norm_of_gram
  conv_lhs => arg 1; rhs; unfold U
  rw [← mul_assoc, star_U_M, D_mul]
  apply D_norm
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [mul_inv_cancel₀ h]

lemma U_mul (M : Matrix I I ℂ) : U M * D (singular M) = M * V M := by
  rw [U, mul_assoc, D_mul]
  apply sub_eq_zero.mp
  conv_lhs => rhs; rw [← mul_one (M * V M)]
  rw [← mul_sub]
  have hD : D (fun i => (singular M i)⁻¹ * singular M i) - 1 =
      D (fun i => (singular M i)⁻¹ * singular M i - 1) := by
    conv_lhs => rhs; rw [← diagonal_one]
    simp only [D, diagonal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hD]
  apply vanishes
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [inv_mul_cancel₀ h]

def form (M : Matrix I I ℂ) (s : I → ℝ) : Matrix I I ℂ :=
  U M * D s * (V M)ᴴ

lemma reconstruct (M : Matrix I I ℂ) : form M (singular M) = M := by
  rw [form, U_mul, mul_assoc, V_star, mul_one]

lemma trace_D (s : I → ℝ) (A : Matrix I I ℂ) :
    ((D s * A).trace).re = ∑ i, s i * (A i i).re := by
  simp [D, trace, diag, diagonal_mul, Complex.re_sum]

lemma trace_form_le {M W : Matrix I I ℂ} {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hw : ‖W‖ ≤ 1) : ((W * form M s).trace).re ≤ ∑ i, s i := by
  rw [form, ← mul_assoc, ← mul_assoc, trace_mul_comm _ (V M)ᴴ, ← mul_assoc,
    trace_mul_comm _ (D s), trace_D]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs i) ?_
  apply entry_re
  apply product
  · rw [l2_opNorm_conjTranspose]
    exact V_norm M
  · exact product hw (U_norm M)

def polar (M : Matrix I I ℂ) : Matrix I I ℂ := V M * (U M)ᴴ

lemma polar_norm (M : Matrix I I ℂ) : ‖polar M‖ ≤ 1 := by
  apply product (V_norm M)
  rw [l2_opNorm_conjTranspose]
  exact U_norm M

lemma polar_trace (M A : Matrix I I ℂ) :
    ((polar M * M * A).trace).re =
      ∑ i, singular M i * (((V M)ᴴ * A * V M) i i).re := by
  have h : (U M)ᴴ * M = D (singular M) * (V M)ᴴ := by
    rw [← star_U_M, mul_assoc, mul_assoc, V_star, mul_one]
  rw [polar, mul_assoc (V M), h, mul_assoc (V M), trace_mul_comm (V M), mul_assoc,
    mul_assoc, trace_D]
  simp only [mul_assoc]

lemma polar_nuclear (M : Matrix I I ℂ) : ((polar M * M).trace).re = nuclear M := by
  simpa [star_V, nuclear] using polar_trace M 1

end Loss

open Loss

lemma re_trace_mul_le_nuclear {W : Matrix I I ℂ} (hw : ‖W‖ ≤ 1) (M : Matrix I I ℂ) :
    ((W * M).trace).re ≤ nuclear M := by
  simpa only [reconstruct, nuclear] using trace_form_le (M := M) (sn M) hw

lemma nuclear_add_le (A B : Matrix I I ℂ) :
    nuclear (A+B) ≤ nuclear A + nuclear B := by
  have hw := polar_norm (A+B)
  rw [← polar_nuclear (A+B), mul_add, trace_add, Complex.add_re]
  exact add_le_add (re_trace_mul_le_nuclear hw A) (re_trace_mul_le_nuclear hw B)

end
end QuantumCDS
