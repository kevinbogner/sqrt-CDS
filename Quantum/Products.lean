import Quantum.Blocks
import Quantum.EstimateSpectrum

/-! # Tensor squares of prepared states -/
namespace QuantumCDS
noncomputable section
open Real Matrix Finset
open scoped Kronecker ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ} {p : I → ℝ}

lemma Frame.square (h : Frame P p) :
    Frame (P ⊗ₖ P) (fun z => p z.1 * p z.2) := by
  obtain ⟨U,hu,hv,he⟩ := h.gram
  refine ⟨⟨U ⊗ₖ U, ?_, ?_, ?_⟩,fun i => mul_nonneg (h.nn _) (h.nn _), ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,hu,one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,hv,one_kronecker_one]
  · rw [he,mul_kronecker_mul,mul_kronecker_mul,conjTranspose_kronecker]
    simp [Loss.D,diagonal_kronecker_diagonal]
  · rw [Fintype.sum_prod_type]
    simp [← mul_sum,h.sum]

lemma density.deficit_square (h : density P) : deficit (P ⊗ₖ P) = 2*deficit P := by
  have := h.nonempty
  have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have ht (x y : ℝ) :
      x*y * logb 2 ((Fintype.card I : ℝ)*Fintype.card I*(x*y)) =
      x*logb 2 ((Fintype.card I : ℝ)*x)*y + x*(y*logb 2 ((Fintype.card I : ℝ)*y)) := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [mul_mul_mul_comm, logb_mul (mul_ne_zero hd hx) (mul_ne_zero hd hy)]
    ring
  rw [h.frame.square.deficit, h.deficit_eq, Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [ht,sum_add_distrib,← mul_sum, ← sum_mul, spectrum_sum h.1 h.2,one_mul,mul_one,two_mul]

lemma boundedSpectrum.square {b : ℝ} (hs : boundedSpectrum P b) (hd : density P) :
    boundedSpectrum (P ⊗ₖ P) (2*b) := by
  apply hd.frame.square.bounded
  intro i
  rw [Fintype.card_prod,Nat.cast_mul,mul_mul_mul_comm,two_mul,rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (hs.eigen hd.1 i.1) (hs.eigen hd.1 i.2)
    (mul_nonneg (by positivity) (hd.1.eigenvalues_nonneg _)) (by positivity)

lemma nuclear_neg (M : Matrix I I ℂ) : nuclear (-M) = nuclear M := by
  simpa using nuclear_smul (-1) M

lemma density.square_error (h : density P) {M : Matrix I I ℂ} {ξ : ℝ}
    (hξ : ξ < 1 / 2) (he : nuclear (P-M) ≤ ξ / 4) :
    nuclear (P ⊗ₖ P - M ⊗ₖ M) ≤ ξ := by
  have hp := Estimate.nuclear_density h
  have hl := nuclear_nonneg (P-M)
  have hm : nuclear M ≤ 2 := by
    have hg := nuclear_add_le P (-(P-M))
    rw [← sub_eq_add_neg, sub_sub_cancel, nuclear_neg] at hg
    linarith
  have hid : P ⊗ₖ P - M ⊗ₖ M = (P-M) ⊗ₖ P + M ⊗ₖ (P-M) := by
    ext i j
    simp [kroneckerMap_apply]
    ring
  rw [hid]
  apply (nuclear_add_le _ _).trans
  rw [nuclear_kronecker, nuclear_kronecker, hp]
  nlinarith

end
end QuantumCDS
