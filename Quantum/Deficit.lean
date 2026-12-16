import Quantum.Operator
import Quantum.Spectrum

/-! # The uniform bound on the entropy deficit -/
namespace QuantumCDS
noncomputable section
open Real Matrix Finset
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} {b : ℝ}

omit [DecidableEq I] in
lemma density.nonempty (hm : density M) : Nonempty I := by
  by_contra! h
  have ht := hm.2
  simp [Matrix.trace] at ht

lemma boundedSpectrum.eigen (hp : M.PosSemidef) (hs : boundedSpectrum M b) (i : I) :
    (Fintype.card I : ℝ) * hp.isHermitian.eigenvalues i ≤ 2^b := by
  let U : Matrix I I ℂ := hp.isHermitian.eigenvectorUnitary
  have he := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  have he' : Uᴴ * M * U = diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues) := he
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hx := (hs.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hU, he'] at hx
  simpa [sub_nonneg, Complex.le_def] using hx

lemma density.deficit_eq (hm : density M) :
    deficit M = ∑ i, hm.1.isHermitian.eigenvalues i *
      logb 2 ((Fintype.card I : ℝ) * hm.1.isHermitian.eigenvalues i) := by
  have := hm.nonempty
  have hx : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold deficit
  rw [entropy_eq hm.1, ← one_mul (logb _ _), ← spectrum_sum hm.1 hm.2,
    sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    by_cases h : hm.1.isHermitian.eigenvalues i = 0
    · simp [h]
    · rw [Real.logb_mul hx h]
      ring

lemma density.deficit_le (hm : density M) (hs : boundedSpectrum M b) : deficit M ≤ b := by
  have := hm.nonempty
  rw [hm.deficit_eq]
  calc
    _ ≤ ∑ i, hm.1.isHermitian.eigenvalues i * b := by
      apply sum_le_sum
      intro i _
      rcases (hm.1.eigenvalues_nonneg i).eq_or_lt with he|hl
      · simp [← he]
      refine mul_le_mul_of_nonneg_left ?_ hl.le
      exact (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by positivity) (hs.eigen hm.1 i)).trans_eq (logb_rpow (by norm_num) (by norm_num))
    _ = b := by rw [← sum_mul, spectrum_sum hm.1 hm.2, one_mul]

lemma density.deficit_nonneg (hm : density M) : 0 ≤ deficit M := by
  have := hm.nonempty
  have hd : 0 < (Fintype.card I : ℝ) := by positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [hm.deficit_eq]
  apply nonneg_of_mul_nonneg_left _ hl
  rw [sum_mul]
  calc
    (0:ℝ) = ∑ i, (hm.1.isHermitian.eigenvalues i - (Fintype.card I : ℝ)⁻¹) := by
      rw [sum_sub_distrib, spectrum_sum hm.1 hm.2, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hd.ne', sub_self]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      let p := hm.1.isHermitian.eigenvalues i
      change p - _ ≤ p * logb 2 (_ * p) * log 2
      have hp : 0 ≤ p := hm.1.eigenvalues_nonneg i
      rcases hp.eq_or_lt with he|h
      · rw [← he]; simp
      have ht := Real.log_le_sub_one_of_pos
        (by positivity : 0 < ((Fintype.card I : ℝ) * p)⁻¹)
      rw [log_inv] at ht
      have ha := mul_le_mul_of_nonneg_left ht hp
      rw [mul_sub, mul_inv, mul_left_comm, mul_inv_cancel₀ h.ne', mul_one] at ha
      rw [logb, mul_assoc, div_mul_cancel₀ _ hl.ne']
      linarith

end
end QuantumCDS
