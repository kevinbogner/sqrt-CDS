import Quantum.Operator

/-!
# Spectral identities for the normalized mean square root of singular values

We use an arbitrary orthonormal basis that diagonalizes the Gram matrix.
The characteristic polynomial identifies the singular values as a multiset,
so later factorizations do not need to order them.
-/

namespace QuantumCDS
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

def D (s : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (s i : ℂ))

lemma D_mul (s t : I → ℝ) : D s * D t = D (fun i => s i * t i) := by
  simp [D, diagonal_mul_diagonal]

omit [Fintype I] in
lemma D_add (s t : I → ℝ) : D s + D t = D (fun i => s i + t i) := by
  simp [D, diagonal_add]

omit [Fintype I] in
lemma D_star (s : I → ℝ) : (D s)ᴴ = D s := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Ne.symm]

def V (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

lemma V_star (M : Matrix I I ℂ) : V M * (V M)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

lemma star_V (M : Matrix I I ℂ) : (V M)ᴴ * V M = 1 :=
  Unitary.coe_star_mul_self _

lemma sn (M : Matrix I I ℂ) (i : I) : 0 ≤ singular M i :=
  Real.sqrt_nonneg _

lemma gram (M : Matrix I I ℂ) :
    (M * V M)ᴴ * (M * V M) = D (fun i => singular M i ^ 2) := by
  let h := posSemidef_conjTranspose_mul_self M
  have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc (V M)ᴴ, show V M =
    (h.isHermitian.eigenvectorUnitary : Matrix I I ℂ) from rfl, he]
  unfold D
  congr 1
  funext i
  simp only [singular, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  rfl

lemma sum_singular_of_gram {M U : Matrix I I ℂ} {s : I → ℝ}
    (hu : U * Uᴴ = 1) (hs : ∀ i, 0 ≤ s i)
    (h : (M * U)ᴴ * (M * U) = D (fun i => s i ^ 2)) (f : ℝ → ℝ) :
    ∑ i, f (singular M i) = ∑ i, f (s i) := by
  have hc : (Mᴴ * M).charpoly = (D (fun i => s i ^ 2)).charpoly := by
    rw [← h, conjTranspose_mul, mul_assoc, charpoly_mul_comm Uᴴ, mul_assoc, mul_assoc, hu, mul_one]
  have hr := (posSemidef_conjTranspose_mul_self M).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, D, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) hr.symm
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq (hs _)] at hh
    exact hh
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

lemma sum_singular_smul (c : ℂ) (M : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (c • M) i) = ∑ i, f (‖c‖ * singular M i) := by
  apply sum_singular_of_gram (V_star M) (fun i => mul_nonneg (norm_nonneg c) (sn M i))
  have hc : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [smul_mul_assoc, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hc, gram]
  ext i j
  by_cases h : i = j <;> simp [D, h, mul_pow]

end Loss

open Loss

lemma nuclear_nonneg (M : Matrix I I ℂ) : 0 ≤ nuclear M :=
  Finset.sum_nonneg fun i _ => sn M i

lemma loss_nonneg (M : Matrix I I ℂ) : 0 ≤ loss M :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)

lemma nuclear_smul (c : ℂ) (M : Matrix I I ℂ) : nuclear (c • M) = ‖c‖ * nuclear M := by
  simpa only [nuclear, Finset.mul_sum, id_eq] using sum_singular_smul c M id

lemma loss_smul (c : ℂ) (M : Matrix I I ℂ) : loss (c • M) = Real.sqrt ‖c‖ * loss M := by
  unfold loss
  rw [sum_singular_smul c M Real.sqrt, ← mul_div_assoc, Finset.mul_sum]
  simp only [Real.sqrt_mul (norm_nonneg c)]

lemma loss_one [Nonempty I] : loss (1 : Matrix I I ℂ) = 1 := by
  unfold loss
  rw [sum_singular_of_gram (U := 1) (s := fun _ => 1) (by simp)
    (fun _ => zero_le_one) (by simp [D]) Real.sqrt]
  simp [Fintype.card_ne_zero]

lemma loss_le_sqrt_nuclear_div (M : Matrix I I ℂ) :
    loss M ≤ Real.sqrt (nuclear M / Fintype.card I) := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [loss, nuclear]
  | inr h =>
    have hd : (0 : ℝ) < Fintype.card I := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (singular M i)) (fun _ => (1 : ℝ))
    apply Real.le_sqrt_of_sq_le
    rw [loss, div_pow, sq (Fintype.card I : ℝ), div_le_div_iff₀ (by positivity) hd, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd.le
    simpa [nuclear, Real.sq_sqrt (sn M _)] using hcs

end
end QuantumCDS
