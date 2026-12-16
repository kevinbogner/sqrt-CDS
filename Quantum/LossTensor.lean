import Quantum.Loss

/-!
# Products, direct sums and changes of basis

These identities use the Gram matrix to identify singular values with
multiplicity. In particular a direct sum adds nuclear norms and averages
the normalized loss of equal-dimensional blocks.
-/

namespace QuantumCDS
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace Loss

lemma sums_of_charpoly {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (h : (Aᴴ * A).charpoly = (Bᴴ * B).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (singular A i) = ∑ j, f (singular B j) := by
  have he := congrArg Polynomial.roots h
  rw [(posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues,
    (posSemidef_conjTranspose_mul_self B).isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hh
  exact hh

lemma sums_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (A ⊗ₖ B) i) = ∑ i, ∑ j, f (singular A i * singular B j) := by
  let s := fun i : I × J => singular A i.1 * singular B i.2
  rw [← Fintype.sum_prod_type' (fun i j => f (singular A i * singular B j))]
  apply sum_singular_of_gram (U := V A ⊗ₖ V B) (s := s) _ (fun i => mul_nonneg (sn _ _) (sn _ _))
  · rw [← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul, gram, gram]
    simp [D, diagonal_kronecker_diagonal, s, mul_pow]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, V_star, V_star, one_kronecker_one]

lemma sums_blockDiagonal (A : J → Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ p, f (singular (blockDiagonal A) p) = ∑ j, ∑ i, f (singular (A j) i) := by
  let s := fun p : I × J => singular (A p.2) p.1
  rw [Finset.sum_comm (f := fun j i => f (singular (A j) i)),
    ← Fintype.sum_prod_type' (fun i j => f (singular (A j) i))]
  apply sum_singular_of_gram (U := blockDiagonal (fun j => V (A j))) (s := s) _ (fun p => sn _ _)
  · rw [← blockDiagonal_mul, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [gram, D]
    exact blockDiagonal_diagonal (fun j i => (↑(singular (A j) i ^ 2) : ℂ))
  · rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [V_star]
    exact blockDiagonal_one

lemma sums_reindex (e : I ≃ J) (A : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (reindex e e A) i) = ∑ j, f (singular A j) := by
  apply sums_of_charpoly
  rw [conjTranspose_reindex]
  exact (congrArg Matrix.charpoly (submatrix_mul_equiv Aᴴ A e.symm e.symm e.symm)).trans
    (charpoly_reindex e (Aᴴ * A))

end Loss

open Loss

lemma nuclear_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    nuclear (A ⊗ₖ B) = nuclear A * nuclear B := by
  simpa only [nuclear, id_eq, ← Finset.mul_sum, ← Finset.sum_mul] using sums_kronecker A B id

lemma loss_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    loss (A ⊗ₖ B) = loss A * loss B := by
  unfold loss
  rw [sums_kronecker A B Real.sqrt, div_mul_div_comm, Fintype.card_prod, Nat.cast_mul]
  simp only [Real.sqrt_mul (sn A _), ← Finset.mul_sum, ← Finset.sum_mul]

lemma nuclear_blockDiagonal (A : J → Matrix I I ℂ) :
    nuclear (blockDiagonal A) = ∑ j, nuclear (A j) :=
  sums_blockDiagonal A id

lemma loss_blockDiagonal (A : J → Matrix I I ℂ) :
    loss (blockDiagonal A) = (∑ j, loss (A j)) / Fintype.card J := by
  unfold loss
  rw [sums_blockDiagonal A Real.sqrt, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]

lemma nuclear_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    nuclear (reindex e e A) = nuclear A :=
  sums_reindex e A id

lemma loss_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    loss (reindex e e A) = loss A := by
  rw [loss, sums_reindex, ← Fintype.card_congr e, loss]

lemma singular_unitary {U V : Matrix I I ℂ} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (A : Matrix I I ℂ) : singular (U * A * V) = singular A := by
  have he : ((U * A * V)ᴴ * (U * A * V)).charpoly = (Aᴴ * A).charpoly := by
    rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, charpoly_mul_comm Vᴴ]
    simp only [mul_assoc, hv, mul_one]
    rw [← mul_assoc Uᴴ, hu, one_mul]
  have h := ((posSemidef_conjTranspose_mul_self _).isHermitian.eigenvalues_eq_eigenvalues_iff
    (posSemidef_conjTranspose_mul_self _).isHermitian).mpr he
  funext i
  exact congrArg Real.sqrt (congrFun h i)

lemma nuclear_unitary {U V : Matrix I I ℂ} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (A : Matrix I I ℂ) : nuclear (U * A * V) = nuclear A := by
  rw [nuclear, singular_unitary hu hv, nuclear]

lemma loss_unitary {U V : Matrix I I ℂ} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (A : Matrix I I ℂ) : loss (U * A * V) = loss A := by
  rw [loss, singular_unitary hu hv, loss]

end
end QuantumCDS
