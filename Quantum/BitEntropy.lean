import Quantum.Spectrum

/-!
# Entropy of a shared selector

Appending one half of a Bell pair to each local register duplicates
every marginal eigenvalue with half its old weight. We compute the new
entropy by diagonalizing each of the two identical blocks.
-/
namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder
noncomputable section

namespace Selector

variable {I : Type} [Fintype I]

def duplicate (ρ : Matrix I I ℂ) : Matrix (I × Q) (I × Q) ℂ :=
  blockDiagonal fun _ : Q => (2 : ℂ)⁻¹ • ρ

variable [DecidableEq I] {ρ : Matrix I I ℂ}

/-- Sum a function over the eigenvalues using a supplied characteristic
polynomial. This avoids choosing an ordering of the repeated eigenvalues. -/
private theorem spectral_sum (h : ρ.IsHermitian) (a : I → ℝ)
    (hc : ρ.charpoly = (diagonal (fun i => (a i : ℂ))).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (h.eigenvalues i) = ∑ i, f (a i) := by
  have hr := h.roots_charpoly_eq_eigenvalues
  rw [hc, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hr
    simp only [Multiset.bind_singleton, Multiset.map_map] at hh
    exact hh.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem charpoly_duplicate (h : ρ.IsHermitian) :
    (duplicate ρ).charpoly =
    (diagonal (fun i : I × Q => ((h.eigenvalues i.1 / 2 : ℝ) : ℂ))).charpoly := by
  let W : Matrix I I ℂ := h.eigenvectorUnitary
  let d : I → ℂ := fun i => ((h.eigenvalues i / 2 : ℝ) : ℂ)
  have he : (2 : ℂ)⁻¹ • ρ = W * diagonal d * star W := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hd : (2 : ℂ)⁻¹ • diagonal (RCLike.ofReal ∘ h.eigenvalues) = diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [d, div_eq_mul_inv, mul_comm]
      · simp [hij]
    rw [hd]
  let B := blockDiagonal fun _ : Q => W
  let D := blockDiagonal fun _ : Q => diagonal d
  have hu : star B * B = 1 := by
    unfold B
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have hw : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simp only [hw]
    exact blockDiagonal_one
  have hm : duplicate ρ = B * D * star B := by
    unfold duplicate B D
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_mul, he]
    rfl
  rw [hm, charpoly_mul_comm, ← mul_assoc, hu, one_mul]
  unfold D
  rw [blockDiagonal_diagonal]

private theorem term (t : ℝ) :
    -(t/2 * Real.logb 2 (t/2)) + -(t/2 * Real.logb 2 (t/2)) =
    -(t * Real.logb 2 t) + t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.logb_div ht (by norm_num), Real.logb_self_eq_one (by norm_num)]
  ring

theorem entropy_duplicate (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    entropy (duplicate ρ) = entropy ρ + 1 := by
  have hh : (duplicate ρ).IsHermitian := by
    have hh' : ((2 : ℂ)⁻¹ • ρ).IsHermitian :=
      hp.isHermitian.smul (by simp [IsSelfAdjoint])
    unfold IsHermitian duplicate
    rw [blockDiagonal_conjTranspose, hh'.eq]
  rw [entropy, dite_eq_left hh, entropy, dite_eq_left hp.isHermitian]
  rw [spectral_sum hh (fun i : I × Q => hp.isHermitian.eigenvalues i.1 / 2)
    (charpoly_duplicate hp.isHermitian) (fun t => -(t * Real.logb 2 t)), Fintype.sum_prod_type]
  simp only [Q, Fin.sum_univ_two, term, sum_add_distrib, spectrum_sum hp ht]

end Selector
end
end QuantumCDS
