import Quantum.Operator
import Quantum.Spectrum

/-!
# Entrywise precision and spectral size

The sum of squared singular values is the sum of squared entry norms.
Cauchy–Schwarz turns an entrywise error into a trace norm error. The
identity dominates every density matrix, independent of the prior.
-/
namespace QuantumCDS
open Finset Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem singular_sum_sq (M : Matrix I I ℂ) :
    (∑ i, singular M i ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hp := posSemidef_conjTranspose_mul_self M
  have he (i : I) : singular M i ^ 2 = hp.isHermitian.eigenvalues i :=
    Real.sq_sqrt (hp.eigenvalues_nonneg i)
  apply Complex.ofReal_injective
  simp only [he, Complex.ofReal_sum]
  have ht := hp.isHermitian.trace_eq_sum_eigenvalues
  refine Eq.trans ht.symm ?_
  unfold Matrix.trace
  rw [sum_comm (f := fun i j => ((‖M i j‖ ^ 2 : ℝ) : ℂ))]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem nuclear_sq_le (M : Matrix I I ℂ) :
    nuclear M ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (singular M)
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, singular_sum_sq,
    nuclear] using h

theorem nuclear_of_entrywise {a : ℝ} (ha : 0 ≤ a) (h : ∀ i j, ‖M i j‖ ≤ a) :
    nuclear M ≤ (Fintype.card I : ℝ)^2 * a := by
  have hh : (∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ (Fintype.card I : ℝ)^2 * a^2 := by
    calc
      _ ≤ ∑ _ : I, ∑ _ : I, a^2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = _ := by simp; ring
  have hsing (i : I) : singular M i ≤ (Fintype.card I : ℝ) * a := by
    rw [← singular_sum_sq] at hh
    have hs := (single_le_sum (f := fun j => singular M j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hh
    rw [← mul_pow] at hs
    exact le_of_sq_le_sq hs (by positivity)
  calc
    _ ≤ ∑ _ : I, (Fintype.card I : ℝ) * a := sum_le_sum fun i _ => hsing i
    _ = _ := by simp; ring

theorem one_sub_density (h : density M) : (1 - M).PosSemidef := by
  rcases h with ⟨hp, ht⟩
  let D := diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues : I → ℂ)
  have hd : (1 - D).PosSemidef := by
    unfold D
    rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    change (↑(hp.isHermitian.eigenvalues i) : ℂ) ≤ 1
    simpa [Complex.le_def] using (spectrum_mem hp ht i).2
  have hh := hd.mul_mul_conjTranspose_same
    (hp.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  rw [← Matrix.star_eq_conjTranspose, mul_sub, sub_mul, mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self] at hh
  conv => arg 1; rhs; rw [hp.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact hh

theorem density_bounded {b : ℝ} (h : density M) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    boundedSpectrum M b := by
  have hs : (0:ℂ) ≤ (↑((2:ℝ)^b) : ℂ) - (Fintype.card I : ℂ) := by
    rw [sub_nonneg]
    exact_mod_cast hb
  have ht := (PosSemidef.one (n := I) (R := ℂ)).smul hs
  have hh := (one_sub_density h).smul (by positivity : 0 ≤ (Fintype.card I : ℂ))
  have hsum := ht.add hh
  rw [sub_smul, smul_sub, sub_add_sub_cancel] at hsum
  exact hsum

end QuantumCDS
