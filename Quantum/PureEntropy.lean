import Quantum.Singleton
import Quantum.Spectrum

/-! # Equality of the two entropies of a pure state -/

namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

private theorem entropy_roots {Z : Matrix L L ℂ} (h : Z.IsHermitian) (k : ℕ) :
    (((Polynomial.X^k * Z.charpoly).roots).map fun z : ℂ => -(z.re * Real.logb 2 z.re)).sum =
      entropy Z := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    Z.charpoly_monic.ne_zero), Polynomial.roots_X_pow, h.roots_charpoly_eq_eigenvalues,
    entropy, dite_eq_left h]
  simp [Multiset.nsmul_singleton]

omit [DecidableEq L] [DecidableEq R] in
theorem pure_density_entry (v : Pure L R) (i j : L × R) :
    (Source.pure v).density i j = v.amp i.1 i.2 * star (v.amp j.1 j.2) := by
  change (∑ _ : Fin 1, (1:ℂ) * v.amp i.1 i.2 * star (v.amp j.1 j.2)) = _
  simp

theorem pure_entropy_eq (v : Pure L R) :
    entropy (left (Source.pure v)) = entropy (right (Source.pure v)) := by
  let A : Matrix L R ℂ := v.amp
  have ha : left (Source.pure v) = A * Aᴴ := by
    ext i j
    rw [left, Matrix.mul_apply]
    simp only [pure_density_entry,conjTranspose_apply]
    rfl
  have hb : right (Source.pure v) = (Aᴴ * A)ᵀ := by
    ext i j
    rw [right, transpose_apply, Matrix.mul_apply]
    simp only [pure_density_entry,conjTranspose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← entropy_roots (left_psd _).isHermitian (Fintype.card R),
      ← entropy_roots (right_psd _).isHermitian (Fintype.card L),ha,hb,
      Matrix.charpoly_transpose, Matrix.charpoly_mul_comm']
end
end QuantumCDS
