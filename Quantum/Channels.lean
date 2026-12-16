import Quantum.Choi

/-!
# Isometric realization of a channel

Take a Gram factor of the Choi matrix and conjugate its rows to get
Kraus amplitudes in the output-input convention. The identity partial
trace gives orthonormal columns after reshaping.
-/
namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder MatrixOrder

theorem isometry_of_choi {I O : Type} [Fintype I] [Fintype O] [DecidableEq I]
    {J : Matrix (O × I) (O × I) ℂ} (h : J.PosSemidef)
    (ht : ∀ i j, ∑ o, J (o,i) (o,j) = if i = j then 1 else 0) :
    ∃ (E : Type) (_ : Fintype E) (a : Iso I (O × E)), ∀ z z' : O × I,
      J z z' = ∑ e, a.amp (z.1,e) z.2 * star (a.amp (z'.1,e) z'.2) := by
  obtain ⟨H, rfl⟩ := Choi.factor h.nonneg
  let A : Matrix (O × (O × I)) I ℂ := fun t i => star (H t.2 (t.1,i))
  have hg : Aᴴ * A = 1 := by
    ext i j
    rw [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Eq.trans ?_ ((ht j i).trans (by by_cases hij : i = j <;> simp [hij,Ne.symm]))
    simp only [Matrix.mul_apply,conjTranspose_apply]
    simp only [A,star_star]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨O × I,inferInstance,⟨A,(Choi.gram_iff A).mpr hg⟩,?_⟩
  intro z z'
  rw [Matrix.mul_apply]
  simp only [A,conjTranspose_apply,star_star]

end QuantumCDS
