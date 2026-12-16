import Quantum.CycleEdges

/-!
# Relative bounds and trace of a cycle

Each vertex appears at two endpoints, so the sum of the edge bounds
gives the claimed relative bound after division by two.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset Edge
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K]

omit [Fintype K] in
lemma cycle_diagonal (n : ℕ) (Z : Op K) :
    (∑ i : Fin n, put i i (marginal Z)) = base n Z := by
  ext x y
  simp only [Matrix.sum_apply, put, sum_ite_eq, mem_univ, ite_true, base]
  simp [eq_comm]

theorem cycle_base (n : ℕ) (Z : Op K) (hZ : 0 ≤ Z) : 0 ≤ base n Z := by
  rw [← cycle_diagonal]
  exact sum_nonneg fun i _ => put_nonneg i (marginal_nonneg hZ)

variable {n : ℕ} [NeZero n]

omit [Fintype K] in
lemma cycle_forward (w : Fin n → Symbol) (Z : Op K) :
    (∑ i, put i (i+1) (piece Z (w i))) = forward w Z := by
  ext x y
  simp only [Matrix.sum_apply, put, sum_ite_eq, mem_univ, ite_true, forward]
  simp [eq_comm]

omit [Fintype K] in
lemma cycle_backward (w : Fin n → Symbol) (Z : Op K) :
    (∑ i, put (i+1) i (piece Z (flip (w i)))) = backward w Z := by
  ext x y
  simp only [Matrix.sum_apply, put, backward]
  rw [sum_eq_single y.1]
  · simp [eq_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

lemma cycle_plus (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) (Z : Op K) (hZ : 0 ≤ Z) :
    0 ≤ base n Z + direction w z Z := by
  have hh : (∑ i : Fin n, put (i+1) (i+1) (marginal Z)) = base n Z :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => put i i (marginal Z))).trans (cycle_diagonal _ _)
  have he := sum_nonneg (s := univ) (fun i _ => Edge.single i (i+1) z hz hZ (w i))
  simp only [sum_add_distrib, ← Finset.smul_sum, hh, cycle_diagonal, cycle_forward, cycle_backward] at he
  have ha := (he.posSemidef.smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg
  rw [smul_add, ← two_smul ℝ, smul_smul, show (1/2:ℝ) * 2 = 1 by norm_num, one_smul] at ha
  exact ha

theorem cycle_relative (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) (Z : Op K) (hZ : 0 ≤ Z) :
    0 ≤ base n Z + direction w z Z ∧ 0 ≤ base n Z - direction w z Z := by
  refine ⟨cycle_plus w z hz Z hZ, ?_⟩
  simpa only [direction, star_neg, neg_smul, ← neg_add, smul_neg, sub_eq_add_neg] using
    cycle_plus w (-z) (by rwa [norm_neg]) Z hZ

theorem cycle_trace (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (Z : Op K) :
    (direction w z Z).trace = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h (i : Fin n) : i + 1 ≠ i := by simp; omega
  simp [trace, direction, forward, backward, h]

end
end QuantumCDS.Uniform
