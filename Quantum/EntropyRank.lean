import Quantum.Diagonal

/-!
# Entropy is bounded by the logarithm of the rank

Restrict the eigenvalue list to its nonzero entries. The diagonal
density on this support has the same entropy, so its nonnegative
deficit gives the rank bound.
-/
namespace QuantumCDS
open Matrix Real Finset
open scoped ComplexOrder

theorem entropy_le_log_rank {L : Type} [Fintype L] [DecidableEq L] {ρ : Matrix L L ℂ}
    (h : ρ.PosSemidef) (ht : ρ.trace = 1) : entropy ρ ≤ Real.logb 2 ρ.rank := by
  let p := h.isHermitian.eigenvalues
  let S := {i : L // p i ≠ 0}
  let q : S → ℝ := fun i => p i.val
  have hs (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i, f (q i) = ∑ i, f (p i) := by
    refine (sum_subtype (p := fun i => p i ≠ 0) (univ.filter (fun i => p i ≠ 0))
      (by simp) (fun i => f (p i))).symm.trans ?_
    apply sum_subset (filter_subset _ _)
    intro i _ hi
    simp at hi
    rw [hi, hf]
  have hq : Frame (Loss.D q) q :=
    ⟨⟨1,by simp, by simp, by simp⟩, fun i => h.eigenvalues_nonneg i.val,
      (hs id rfl).trans (spectrum_sum h ht)⟩
  have he : entropy (Loss.D q) = entropy ρ := by
    rw [hq.entropy, entropy_eq h]
    exact hs (fun a => a * -logb 2 a) (by simp)
  have hc : Fintype.card S ≤ ρ.rank := by
    let U : Matrix L L ℂ := h.isHermitian.eigenvectorUnitary
    have hu := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at hu
    have hd : Uᴴ * ρ * U = Loss.D p := hu
    have hr : (Loss.D p).rank ≤ ρ.rank := by
      rw [← hd]
      exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    simpa [Loss.D, rank_diagonal, S, Fintype.card_subtype] using hr
  have := hq.density.nonempty
  rw [← he]
  exact (sub_nonneg.mp hq.density.deficit_nonneg).trans
    (logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hc))

end QuantumCDS
