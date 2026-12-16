import Mathlib

/-!
# Bell projections on a common reference qubit

For unnormalized amplitudes, the two squared Bell projections sum to at most
three halves of the total mass. The proof uses the shared diagonal entries
of the two contractions and works separately for each environment index.
-/

namespace QuantumCDS

private theorem shared_diagonal (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 3 / 2 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - 2 * ‖y‖)]

/-- The projections onto Bell states of the reference with Alice and Bob. -/
theorem bell_monogamy (v : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ b, ‖∑ s, v s s b‖ ^ 2) / 2 + (∑ a, ‖∑ s, v s a s‖ ^ 2) / 2 ≤
      3 / 2 * ∑ s, ∑ a, ∑ b, ‖v s a b‖ ^ 2 := by
  simp only [Fin.sum_univ_two]
  rw [add_comm (v 0 0 1), add_comm (v 0 1 0)]
  linarith only [shared_diagonal (v 0 0 0) (v 1 1 0),
    shared_diagonal (v 0 0 0) (v 1 0 1), shared_diagonal (v 1 1 1) (v 0 0 1),
    shared_diagonal (v 1 1 1) (v 0 1 0), sq_nonneg ‖v 0 1 1‖, sq_nonneg ‖v 1 0 0‖]

/-- A single Bell projection cannot increase the squared norm. -/
theorem bell_le_one (v : Fin 2 → Fin 2 → ℂ) :
    ‖∑ s, v s s‖ ^ 2 / 2 ≤ ∑ s, ∑ a, ‖v s a‖^2 := by
  simp only [Fin.sum_univ_two]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v 0 0) (v 1 1)) 2
  nlinarith only [h, sq_nonneg (‖v 0 0‖ - ‖v 1 1‖), sq_nonneg ‖v 0 1‖, sq_nonneg ‖v 1 0‖]

end QuantumCDS
