import Quantum.Inputs

/-! Pointwise bounds within an input class also hold for its mean. -/
namespace QuantumCDS
open Finset

variable {n : ℕ}

theorem classMean_lower (hn : 1 ≤ n) {b : Bool} {c : ℝ} {f : Word n → Word n → ℝ}
    (h : ∀ x y, ip x y = b → c ≤ f x y) : c ≤ classMean b f := by
  rw [classMean_eq, le_div_iff₀ (size_pos hn b)]
  unfold size total
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : ip x y = b <;> simp [hxy, h]

theorem classMean_upper (hn : 1 ≤ n) {b : Bool} {c : ℝ} {f : Word n → Word n → ℝ}
    (h : ∀ x y, ip x y = b → f x y ≤ c) : classMean b f ≤ c := by
  rw [classMean_eq, div_le_iff₀ (size_pos hn b)]
  unfold size total
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : ip x y = b <;> simp [hxy, h]

end QuantumCDS
