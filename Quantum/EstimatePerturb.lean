import Quantum.EstimateBounds
import Quantum.Blocks

/-! # Substituting low-rank approximants and averaging the resulting losses -/
namespace QuantumCDS
open Real Matrix Finset
open scoped BigOperators
noncomputable section

variable {A B K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n m : ℕ}

namespace Estimate

lemma nuclear_change (W : Family A B m) (P R : Mat A B) :
    nuclear (Z W P - Z W R) ≤ m * nuclear (R-P) := by
  have he : Z W P - Z W R = ∑ j, mix W j (R-P) := by
    change ((m:ℂ) • 1 - ∑ j, mix W j P) - ((m:ℂ) • 1 - ∑ j, mix W j R) = _
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h := mix_add W j (R-P) P
    rw [sub_add_cancel] at h
    exact sub_eq_of_eq_add h
  rw [he]
  refine (nuclear_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun j => fun _ => nuclear_mix W j (R-P))

lemma perturb (W : Family A B m) {P R : Mat A B} (hd : density P)
    (he : nuclear (P-R) ≤ 1/(4*(m:ℝ))) :
    loss (Z W (scale R) - (deficit P : ℂ) • 1) ≤ 1 + loss (error W P) := by
  have := hd.nonempty
  have hD : 0 < (Fintype.card (A × B) : ℝ) := by positivity
  have hl : loss (Z W (scale R) - Z W (scale P)) ≤ 1 := by
    apply (loss_le_sqrt_nuclear_div _).trans
    rw [sqrt_le_iff,div_le_iff₀ hD,one_pow,one_mul]
    refine ⟨zero_le_one,(nuclear_change W _ _).trans ?_⟩
    rw [scale,scale,← smul_sub,nuclear_smul,Complex.norm_natCast, mul_left_comm]
    have hm : (m:ℝ) * nuclear (P-R) ≤ 1 := by
      by_cases h : m = 0
      · simp [h]
      · linarith [(le_div_iff₀ (by positivity : 0 < 4*(m:ℝ))).mp he]
    exact mul_le_of_le_one_right hD.le hm
  rw [← sub_add_sub_cancel _ (Z W (scale P))]
  exact (loss_add_le _ _).trans (add_le_add_left hl _)

end Estimate

variable [Fintype K] [DecidableEq K]

lemma loss_stack (M : K → Table n A B) (x y : Word n) (a : ℂ) :
    loss (stack M x y - a • 1) = 𝔼 k, loss (M k x y - a • 1) := by
  let e := Equiv.prodAssoc A B K
  let T (k : K) := M k x y
  have he : stack M x y - a • 1 =
      reindex e e (blockDiagonal (T - a • (1 : K → Matrix (A × B) (A × B) ℂ))) := by
    rw [blockDiagonal_sub,blockDiagonal_smul,blockDiagonal_one]
    change _ = reindexLinearEquiv ℂ ℂ e e (blockDiagonal T - a • 1)
    rw [map_sub,map_smul,reindexLinearEquiv_one]
    rfl
  rw [he,loss_reindex,loss_blockDiagonal,Fintype.expect_eq_sum_div_card]
  rfl

end
end QuantumCDS
