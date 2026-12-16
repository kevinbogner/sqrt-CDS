import Direct.HardRank
import Quantum.ProjectionNuclear
import Quantum.ChoiLipschitz

/-! # A classical list as a recovery instance

The diagonal table has horizontal rank at most 1 + 2ml. It is an exact
recovery instance, so no approximation is needed in the rank bound.
The uniform part contributes only the bias of the inner-product sign.
-/
namespace ExplicitCDS.Direct
open Finset QuantumCDS Real
noncomputable section

namespace Diag
variable {m l n : ℕ}

def cost (n m l : ℕ) := logb 2 (1 + (m:ℝ)*l) + logb 2 ((n:ℝ)+2)

theorem scale (n m l : ℕ) : Scale n (cost n m l) := by
  have ha := logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show 1 ≤ 1 + (m:ℝ)*l from le_add_of_nonneg_right (by positivity))
  have hb := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ n+2 by simp)
  rw [logb_self_eq_one (by norm_num)] at hb
  unfold cost
  constructor <;> linarith

theorem prepared [NeZero m] [NeZero l] (P : Weights n (Fin m) (Fin l))
    (hP : Admissible P) : Prepared (table P) 1 (cost n m l) := by
  have hl : (1:ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hb : 2 * (1+(m:ℝ)*l) ≤ (2:ℝ) ^ cost n m l := by
    rw [cost, rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) (by positivity),
      rpow_logb (by norm_num) (by norm_num) (by positivity), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
  constructor
  · intro x y
    have hd := table_density P hP x y
    refine ⟨hd,density_bounded hd ?_⟩
    rw [one_mul]
    apply le_trans _ hb
    simp [Q]
    nlinarith
  · intro ξ hξ hξ'
    refine ⟨table P, _, table_rank P hP, ?_, ?_⟩
    · have hlog := logb_nonneg (by norm_num : (1:ℝ) < 2)
        ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
      rw [one_mul]
      apply le_trans _ (le_add_of_nonneg_right hlog)
      apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
      apply le_trans _ hb
      simp [Labels]
      linarith
    · intro x y
      rw [sub_self, Choi.nuclear_zero]
      exact hξ.le

theorem table_bias (P : Weights n (Fin m) (Fin l)) :
    QuantumCDS.bias (fun x y => best (table P x y)) =
      (1/side n)/4 + QuantumCDS.bias (empirical P) / 16 := by
  have hc : QuantumCDS.bias (fun _ _ : Word n => 1) = 1 / side n := by
    rw [bias_eq]
    change (QuantumCDS.size n false - QuantumCDS.size n true) / 4^n = _
    rw [size_gap, ← side_sq]
    have hs := side_pos n
    field_simp
  have h (x y : Word n) :
      (if QuantumCDS.ip x y then -best (table P x y) else best (table P x y)) =
        (if QuantumCDS.ip x y then -(1:ℝ) else 1)/4 +
        (if QuantumCDS.ip x y then -empirical P x y else empirical P x y)/16 := by
    rw [table_best]
    split <;> ring
  rw [← hc]
  simp only [QuantumCDS.bias, QuantumCDS.mean, h, sum_add_distrib, ← sum_div]
  ring

end Diag

theorem hard_list (hr : QuantumCDS.RecoveryBound) : HardList := by
  intro h hh
  obtain ⟨c,hc,m₀,H⟩ := hr (h/32) 1 (by positivity) le_rfl
  obtain ⟨k,hk⟩ := side_threshold (ε := h/8) (by positivity)
  refine ⟨c,hc,max k m₀,?_⟩
  intro n hn m l _ _ P hP hb
  apply H n (le_of_max_le_right hn) (Diag.cost n m l) (Diag.scale n m l)
    (Option (Fin m)) Unit (Diag.table P) (Diag.prepared P hP)
  rw [Diag.table_bias]
  have hs := (hk n (le_of_max_le_left hn)).2
  have hp := one_div_pos.mpr (side_pos n)
  rcases le_abs.mp hb with ha|ha
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

end
end ExplicitCDS.Direct
