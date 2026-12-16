import Quantum.FlatChoose
import Quantum.FlatNorm
import Quantum.LossBasic

/-!
# Rank and spectrum of the local-frame table

The common index and its conjugate realize the horizontal rank exactly.
Together with the two copied-row bounds, this gives a prepared table
with cost the logarithm of the common dimension.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


omit [Fintype U] [Fintype V] in
theorem frame_rank (f : Word n → Frame I Q U X) (g : Word n → Frame I Unit V Y) :
    HasRank (fun x y => present (join (f x) (g y))) (Fintype.card I ^ 2) := by
  refine Output.from_index
    (fun x i j (p q : I) => ∑ a, f x p i.1 i.2 a * star (f x q j.1 j.2 a))
    (fun y k l p q => ∑ b, g y p () k b * star (g y q () l b)) ?_
  intro x y i j k l
  simp only [present, Matrix.sum_apply, Output.gram, Matrix.vecMulVec_apply, Pi.star_apply,
    Output.unpack, join, star_sum, star_mul, Fintype.sum_prod_type, sum_mul, mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem scale_le (n : ℕ) {d C : ℝ} (_hd : 1 ≤ d) (hc : 1 ≤ C) :
    (2+2*C)*(1+Real.logb 2 d) ≤ (2+2*C)*budget n (Real.logb 2 d) := by
  have hn : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) (by linarith)

theorem spectrum_cost {d a b C : ℝ} (n : ℕ) (hd : 1 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (hc : 1 ≤ C) :
    4 * d^2 * a * b * ((2:ℝ)^(C*(1+Real.logb 2 d)) / a) *
      ((2:ℝ)^(C*(1+Real.logb 2 d)) / b) ≤ (2:ℝ)^((2+2*C)*budget n (Real.logb 2 d)) := by
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (scale_le n hd hc))
  rw [show (2+2*C)*(1+Real.logb 2 d) = 1+1 + Real.logb 2 d + Real.logb 2 d +
      C*(1+Real.logb 2 d) + C*(1+Real.logb 2 d) by ring]
  have hd' : 0 < d := by linarith
  simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hd']
  field_simp
  ring

theorem rank_cost {d C ξ : ℝ} (n : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ C)
    (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Real.logb 2 (1 + d^2) ≤ (2+2*C)*(budget n (Real.logb 2 d) + Real.logb 2 (1/ξ)) := by
  have hd' : 0 < d := by linarith
  have hx : 0 ≤ Real.logb 2 (1/ξ) := Real.logb_nonneg (by norm_num)
    ((le_div_iff₀ hξ).mpr (by linarith))
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hd
  calc
    _ ≤ Real.logb 2 (2*d^2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    _ = 1 + 2 * Real.logb 2 d := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      norm_num
    _ ≤ (2+2*C)*(1+Real.logb 2 d) := by nlinarith
    _ ≤ _ := (scale_le n hd hc).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by linarith))

theorem prepare [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    {C : ℝ} (hc : 1 ≤ C) (hi : 1 ≤ Fintype.card I) (f : Word n → Frame I Q U X)
    (g : Word n → Frame I Unit V Y)
    (hf : ∀ x, Bound (f x) ((2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card U))
    (hg : ∀ y, Bound (g y) ((2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card V))
    (hm : ∀ x y, mass (join (f x) (g y)) = 1) :
    Prepared (fun x y => present (join (f x) (g y))) (2+2*C)
      (budget n (Real.logb 2 (Fintype.card I))) := by
  have hd : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hi
  constructor
  · intro x y
    exact ⟨present_density _ (hm x y),
      present_bounded (a := (2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card U)
        (b := (2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / Fintype.card V)
        (by positivity) (by positivity) (hf x) (hg y)
        (spectrum_cost n hd (by positivity) (by positivity) hc)⟩
  · intro ξ hξ hξ'
    refine ⟨_,_,frame_rank f g,?_,?_⟩
    · rw [Nat.cast_pow]
      exact rank_cost n hd hc hξ hξ'
    · intro x y
      rw [sub_self, show nuclear (0 : Matrix ((Q × U) × V) ((Q × U) × V) ℂ) = 0 by
        simpa using nuclear_smul 0 (0 : Matrix ((Q × U) × V) ((Q × U) × V) ℂ)]
      exact hξ.le

end
end QuantumCDS.Flat
