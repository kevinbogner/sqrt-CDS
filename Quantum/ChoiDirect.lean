import Quantum.ChoiLift
import Quantum.ChoiOpt

/-!
# Direct sums on the message register

Compress the optimizers of each projected state to the corresponding
message subspace and add them. Their marginals sum to at most the identity.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {K I : Type} [Fintype K] [Fintype I]

def cut (P : Matrix K K ℂ) (Z : Op K) : Op K := lift P * Z * lift P

theorem cut_nonneg {P : Matrix K K ℂ} {Z : Op K} (hh : P.IsHermitian) (hz : 0 ≤ Z) :
    0 ≤ cut P Z := by
  have h := hz.posSemidef.mul_mul_conjTranspose_same (lift P)
  rw [← lift_star, hh.eq] at h
  exact h.nonneg

theorem eval_cut (P : Matrix K K ℂ) (Z W : Op K) :
    eval (cut P Z) W = eval Z (cut P W) := by
  unfold eval cut
  rw [mul_assoc (lift P * Z), mul_assoc, trace_mul_comm (lift P)]
  simp only [mul_assoc]

theorem cut_twice {P : Matrix K K ℂ} (hp : P * P = P) (Z : Op K) :
    cut P (cut P Z) = cut P Z := by
  unfold cut
  have hl := congrArg lift hp
  rw [lift_mul] at hl
  simp only [← mul_assoc,hl]
  rw [mul_assoc _ (lift P) (lift P),hl]

theorem eval_sum (Z : I → Op K) (W : Op K) :
    eval (∑ i, Z i) W = ∑ i, eval (Z i) W := by
  rw [eval, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_div]
  rfl

variable [DecidableEq K]

theorem Feasible.marginal_cut {P : Matrix K K ℂ} {W : Op K}
    (hw : Feasible W) (hh : P.IsHermitian) (hp : P * P = P) :
    marginal (cut P W) ≤ P := by
  have h := (sub_nonneg.mpr hw.2).posSemidef.mul_mul_conjTranspose_same P
  rw [hh.eq, mul_sub, mul_one, sub_mul, hp] at h
  rw [cut, marginal_mul_lift, marginal_lift_mul]
  exact h

theorem opt_sum_cut (Z : Op K) (hz : 0 ≤ Z) (P : I → Matrix K K ℂ)
    (hh : ∀ i, (P i).IsHermitian) (hp : ∀ i, P i * P i = P i) (hs : (∑ i, P i) ≤ 1) :
    opt (∑ i, cut (P i) Z) = ∑ i, opt (cut (P i) Z) := by
  apply le_antisymm
  · apply opt_le
    intro W hw
    rw [eval_sum]
    exact sum_le_sum fun _ _ => eval_le_opt _ hw
  choose W hw he _ using fun i => optimal_exists (cut (P i) Z)
  let Y (i : I) := cut (P i) (W i)
  have hy (i : I) : 0 ≤ Y i := cut_nonneg (hh i) (hw i).1
  have hsum : Feasible (∑ i, Y i) := by
    refine ⟨sum_nonneg fun i _ => hy i, ?_⟩
    rw [marginal_sum]
    exact (sum_le_sum fun i _ => (hw i).marginal_cut (hh i) (hp i)).trans hs
  refine le_trans ?_ (eval_le_opt _ hsum)
  rw [eval_sum]
  refine sum_le_sum fun i _ => ?_
  have hle : Y i ≤ ∑ j, Y j := single_le_sum (f := Y) (fun j _ => hy j) (mem_univ i)
  refine le_trans (le_of_eq ?_) (eval_mono (cut_nonneg (hh i) hz) hle)
  unfold Y
  rw [← he i, ← eval_cut, cut_twice (hp i)]

end
end QuantumCDS.Choi
