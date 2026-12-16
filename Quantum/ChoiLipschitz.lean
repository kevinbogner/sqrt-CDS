import Quantum.ChoiExpr

/-! # Trace norm estimates for matrix expressions -/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

theorem pair_nuclear (W Z : Matrix K K ℂ) : pair W Z ≤ ‖W‖ * nuclear Z := by
  by_cases hw : W = 0
  · simp [hw,pair]
  have h : 0 < ‖W‖ := norm_pos_iff.mpr hw
  have hw' : ‖‖W‖⁻¹ • W‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']
  have hh : pair (‖W‖⁻¹ • W) Z ≤ nuclear Z := re_trace_mul_le_nuclear hw' Z
  rwa [pair_smul, inv_mul_le_iff₀ h] at hh

theorem abs_pair_nuclear (W Z : Matrix K K ℂ) : |pair W Z| ≤ ‖W‖ * nuclear Z := by
  refine abs_le.mpr ⟨neg_le.mp ?_, pair_nuclear _ _⟩
  simpa [pair] using pair_nuclear (-W) Z

theorem nuclear_mul_le (W Z : Matrix K K ℂ) : nuclear (W * Z) ≤ ‖W‖ * nuclear Z := by
  rw [← Loss.polar_nuclear, ← mul_assoc]
  refine (pair_nuclear _ _).trans (mul_le_mul_of_nonneg_right ?_ (nuclear_nonneg _))
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Loss.polar_norm _))

theorem nuclear_mul_le' (W Z : Matrix K K ℂ) : nuclear (W * Z) ≤ ‖Z‖ * nuclear W := by
  rw [← Loss.polar_nuclear, ← mul_assoc, trace_mul_cycle]
  refine (pair_nuclear _ _).trans (mul_le_mul_of_nonneg_right ?_ (nuclear_nonneg _))
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Loss.polar_norm _))

theorem nuclear_smul_real (a : ℝ) (Z : Matrix K K ℂ) : nuclear (a • Z) = |a| * nuclear Z := by
  have he : a • Z = (a:ℂ) • Z := by ext; simp [Complex.real_smul]
  rw [he, nuclear_smul, Complex.norm_real,Real.norm_eq_abs]

theorem nuclear_zero : nuclear (0 : Matrix K K ℂ) = 0 := by
  simpa using nuclear_smul (0:ℂ) (1 : Matrix K K ℂ)

namespace Expr

def lip (M : ℝ) : Expr → ℝ
  | input => 1
  | unit | gate _ _ => 0
  | add p q => lip M p + lip M q
  | mul p q => size M p * lip M q + size M q * lip M p
  | scale a p => |a| * lip M p

theorem lip_nonneg {M : ℝ} (h : 0 ≤ M) (p : Expr) : 0 ≤ lip M p := by
  induction p with
  | mul p q hp hq =>
    have := size_nonneg h p
    have := size_nonneg h q
    rw [lip]
    positivity
  | _ => simp only [lip]; positivity

theorem nuclear_run {M : ℝ} {Z Y : Op K} (hz : ‖Z‖ ≤ M) (hy : ‖Y‖ ≤ M) (p : Expr) :
    nuclear (run Z p - run Y p) ≤ lip M p * nuclear (Z-Y) := by
  have h := (norm_nonneg _).trans hz
  induction p with
  | input => simp [run,lip]
  | unit | gate _ _ => simp [run,lip,nuclear_zero]
  | add p q hp hq =>
    rw [run, run, add_sub_add_comm, lip, add_mul]
    exact (nuclear_add_le _ _).trans (add_le_add hp hq)
  | scale a p hp =>
    rw [run,run, ← smul_sub, nuclear_smul_real,lip,mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  | mul p q hp hq =>
    have he : run Z (mul p q) - run Y (mul p q) =
        run Z p * (run Z q - run Y q) + (run Z p - run Y p) * run Y q := by
      rw [run,run,mul_sub,sub_mul,sub_add_sub_cancel]
    rw [he,lip,add_mul,mul_assoc,mul_assoc]
    exact (nuclear_add_le _ _).trans (add_le_add
      ((nuclear_mul_le _ _).trans (mul_le_mul (norm_le hz _) hq (nuclear_nonneg _) (size_nonneg h _)))
      ((nuclear_mul_le' _ _).trans (mul_le_mul (norm_le hy _) hp (nuclear_nonneg _) (size_nonneg h _))))

theorem trace_bound {M : ℝ} {Z Y : Op K} (hz : ‖Z‖ ≤ M) (hy : ‖Y‖ ≤ M) (p : Expr) :
    |(run Z p).trace.re - (run Y p).trace.re| ≤ lip M p * nuclear (Z-Y) := by
  rw [← Complex.sub_re, ← trace_sub, ← pair_one, pair_comm]
  exact (abs_pair_nuclear _ _).trans
    ((mul_le_of_le_one_left (nuclear_nonneg _) one_norm).trans (nuclear_run hz hy p))

end Expr
end
end QuantumCDS.Choi
