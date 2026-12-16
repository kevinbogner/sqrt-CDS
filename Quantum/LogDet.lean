import Quantum.Radial

/-!
# Entropy differences as log determinant integrals

The two scalar boundary terms of the primitive depend only on the
dimension and the trace. Subtracting them allows singular density
matrices without any extension at zero of the matrix logarithm.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable [DecidableEq K] {P B' : Mat K}

def logDet (M : Mat K) : ℝ := Real.log ‖M.det‖

def shifted (P : Mat K) (u : ℝ) : ℝ := logDet (P + u • (1 : Mat K))

theorem logDet_diag (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 < f i) :
    logDet (diagOf h f) = ∑ i, Real.log (f i) := by
  rw [logDet, diag_det, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (prod_pos (fun i _ => hf i)), Real.log_prod (fun i _ => (hf i).ne')]

theorem shifted_formula (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    shifted P u = ∑ i, Real.log (h.posSemidef.isHermitian.eigenvalues i + u) := by
  rw [shifted, diag_shift h.posSemidef.isHermitian, logDet_diag]
  exact fun i => add_pos_of_nonneg_of_pos (h.posSemidef.eigenvalues_nonneg i) hu

theorem shifted_good (h : 0 ≤ P) : Good (shifted P) := by
  exact (continuousOn_finsetSum univ fun i _ =>
    shift_log_good (h.posSemidef.eigenvalues_nonneg i)).congr (fun _ hu => shifted_formula h hu)

theorem shifted_limit (h : 0 ≤ P) : Tendsto (fun T => avg (shifted P) T -
    Fintype.card K * ((T+1)*Real.log (T+1) - (T+1)) - P.trace.re * (1+Real.log (T+1)))
    atTop (𝓝 (Real.log 2 * entropy P)) := by
  have he : Real.log 2 * entropy P =
      ∑ i, -(h.posSemidef.isHermitian.eigenvalues i *
        Real.log (h.posSemidef.isHermitian.eigenvalues i)) := by
    rw [entropy, dite_eq_left h.posSemidef.isHermitian, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [Real.logb]
    field_simp
  rw [he,trace_sum_eigs h.posSemidef.isHermitian]
  refine (tendsto_finsetSum univ (fun i _ =>
    avg_log_limit (h.posSemidef.eigenvalues_nonneg i))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hl := avg_eq hT (fun _ hu => shifted_formula h hu)
  rw [avg_sum univ hT (fun i => shift_log_good (h.posSemidef.eigenvalues_nonneg i))] at hl
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, hl]
  ring

theorem entropy_limit (h : 0 ≤ P) (hb : 0 ≤ B') (ht : P.trace = B'.trace) :
    Tendsto (avg (fun u => shifted P u - shifted B' u)) atTop
      (𝓝 (Real.log 2 * (deficit B' - deficit P))) := by
  rw [deficit, deficit, show Real.logb 2 (Fintype.card K) - entropy B' -
    (Real.logb 2 (Fintype.card K) - entropy P) = entropy P - entropy B' by ring, mul_sub]
  refine ((shifted_limit h).sub (shifted_limit hb)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [avg_sub hT (shifted_good h) (shifted_good hb), ht]
  ring

theorem det_ne_of_shift (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) : (P + u • (1 : Mat K)).det ≠ 0 := by
  rw [diag_shift h.posSemidef.isHermitian, diag_det]
  exact_mod_cast (prod_pos (s := univ) (fun i _ =>
    add_pos_of_nonneg_of_pos (h.posSemidef.eigenvalues_nonneg i) hu)).ne'

theorem logDet_ratio (h : 0 ≤ P) (hb : 0 ≤ B') {u : ℝ} (hu : 0 < u)
    (R : Mat K) (hr : R * (P + u • (1 : Mat K)) * R = 1) :
    shifted P u - shifted B' u = -logDet (R * (B' + u • (1 : Mat K)) * R) := by
  have he : R.det * (P + u • (1 : Mat K)).det * R.det = 1 := by
    rw [← det_mul, ← det_mul, hr, det_one]
  have hr' : R.det ≠ 0 := by
    intro hz
    simp [hz] at he
  have hP := det_ne_of_shift h hu
  have hB := det_ne_of_shift hb hu
  have he' := congrArg (fun z : ℂ => Real.log ‖z‖) he
  simp only [shifted, logDet, det_mul, norm_mul, norm_one, Real.log_one, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hP)) (norm_ne_zero_iff.mpr hr'),
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hB))
      (norm_ne_zero_iff.mpr hr'), Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hP),
    Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hB)] at he' ⊢
  linarith

end
end QuantumCDS.Uniform
