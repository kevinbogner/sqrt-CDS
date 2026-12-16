import Quantum.ScaleLower

/-!
# Feasibility and total squared size of the comparison decoders

At one scale the decoder marginal lies below the square of the normalized
state marginal. This bounds the Hilbert–Schmidt cost by twice the scalar
mass, which is integrable independently of the dimension.
-/
namespace QuantumCDS.Uniform.Scale
noncomputable section
open Matrix Choi Filter Finset Loss
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z W : Op K} {P : Mat K}

theorem wrap_sq_le (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) : (wrap P P u)^2 ≤ 1 := by
  let h := hp.posSemidef.isHermitian
  let d (i : K) := (h.eigenvalues i / (h.eigenvalues i+u))^2
  have he (i : K) : d i ≤ 1 := by
    have hi : 0 ≤ h.eigenvalues i := hp.posSemidef.eigenvalues_nonneg _
    apply pow_le_one₀ (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hn := diag_nn h (fun i => 1-d i) (fun i => sub_nonneg.mpr (he i))
  rw [diag_wrap hp hu,diag_pow]
  change diagOf h d ≤ 1
  apply le_trans (le_add_of_nonneg_right hn)
  rw [diag_add]
  simpa only [add_sub_cancel] using (diag_one h).le

theorem witness_estimate (hz : 0 ≤ Z) (hw : Feasible W) {u : ℝ} (hu : 0 < u) :
    Feasible (witness Z W u) ∧ ((witness Z W u)ᴴ * witness Z W u).trace.re ≤
      2 * squareMass (marginal Z) u := by
  let R := wrap (marginal Z) (marginal Z) u
  let U := witness Z W u
  have hR : R.IsHermitian := (wrap_range (marginal_nonneg hz) hu).1.posSemidef.isHermitian
  have hm : marginal U ≤ R^2 := by
    have h := (sub_nonneg.mpr hw.2).posSemidef.mul_mul_conjTranspose_same R
    rw [hR.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
    change marginal (lift R * W * lift R) ≤ _
    rw [marginal_mul_lift,marginal_lift_mul,pow_two]
    exact h
  have hf : Feasible U := ⟨cut_nonneg hR hw.1, hm.trans (wrap_sq_le (marginal_nonneg hz) hu)⟩
  have ht := (Complex.le_def.mp (sub_nonneg.mpr hm).posSemidef.trace_nonneg).1
  rw [Complex.zero_re, trace_sub, trace_marginal, Complex.sub_re,sub_nonneg] at ht
  refine ⟨hf, ?_⟩
  rw [hf.1.posSemidef.isHermitian.eq]
  exact (pair_trace_bound hf.1 hf.le_two).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem witness_cont (hz : 0 ≤ Z) (W : Op K) : ContinuousOn (witness Z W) (Set.Ioi 0) := by
  have h := lift_continuous.comp_continuousOn
    (wrap_cont (marginal_nonneg hz).posSemidef.isHermitian (marginal Z))
  exact (h.mul (continuousOn_const (c := W))).mul h

theorem eval_scaled_good (hz : 0 ≤ Z) (W : Op K) (q : Polynomial ℝ) (r : ℝ) :
    Good (fun u => eval (scaled q r Z u) (witness Z W u)) :=
  (trace_good ((scaled_cont hz q r).mul (witness_cont hz W))).div_const _

omit [Fintype K] [DecidableEq K] in
theorem block_cont (s t : Q) : Continuous (fun X : Op K => block X s t) := by
  apply continuous_matrix
  intro i j
  simp only [block,submatrix_apply]
  fun_prop

theorem word_cont (w : List Letter) : Continuous (fun X : Op K => word X w) := by
  induction w with
  | nil => simpa [word] using (continuous_const (X := Op K) (y := (1 : Mat K)))
  | cons a w ih =>
    simp only [word,List.map_cons,List.prod_cons]
    exact (block_cont _ _).mul ih

theorem poly_good (hz : 0 ≤ Z) (q : Polynomial ℝ) (r : ℝ) (p : TracePolynomial) :
    Good (fun u => p.apply (scaled q r Z u)) :=
  continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (trace_good ((word_cont (p.words i)).comp_continuousOn
      (scaled_cont hz q r)))

end
end QuantumCDS.Uniform.Scale
