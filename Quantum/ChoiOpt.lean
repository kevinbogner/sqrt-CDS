import Quantum.ChoiBasic
import Quantum.LossPolar

/-!
# Maximizing over the recovery operators

Compactness gives an optimizer for each input matrix. The norm bound
for feasible operators gives trace-norm stability of the optimum.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

theorem Feasible.norm_le {W : Op K} (hw : Feasible W) : ‖W‖ ≤ 2 := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap W (by norm_num) hw.1).mpr
  rw [← (one_add_one_eq_two : (1:ℝ) + 1 = 2), map_add, map_one, one_add_one_eq_two]
  exact hw.le_two

theorem feasible_compact : IsCompact {W : Op K | Feasible W} := by
  have h : Continuous (marginal (K := K)) := by
    apply continuous_matrix
    intro i j
    simp only [marginal_apply]
    fun_prop
  have hc : IsClosed {W : Op K | Feasible W} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le h continuous_const)
  refine (isCompact_closedBall (0 : Op K) 2).of_isClosed_subset hc ?_
  intro W hw
  simpa using Feasible.norm_le hw

omit [DecidableEq K] in
theorem eval_continuous (Z : Op K) : Continuous (eval Z) := by
  unfold eval Matrix.trace
  simp only [diag_apply, Matrix.mul_apply]
  fun_prop

theorem optimal_exists (Z : Op K) :
    ∃ W, Feasible W ∧ eval Z W = opt Z ∧ ∀ Y, Feasible Y → eval Z Y ≤ eval Z W := by
  obtain ⟨W,hw,hmax⟩ := feasible_compact.exists_isMaxOn ⟨0,feasible_zero⟩
    (eval_continuous Z).continuousOn
  have hmax' : ∀ Y, Feasible Y → eval Z Y ≤ eval Z W := fun _ h => hmax h
  refine ⟨W,hw,?_,hmax'⟩
  have hu : ∀ r ∈ eval Z '' {Y | Feasible Y}, r ≤ eval Z W := by
    rintro _ ⟨Y,hY,rfl⟩
    exact hmax' Y hY
  exact le_antisymm (le_csSup ⟨_,hu⟩ ⟨_,hw,rfl⟩) (csSup_le ⟨_,W,hw,rfl⟩ hu)

theorem eval_le_opt (Z : Op K) {W : Op K} (h : Feasible W) : eval Z W ≤ opt Z := by
  obtain ⟨Y,_,he,hm⟩ := optimal_exists Z
  exact (hm _ h).trans_eq he

theorem opt_le {Z : Op K} {b : ℝ} (h : ∀ W, Feasible W → eval Z W ≤ b) : opt Z ≤ b := by
  obtain ⟨W,hw,he,_⟩ := optimal_exists Z
  exact he.symm.trans_le (h _ hw)

theorem opt_nonneg (Z : Op K) : 0 ≤ opt Z := by
  simpa [eval] using eval_le_opt Z feasible_zero

theorem opt_le_trace {Z : Op K} (hz : 0 ≤ Z) : opt Z ≤ Z.trace.re := by
  apply opt_le
  intro W hw
  refine (eval_mono hz hw.le_two).trans_eq ?_
  rw [eval, mul_two, trace_add, Complex.add_re]
  ring

theorem opt_smul {r : ℝ} (hr : 0 ≤ r) (Z : Op K) :
    opt ((r:ℂ) • Z) = r * opt Z := by
  have eq (W : Op K) : eval ((r:ℂ) • Z) W = r * eval Z W := by
    rw [eval, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, eval]
    ring
  obtain ⟨W,hw,he,_⟩ := optimal_exists Z
  apply le_antisymm
  · exact opt_le fun Y hY => (eq Y).trans_le (mul_le_mul_of_nonneg_left (eval_le_opt _ hY) hr)
  · rw [← he, ← eq]
    exact eval_le_opt _ hw

theorem eval_le_nuclear (Z : Op K) {W : Op K} (h : Feasible W) : eval Z W ≤ nuclear Z := by
  have hh : ‖((1/2:ℝ):ℂ) • W‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith [h.norm_le]
  have ht := re_trace_mul_le_nuclear hh Z
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_mul_comm] at ht
  unfold eval
  linarith

theorem opt_sub_le (Z Y : Op K) : opt Z - opt Y ≤ nuclear (Z-Y) := by
  obtain ⟨W,hw,hz,_⟩ := optimal_exists Z
  have h := eval_le_nuclear (Z-Y) hw
  rw [eval, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  have h' := eval_le_opt Y hw
  rw [← hz, eval]
  unfold eval at h'
  linarith

theorem opt_lipschitz (Z Y : Op K) : |opt Z - opt Y| ≤ nuclear (Z-Y) := by
  have h := opt_sub_le Y Z
  rw [← neg_sub Z, ← neg_one_smul ℂ, nuclear_smul] at h
  simp only [norm_neg, norm_one, one_mul] at h
  exact abs_sub_le_iff.mpr ⟨opt_sub_le Z Y, h⟩

end
end QuantumCDS.Choi
