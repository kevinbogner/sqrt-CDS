import Quantum.ScaleUpper
import Quantum.Relative
import Quantum.ChoiClip

/-! # A single normalization for all input dimensions and all scales -/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private lemma kernel_control (q : Polynomial ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a u : ℝ, 0 ≤ a → 0 < u →
      r * (kernel q a u * a * kernel q a u) ≤ (a/(a+u))^2 ∧ (a/(a+u))^2 ≤ 1 := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
    (show ContinuousOn (fun x => (q.eval x)^2) _ from (q.continuous.pow 2).continuousOn)
  let c := (q.eval v)^2 + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c⁻¹,by positivity,?_⟩
  intro a u ha hu
  let x := a/(a+u)
  have he : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold x; positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hq : (q.eval x)^2 ≤ c := le_trans (hm he) (by unfold c; dsimp; linarith)
  have hl : x * (q.eval x)^2 ≤ c := (mul_le_of_le_one_left (sq_nonneg _) he.2).trans hq
  have hid : kernel q a u * a * kernel q a u = x^2 * (x * (q.eval x)^2) := by
    have hh : rfun u a ^ 2 = (a+u)⁻¹ := by
      rw [rfun,max_eq_left ha,inv_pow,Real.sq_sqrt (by positivity)]
    rw [kernel,show a/(a+u) = x from rfl]
    calc
      _ = x^2 * (a * (rfun u a)^2 * (q.eval x)^2) := by ring
      _ = _ := by rw [hh,← div_eq_mul_inv]
  rw [hid,inv_mul_eq_div,div_le_iff₀ hc]
  exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),pow_le_one₀ he.1 he.2⟩

private lemma marginal_scaled {K : Type} [Fintype K] [DecidableEq K] {Z : Op K}
    (hz : 0 ≤ Z) (q : Polynomial ℝ) (r u : ℝ) :
    let h := (marginal_nonneg hz).posSemidef.isHermitian
    marginal (scaled q r Z u) = diagOf h (fun i =>
      r * (kernel q (h.eigenvalues i) u * h.eigenvalues i * kernel q (h.eigenvalues i) u)) := by
  let h := (marginal_nonneg hz).posSemidef.isHermitian
  rw [scaled, Upper.marg_smul,marginal_mul_lift,marginal_lift_mul,diag_filter (marginal_nonneg hz)]
  dsimp only
  conv_lhs => arg 2; lhs; rhs; rw [← diag_self h]
  rw [diag_mul,diag_mul,diag_smul]

theorem normalization (q : Polynomial ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ {K : Type} [Fintype K] [DecidableEq K]
      {Z : Op K}, 0 ≤ Z → ∀ u : ℝ, 0 < u → Choi.Box (scaled q r Z u) ∧
        (scaled q r Z u).trace.re ≤ C * squareMass (marginal Z) u := by
  obtain ⟨r,hr,h⟩ := kernel_control q
  refine ⟨r,hr,1,zero_lt_one,?_⟩
  intro K _ _ Z hz u hu
  let hp := (marginal_nonneg hz).posSemidef
  let p := hp.isHermitian.eigenvalues
  let f (i : K) := r * (kernel q (p i) u * p i * kernel q (p i) u)
  have hh (i : K) : f i ≤ (p i/(p i+u))^2 ∧ (p i/(p i+u))^2 ≤ 1 :=
    h (p i) u (hp.eigenvalues_nonneg i) hu
  have he : Feasible (scaled q r Z u) := by
    constructor
    · have hA : (filterOp q (marginal Z) u).IsHermitian := by
        rw [diag_filter (marginal_nonneg hz)]
        exact diag_star _ _
      exact smul_nonneg hr.le (cut_nonneg hA hz)
    · rw [marginal_scaled hz]
      have hd := diag_nn hp.isHermitian (fun i => 1 - f i)
        (fun i => sub_nonneg.mpr ((hh i).1.trans (hh i).2))
      have heq : diagOf hp.isHermitian (fun i => 1 - f i) + diagOf hp.isHermitian f = 1 := by
        rw [diag_add]; simp [diag_one]
      exact (le_add_of_nonneg_left hd).trans_eq heq
  refine ⟨⟨he.1,he.le_two⟩,?_⟩
  rw [one_mul,← trace_marginal, marginal_scaled hz,diag_trace,Complex.ofReal_re,
    squareMass_formula (marginal_nonneg hz) hu]
  exact sum_le_sum fun i _ => (hh i).1

end
end QuantumCDS.Uniform
