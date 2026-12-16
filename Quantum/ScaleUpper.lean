import Quantum.ScaleCone

/-! # Upper estimate on the integrated filtered decoder -/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z : Op K} {P : Mat K}

namespace Upper

def cone (Z : Op K) (h : P.IsHermitian) (r : ℝ) : Set (Option K → ℝ) :=
  {p | ∃ W : Op K, 0 ≤ W ∧ marginal W ≤ diagOf h (fun i => p (some i)) ∧ p none = r * eval Z W}

omit [Fintype K] [DecidableEq K] in
lemma marg_smul (a : ℝ) (W : Op K) : marginal (a • W) = a • marginal W := by
  ext i j
  simp [marginal_apply,smul_add]

omit [DecidableEq K] in
lemma pay_smul (a : ℝ) (Z W : Op K) : eval Z (a • W) = a * eval Z W := by
  rw [eval,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,eval]
  ring

variable {h : P.IsHermitian} {r : ℝ} {p q : Option K → ℝ}

lemma cone_scale (a : ℝ) (ha : 0 ≤ a) (p : Option K → ℝ) (hp : p ∈ cone Z h r) :
    a • p ∈ cone Z h r := by
  obtain ⟨W,hw,hm,he⟩ := hp
  refine ⟨a • W,smul_nonneg ha hw,?_,?_⟩
  · rw [marg_smul]
    exact (smul_le_smul_of_nonneg_left hm ha).trans_eq (diag_smul _ _ _)
  · rw [Pi.smul_apply,smul_eq_mul,he,pay_smul]
    ring

lemma cone_add (hp : p ∈ cone Z h r) (hq : q ∈ cone Z h r) :
    p + q ∈ cone Z h r := by
  obtain ⟨W,hw,hm,he⟩ := hp
  obtain ⟨V,hv,hn,hf⟩ := hq
  refine ⟨W+V,add_nonneg hw hv,?_,?_⟩
  · rw [marginal_add]
    exact (add_le_add hm hn).trans_eq (diag_add _ _ _)
  · rw [Pi.add_apply,he,hf,eval,eval,eval,mul_add,trace_add,Complex.add_re]
    ring

lemma convex (Z : Op K) (h : P.IsHermitian) (r : ℝ) : Convex ℝ (cone Z h r) :=
  fun p hp q hq a b ha hb _ => cone_add (cone_scale a ha p hp) (cone_scale b hb q hq)

lemma bound {L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hp : p ∈ cone Z h r) (hb : ∀ i, p (some i) ≤ L) : p none ≤ r*L*opt Z := by
  obtain ⟨W,hw,hm,he⟩ := hp
  have hd : diagOf h (fun i => p (some i)) ≤ L • (1 : Mat K) := by
    have H := diag_nn h (fun i => L - p (some i)) (fun i => sub_nonneg.mpr (hb i))
    have hg : diagOf h (fun i => L - p (some i)) + diagOf h (fun i => p (some i)) =
        L • (1 : Mat K) := by
      conv_rhs => rw [← diag_one h, diag_smul]
      rw [diag_add]
      simp
    rw [← hg]
    exact le_add_of_nonneg_left H
  have hw' : Feasible (L⁻¹ • W) := by
    refine ⟨smul_nonneg (by positivity) hw,?_⟩
    rw [marg_smul]
    exact (smul_le_smul_of_nonneg_left (hm.trans hd) (inv_nonneg.mpr hL.le)).trans_eq
      (inv_smul_smul₀ hL.ne' _)
  have he' := eval_le_opt Z hw'
  rw [pay_smul,inv_mul_eq_div,div_le_iff₀ hL] at he'
  rw [he,mul_assoc,mul_comm L]
  exact mul_le_mul_of_nonneg_left he' hr.le

lemma bound_closure {L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hp : p ∈ closure (cone Z h r)) (hb : ∀ i, p (some i) ≤ L) : p none ≤ r*L*opt Z := by
  have H (a : ℝ) (ha : L < a) : p none ≤ r*a*opt Z := by
    have hf := mem_closure_iff_frequently.mp hp
    have hq : ∀ᶠ q in 𝓝 p, ∀ i, q (some i) ≤ a := by
      rw [eventually_all]
      intro i
      exact ((continuous_apply (some i)).continuousAt.eventually
        (gt_mem_nhds ((hb i).trans_lt ha))).mono fun _ e => e.le
    exact le_of_tendsto_of_frequently (continuous_apply none |>.tendsto p)
      ((hf.and_eventually hq).mono fun _ hx => bound hr (hL.trans ha) hx.1 hx.2)
  exact ge_of_tendsto (f := fun a => r*a*opt Z)
    (show ContinuousWithinAt _ (Ioi L) L from (by fun_prop : Continuous (fun a => r*a*opt Z)).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono H)

def entries (Z : Op K) (h : P.IsHermitian) (q : Polynomial ℝ) (r u : ℝ) :
    Option K → ℝ
  | none => opt (scaled q r Z u)
  | some i => (kernel q (h.eigenvalues i) u)^2

lemma entries_mem (hz : 0 ≤ Z) (q : Polynomial ℝ) (hr : 0 < r) (u : ℝ) :
    entries Z (marginal_nonneg hz).posSemidef.isHermitian q r u ∈
      cone Z (marginal_nonneg hz).posSemidef.isHermitian r := by
  let h := (marginal_nonneg hz).posSemidef.isHermitian
  let A := filterOp q (marginal Z) u
  have ha : A.IsHermitian := by
    unfold A
    rw [diag_filter (marginal_nonneg hz)]
    exact diag_star _ _
  obtain ⟨W,hw,he,_⟩ := optimal_exists (cut A Z)
  refine ⟨cut A W,cut_nonneg ha hw.1,?_,?_⟩
  · have H := (sub_nonneg.mpr hw.2).posSemidef.mul_mul_conjTranspose_same A
    rw [ha.eq,mul_sub,mul_one,sub_mul] at H
    rw [cut,marginal_mul_lift,marginal_lift_mul]
    refine (sub_nonneg.mp H.nonneg).trans_eq ?_
    unfold A
    rw [diag_filter (marginal_nonneg hz),diag_mul]
    simp only [entries,pow_two]
  · change opt ((r:ℂ) • cut A Z) = r * eval Z (cut A W)
    rw [opt_smul hr.le,← eval_cut,he]

end Upper

theorem scale_upper (hz : 0 ≤ Z) (q : Polynomial ℝ) {r L : ℝ}
    (hr : 0 < r) (hL : 0 < L)
    (hk : ∀ a, 0 ≤ a → ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ L) :
    ∀ᶠ T in atTop, avg (fun u => opt (scaled q r Z u)) T ≤ r*L*opt Z := by
  let h := (marginal_nonneg hz).posSemidef
  let f := Upper.entries Z h.isHermitian q r
  have hf (i : Option K) : Good fun u => f u i := by
    cases i with
    | none => exact scaled_opt_good hz q r
    | some i => exact (kernel_good (h.eigenvalues_nonneg i) q).pow _
  have hx : ∀ᶠ T in atTop, ∀ i : K, avg (fun u => f u (some i)) T ≤ L :=
    eventually_all.mpr fun i => hk _ (h.eigenvalues_nonneg i)
  filter_upwards [eventually_gt_atTop (0:ℝ), hx] with T ht hb
  have hh := avg_in_cone (Upper.convex Z h.isHermitian r) Upper.cone_scale f hf
    (fun u _ => Upper.entries_mem hz q hr u) ht
  exact Upper.bound_closure hr hL hh hb

end
end QuantumCDS.Uniform
