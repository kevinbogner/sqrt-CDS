import Quantum.ResolventSeries
import Quantum.FilterDefs

/-!
# Resolvent moments approximate the filtered polynomial

At each positive scale, the two filters sandwiching a qubit block each
supply an additional letter of the marginal. Every term therefore has
the required minimum length.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable [DecidableEq K]

omit [Fintype I] in
theorem diag_sum {P : Mat K} (h : P.IsHermitian) (s : Finset I) (f : I → K → ℝ) :
    (∑ i ∈ s, diagOf h (f i)) = diagOf h (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diagOf, Loss.D]
  | @insert i s hi ih => simp only [sum_insert hi, ih, diag_add]

def polyFilter (q : Polynomial ℝ) (P : Mat K) (u : ℝ) : Mat K :=
  ∑ i ∈ q.support, q.coeff i • wrap P P u ^ (i+1)

theorem filter_series (q : Polynomial ℝ) :
    Series 1 (fun x u => polyFilter q (marginal x.state) u) := by
  refine Series.sum (F := fun i x u =>
    q.coeff i • (chunk x.state u none)^(i+1)) q.support ?_
  intro i
  exact .smul (q.coeff i) (((Series.single none).pow (i+1)).lower (by omega))

theorem polyFilter_diag (q : Polynomial ℝ) {P : Mat K} (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    polyFilter q P u = diagOf hp.posSemidef.isHermitian
      (fun i => let z := hp.posSemidef.isHermitian.eigenvalues i /
        (hp.posSemidef.isHermitian.eigenvalues i + u); z * q.eval z) := by
  simp only [polyFilter, diag_wrap hp hu, diag_pow, diag_smul, diag_sum]
  congr 1
  funext i
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, mul_sum, pow_succ]
  exact sum_congr rfl fun _ _ => by ring

theorem filter_eq (q : Polynomial ℝ) {P : Mat K} (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    filterOp q P u = polyFilter q P u * rad P u ∧
      filterOp q P u = rad P u * polyFilter q P u := by
  let e := hp.posSemidef.isHermitian
  rw [polyFilter_diag q hp hu, diag_rad e, diag_mul, diag_mul, filterOp, e.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  constructor
  · rfl
  · conv_rhs => arg 2; ext i; rw [mul_comm]
    rfl

omit [DecidableEq K] in
theorem block_lift (A : Mat K) (Z : Op K) (s t : Q) :
    block (lift A * Z * lift A) s t = A * block Z s t * A := by
  ext i j
  change (lift A * Z * lift A) (s,i) (t,j) = _
  rw [mul_lift_apply]
  simp only [lift_mul_apply]
  simp only [Matrix.mul_apply]
  rfl

def filteredBlock (q : Polynomial ℝ) (r : ℝ) (Z : Op K) (u : ℝ) (a : Letter) : Mat K :=
  r • (polyFilter q (marginal Z) u * chunk Z u (some a) * polyFilter q (marginal Z) u)

theorem filtered_eq (q : Polynomial ℝ) (r : ℝ) {Z : Op K} (hz : 0 ≤ Z)
    {u : ℝ} (hu : 0 < u) (a : Letter) :
    block (scaled q r Z u) a.1 a.2 = filteredBlock q r Z u a := by
  let P := marginal Z
  let A := filterOp q P u
  change r • block (lift A * Z * lift A) a.1 a.2 = _
  rw [block_lift]
  obtain ⟨hl,hr⟩ := filter_eq q (marginal_nonneg hz) hu
  unfold A P
  conv_lhs => arg 2; arg 1; arg 1; rw [hl]
  rw [hr]
  simp only [filteredBlock, chunk, piece, wrap, Matrix.mul_assoc]

abbrev filteredWord (q : Polynomial ℝ) (r : ℝ) (w : List Letter) : MatrixFamily :=
  fun x u => (w.map (filteredBlock q r x.state u)).prod

theorem word_eq (q : Polynomial ℝ) (r : ℝ) (w : List Letter)
    (x : Input) {u : ℝ} (hu : 0 < u) :
    word (scaled q r x.state u) w = filteredWord q r w x u := by
  simp only [word, filteredWord, filtered_eq q r x.nonneg hu]

theorem filtered_series (q : Polynomial ℝ) (r : ℝ) (w : List Letter) :
    Series (3*w.length) (filteredWord q r w) := by
  unfold filteredWord
  induction w with
  | nil => simpa [product] using Series.atom (k := 0) [] (by simp)
  | cons a w ih =>
    have hb : Series 3 (fun x u => filteredBlock q r x.state u a) :=
      .smul r (((filter_series q).mul (Series.single (some a))).mul (filter_series q))
    rw [List.length_cons, mul_add, mul_one, add_comm]
    simpa only [List.map_cons, List.prod_cons] using hb.mul ih

theorem polynomial_approx (hm : MomentApproximation) (q : Polynomial ℝ) (r : ℝ)
    (p : TracePolynomial) : Approx (fun x => avg (fun u => p.apply (scaled q r x.state u))) := by
  have hw (i : Fin p.m) : Series 3 (filteredWord q r (p.words i)) := by
    have := List.length_pos_iff.mpr (p.ne_nil i)
    exact (filtered_series q r _).lower (by omega)
  let F : MatrixFamily := fun x u => ∑ i, p.coeff i • filteredWord q r (p.words i) x u
  have hf : Series 3 F :=
    Series.sum (F := fun i x u => p.coeff i • filteredWord q r (p.words i) x u)
      univ (fun i => .smul _ (hw i))
  refine approx_of_eventuallyEq ?_ (hf.approx hm)
  intro x
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  refine avg_eq hT fun u hu => ?_
  simp only [TracePolynomial.apply, word_eq q r _ x hu, F, trace_sum, trace_smul,
    Complex.real_smul, Complex.re_sum, Complex.re_ofReal_mul]

end
end QuantumCDS.Uniform
