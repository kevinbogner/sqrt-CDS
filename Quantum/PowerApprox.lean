import Quantum.Relative

/-!
# Extracting resolvent moments from entropy differences

Subtract all previously recovered coefficients and divide by the next
power of the step. The integrated error tends to zero uniformly with
the step because the trace of the base has a fixed upper bound.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


theorem Approx.sub {F G : Family} (hf : Approx F) (hg : Approx G) :
    Approx (fun x t => F x t - G x t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.mul (-1))

omit [Fintype I] in
theorem approx_sum_on {F : I → Family} (s : Finset I) (h : ∀ i ∈ s, Approx (F i)) :
    Approx (fun x t => ∑ i ∈ s, F i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem isolate {a b d e c ε : ℝ} (hc : 0 < c)
    (h1 : |a + c*b - d| ≤ c * ε / 2) (h2 : |d-e| ≤ c * ε / 2) :
    |b - c⁻¹*(e-a)| ≤ ε := by
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_sub, mul_inv_cancel_left₀ hc.ne']
  have hh := (abs_sub_le (a+c*b) d e).trans (add_le_add h1 h2)
  rw [show c*b - (e-a) = a+c*b-e by ring]
  exact hh.trans (by linarith)

theorem power_approx {J : Input → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
    {P M : ∀ x : Input, Mat (J x)} {B : ℝ} (hB : 0 < B) (hp : ∀ x, 0 ≤ P x)
    (hb : ∀ x, (P x).trace.re < B) (hm : ∀ x, Relative (P x) (M x))
    (htm : ∀ x, (M x).trace = 0)
    (hh : ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      Approx (fun x _ => deficit (P x - t • M x) - deficit (P x))) (m : ℕ) :
    Approx (fun x => avg (trMoment (P x) (M x) (m+1))) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  apply approx_limit
  intro ε hε
  let t := min (1/2) (ε/(4*B*((m:ℝ)+1)))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := min_le_left _ _
  have ht'' : t * (4*B*((m:ℝ)+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : 0 < coeff t m := by unfold coeff; positivity
  have hl : 2 * t^(m+2) * B ≤ coeff t m * ε / 2 := by
    calc
      _ = coeff t m * (t * (4*B*((m:ℝ)+1))) / 2 := by
        rw [coeff, show m+2 = m+1+1 from rfl, pow_succ t (m+1)]
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hsum : Approx (fun x T =>
      ∑ k ∈ range m, coeff t k * avg (trMoment (P x) (M x) (k+1)) T) :=
    approx_sum_on (F := fun k x T => coeff t k * avg (trMoment (P x) (M x) (k+1)) T)
      _ (fun k hk => (ih k (mem_range.mp hk)).mul _)
  refine ⟨_, (((hh t ht ht').mul (Real.log 2)).sub hsum).mul (coeff t m)⁻¹, fun x => ?_⟩
  have hs := (hm x).shrink (hp x) ht.le (by linarith : t ≤ 1)
  have htr : (P x).trace = (P x - t • M x).trace := by
    rw [trace_sub, trace_smul, htm, smul_zero, sub_zero]
  have hlim := entropy_limit (hp x) hs htr
  have hclose := (Metric.tendsto_nhds.mp hlim) _ (show 0 < coeff t m * ε / 2 by positivity)
  have hbd := (avg_squareMass (hp x)).eventually (gt_mem_nhds (hb x))
  filter_upwards [eventually_ge_atTop (0:ℝ),hclose,hbd] with T hT h1 h2
  rw [Real.dist_eq] at h1
  refine isolate hc ?_ h1.le
  have he := global_expansion (hp x) (hm x) ht ht' hT m
  rw [sum_range_succ] at he
  exact he.trans ((mul_le_mul_of_nonneg_left h2.le (by positivity)).trans hl)

end
end QuantumCDS.Uniform
