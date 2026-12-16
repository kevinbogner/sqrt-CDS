import Quantum.ScaleWitness
import Quantum.ScaleUpper

/-!
# Comparing cutoff integrals to the target optimum

Apply the decoder polynomial at each positive scale. The trace and
comparison-operator errors are both dominated by the same scalar mass.
The integrated lower and upper estimates therefore use constants
independent of the message dimensions.
-/
namespace QuantumCDS.Uniform.Scale
noncomputable section
open Matrix Choi Filter Finset Loss
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z : Op K}

def Accurate (p : TracePolynomial) (ξ : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Y U : Op I),
    0 ≤ Y → Y ≤ 2 → Feasible U →
      eval Y U - ξ*(Y.trace.re + (Uᴴ*U).trace.re) ≤ p.apply Y ∧ p.apply Y ≤ opt Y + ξ*Y.trace.re

theorem mass_limit (hz : 0 ≤ Z) (ht : Z.trace = 1) :
    ∀ᶠ T in atTop, avg (squareMass (marginal Z)) T ≤ 2 := by
  have h := avg_squareMass (marginal_nonneg hz)
  rw [trace_marginal,ht,Complex.one_re] at h
  exact (h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))).mono fun _ ht => ht.le

variable {q : Polynomial ℝ} {p : TracePolynomial} {α L r ξ C : ℝ}

theorem sandwich (hz : 0 ≤ Z) (ht : Z.trace = 1)
    (hq : Profile q α L) (hr : 0 < r) (hc : 0 < C) (hξ : 0 < ξ) (hp : Accurate p ξ)
    (hbox : ∀ u : ℝ, 0 < u → Box (scaled q r Z u) ∧
      (scaled q r Z u).trace.re ≤ C * squareMass (marginal Z) u) :
    ∀ᶠ T in atTop, |r*L*opt Z - avg (fun u => p.apply (scaled q r Z u)) T| ≤
      9*α*(r*L) + ξ*(C+2)*2 := by
  obtain ⟨W,hw,he,_⟩ := optimal_exists Z
  let m := squareMass (marginal Z)
  let f (u : ℝ) := p.apply (scaled q r Z u)
  let g (u : ℝ) := eval (scaled q r Z u) (witness Z W u)
  let s (u : ℝ) := opt (scaled q r Z u)
  have hf : Good f := poly_good hz q r p
  have hg : Good g := eval_scaled_good hz W q r
  have hs : Good s := scaled_opt_good hz q r
  have hm : Good m := squareMass_good (marginal_nonneg hz)
  have hcost : Good (fun u => ξ*(C+2)*m u) := continuousOn_const.mul hm
  have h1 (u : ℝ) (hu : 0 < u) : g u - ξ*(C+2)*m u ≤ f u ∧ f u ≤ s u + ξ*(C+2)*m u := by
    obtain ⟨hU,hcostU⟩ := witness_estimate hz hw hu
    obtain ⟨⟨hY,hY'⟩,htr⟩ := hbox u hu
    obtain ⟨hlo,hhi⟩ := hp K _ _ hY hY' hU
    have hm' : 0 ≤ squareMass (marginal Z) u := by
      rw [squareMass_formula (marginal_nonneg hz) hu]
      positivity
    constructor
    · refine le_trans (sub_le_sub_left ?_ _) hlo
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((add_le_add htr hcostU).trans_eq (by unfold m; ring)) hξ.le
    · refine hhi.trans (add_le_add_right ?_ _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by norm_num)) hm')) hξ.le
  filter_upwards [eventually_ge_atTop (0:ℝ),mass_limit hz ht,
    lower hz ht hw hq hr,scale_upper hz q hr hq.mass hq.upper] with T ht' hm2 hlo hhi
  have hlow : avg (fun u => g u - ξ*(C+2)*m u) T ≤ avg f T :=
    avg_le ht' (hg.sub hcost) hf fun u hu => (h1 u hu).1
  have hhigh : avg f T ≤ avg (fun u => s u + ξ*(C+2)*m u) T :=
    avg_le ht' hf (hs.add hcost) fun u hu => (h1 u hu).2
  rw [avg_sub ht' hg hcost, avg_mul] at hlow
  rw [avg_add ht' hs hcost, avg_mul] at hhigh
  rw [he] at hlo
  change r*L*opt Z - 9*α*(r*L) ≤ avg g T at hlo
  change avg s T ≤ r*L*opt Z at hhi
  have he2 : ξ*(C+2)*avg m T ≤ ξ*(C+2)*2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
  have hpos := hq.pos
  have hl := hq.mass
  change |r*L*opt Z - avg f T| ≤ _
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 9*α*(r*L) by positivity]

theorem normalized {ε : ℝ} (hz : 0 ≤ Z) (ht : Z.trace = 1)
    (hq : Profile q α L) (hr : 0 < r) (hc : 0 < C) (hξ : 0 < ξ) (hp : Accurate p ξ)
    (hbox : ∀ u : ℝ, 0 < u → Box (scaled q r Z u) ∧
      (scaled q r Z u).trace.re ≤ C * squareMass (marginal Z) u)
    (hα : 9*α ≤ ε/2) (hcost : ξ*(C+2)*2 ≤ r*L*(ε/2)) :
    ∀ᶠ T in atTop, |opt Z - (r*L)⁻¹ * avg (fun u => p.apply (scaled q r Z u)) T| ≤ ε := by
  have hrl := mul_pos hr hq.mass
  filter_upwards [sandwich hz ht hq hr hc hξ hp hbox] with T hT
  apply le_of_mul_le_mul_left _ hrl
  rw [← abs_of_pos hrl, ← abs_mul, abs_of_pos hrl, mul_sub, ← mul_assoc, mul_inv_cancel₀ hrl.ne',
    one_mul]
  linarith [mul_le_mul_of_nonneg_right hα hrl.le]

end
end QuantumCDS.Uniform.Scale
