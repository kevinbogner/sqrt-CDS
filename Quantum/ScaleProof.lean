import Quantum.ScaleSandwich
import Quantum.ScaleBox
import Quantum.ScaleScalar
import Quantum.ResolventPoly

/-!
# Recovery from integrated trace moments

Choose one polynomial filter with a broad logarithmic window, and one
trace polynomial at the resulting accuracy. All choices precede the
input. Only the cutoff for the integral may depend on the input.
-/
namespace QuantumCDS.Uniform
open Choi Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem scale_of_profiles (hp : Choi.PolynomialApproximation) (hm : MomentApproximation)
    (hk : ∀ α : ℝ, 0 < α → α < 1 → ∃ q L, Scale.Profile q α L) :
    Approx (fun x _ => opt x.state) := by
  apply approx_limit
  intro ε hε
  let α := min (ε/18) (1/2)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨q,L,hq⟩ := hk α hα hα'
  obtain ⟨r,hr,C,hc,hbox⟩ := normalization q
  have hL := hq.mass
  let ξ := r*L*ε/(4*(C+2))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hcost : ξ*(C+2)*2 ≤ r*L*(ε/2) := le_of_eq (by unfold ξ; field_simp; ring)
  obtain ⟨p,hp',_⟩ := hp ξ hξ
  refine ⟨_,(polynomial_approx hm q r p).mul (r*L)⁻¹, fun x => ?_⟩
  exact Scale.normalized x.nonneg x.unit hq hr hc hξ hp' (hbox x.nonneg)
    (by linarith [show α ≤ ε/18 from min_le_left _ _]) hcost

theorem scale_approx (hp : Choi.PolynomialApproximation) (hm : MomentApproximation) :
    Approx (fun x _ => opt x.state) := by
  apply scale_of_profiles hp hm
  intro α hα hα'
  obtain ⟨q,L,hL,hn,hu,hl⟩ := kernel_choice hα hα'
  exact ⟨q,L,hα,hL,hn,hu,hl⟩

end QuantumCDS.Uniform
