import Quantum.ChoiExpr
import Quantum.ChoiClip

/-!
# Uniform approximation by matrix expressions

The set of uniformly approximable families on the input box is closed
under the algebra operations, the lifted marginal and continuous scalar
functional calculus. The last step first chooses a scalar polynomial on
a fixed interval and only then approximates its argument.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

abbrev Family := ∀ (K : Type) [Fintype K] [DecidableEq K], Op K → Op K

def Approx (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Expr,
    ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K), Box Z → ‖Expr.run Z p - F K Z‖ ≤ ε

theorem Box.norm_le {K : Type} [Fintype K] [DecidableEq K] {Z : Op K} (hz : Box Z) :
    ‖Z‖ ≤ 2 := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap Z (by norm_num) hz.1).mpr
  rw [← (one_add_one_eq_two : (1:ℝ)+1=2), map_add, map_one, one_add_one_eq_two]
  exact hz.2

namespace Approx
variable {F G : Family}

theorem run (p : Expr) : Approx (fun _ _ _ Z => Expr.run Z p) := by
  intro ε hε
  exact ⟨p,fun _ _ _ _ _ => by simpa using hε.le⟩

theorem input : Approx (fun _ _ _ Z => Z) := run .input

theorem unit : Approx (fun _ _ _ _ => 1) := run .unit

theorem gate (s t : Q) : Approx (fun _ _ _ _ => Choi.gate s t) := run (.gate s t)

theorem bounded (hf : Approx F) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K),
      Box Z → ‖F K Z‖ ≤ B := by
  obtain ⟨p,hp⟩ := hf 1 zero_lt_one
  have hh := Expr.size_nonneg (by norm_num : (0:ℝ) ≤ 2) p
  refine ⟨1 + Expr.size 2 p, by positivity, fun K _ _ Z hz => ?_⟩
  have h := hp K Z hz
  rw [norm_sub_rev] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h (Expr.norm_le hz.norm_le p))

theorem add (hf : Approx F) (hg : Approx G) :
    Approx (fun K _ _ Z => F K Z + G K Z) := by
  intro ε hε
  obtain ⟨p,hp⟩ := hf (ε/2) (by positivity)
  obtain ⟨q,hq⟩ := hg (ε/2) (by positivity)
  refine ⟨.add p q, fun K _ _ Z hz => ?_⟩
  rw [Expr.run,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (hp K Z hz) (hq K Z hz)).trans_eq (by ring))

private theorem scale_error {x y ε M : ℝ} (hx : 0 ≤ x) (_hε : 0 < ε) (hm : 0 ≤ M)
    (hx' : x ≤ ε/(M+1)) (hy : y ≤ M) : x * y ≤ ε := by
  have h := (le_div_iff₀ (by positivity : 0 < M+1)).mp hx'
  exact (mul_le_mul_of_nonneg_left (hy.trans (le_add_of_nonneg_right zero_le_one)) hx).trans h

theorem scale (hf : Approx F) (a : ℝ) : Approx (fun K _ _ Z => a • F K Z) := by
  intro ε hε
  obtain ⟨p,hp⟩ := hf (ε/(|a|+1)) (by positivity)
  refine ⟨.scale a p, fun K _ _ Z hz => ?_⟩
  rw [Expr.run, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]
  exact scale_error (norm_nonneg _) hε (abs_nonneg _) (hp K Z hz) le_rfl

theorem sub (hf : Approx F) (hg : Approx G) : Approx (fun K _ _ Z => F K Z - G K Z) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem mul (hf : Approx F) (hg : Approx G) : Approx (fun K _ _ Z => F K Z * G K Z) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hg.bounded
  obtain ⟨p,hp⟩ := hf (ε/2/(B+1)) (by positivity)
  have hc := Expr.size_nonneg (by norm_num : (0:ℝ) ≤ 2) p
  obtain ⟨q,hq⟩ := hg (ε/2/(Expr.size 2 p+1)) (by positivity)
  refine ⟨.mul p q, fun K _ _ Z hz => ?_⟩
  have he : Expr.run Z (.mul p q) - F K Z * G K Z =
      Expr.run Z p * (Expr.run Z q - G K Z) + (Expr.run Z p - F K Z) * G K Z := by
    rw [Expr.run,mul_sub,sub_mul,sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (show ε/2 + ε/2 ≤ ε by linarith))
  · refine (l2_opNorm_mul _ _).trans ?_
    rw [mul_comm]
    exact scale_error (norm_nonneg _) (by positivity) hc (hq K Z hz) (Expr.norm_le hz.norm_le _)
  · exact (l2_opNorm_mul _ _).trans
      (scale_error (norm_nonneg _) (by positivity) hB.le (hp K Z hz) (hb K Z hz))

theorem lift_marginal (hf : Approx F) : Approx (fun K _ _ Z => lift (marginal (F K Z))) := by
  simp_rw [lift_marginal_gates]
  exact (((gate 0 0).mul hf |>.mul (gate 0 0)).add ((gate 0 1).mul hf |>.mul (gate 1 0))).add
    (((gate 1 0).mul hf |>.mul (gate 0 1)).add ((gate 1 1).mul hf |>.mul (gate 1 1)))

theorem aeval (hf : Approx F) (p : Polynomial ℝ) :
    Approx (fun K _ _ Z => Polynomial.aeval (F K Z) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp_rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact unit.scale a
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | monomial n a h =>
    simp_rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    simp_rw [map_mul] at h
    exact h.mul hf

theorem functional (hf : Approx F)
    (hH : ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K), Box Z → (F K Z).IsHermitian)
    (f : ℝ → ℝ) (h : Continuous f) : Approx (fun K _ _ Z => cfc f (F K Z)) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hf.bounded
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-B) B f h.continuousOn
    (ε/2) (by positivity)
  obtain ⟨p,hp⟩ := hf.aeval q (ε/2) (by positivity)
  refine ⟨p, fun K _ _ Z hz => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Polynomial.aeval (F K Z) q) _).trans
    ((add_le_add (hp K Z hz) ?_).trans_eq (show ε/2+ε/2 = ε by ring))
  rcases isEmpty_or_nonempty K with hk | hk
  · rw [Subsingleton.elim (Polynomial.aeval (F K Z) q) (cfc f (F K Z)), sub_self,norm_zero]
    positivity
  have hh := (hH K Z hz).isSelfAdjoint
  rw [← cfc_polynomial q (F K Z) hh,
    ← cfc_sub q.eval f (F K Z) (by fun_prop) h.continuousOn]
  apply norm_cfc_le (by positivity)
  intro x hx
  have h1 := (spectrum.norm_le_norm_of_mem hx).trans (hb K Z hz)
  rw [Real.norm_eq_abs] at h1 ⊢
  exact (hq x (abs_le.mp h1)).le

end Approx
end
end QuantumCDS.Choi
