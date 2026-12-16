import Quantum.ChoiAlgorithm
import Quantum.ChoiWords

/-!
# Uniform trace polynomial approximation to the decoder

Set the penalty and number of iterations using only the accuracy.
Approximating the repaired iterate in operator norm makes the final
polynomial error proportional to the trace of the input.
-/
namespace QuantumCDS.Choi
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem polynomial_approximation : PolynomialApproximation := by
  intro ξ hξ
  let r := ξ/2
  let c := 4/r
  let m := ⌈2*c/ξ⌉₊
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have ht : 2*c ≤ (m:ℝ)*ξ := (div_le_iff₀ hξ).mp (Nat.le_ceil _)
  obtain ⟨p,hp⟩ := Approx.repaired c m ξ hξ
  refine ⟨p.scorePoly,?_,?_⟩
  · intro K _ _ Z U hz hz' hu
    have hZ : Box Z := ⟨hz,hz'⟩
    have hW := iterate_box c hz.posSemidef.isHermitian m
    have h1 := compare hc hz.posSemidef.isHermitian hu hm ht
    have h2 : objective c Z (iterate c Z m) - ξ/2*Z.trace.re ≤
        eval Z (repair (iterate c Z m)) := repair_cost hr hZ hW
    have h3 := eval_le_opt Z (repair_feasible hW.1)
    have h4 : |eval Z (Expr.run Z p) - eval Z (repair (iterate c Z m))| ≤
        ξ*Z.trace.re/2 := eval_error hz (hp K Z hZ)
    obtain ⟨hlo,hhi⟩ := abs_le.mp h4
    have hn : 0 ≤ Z.trace.re := (Complex.le_def.mp hz.posSemidef.trace_nonneg).1
    rw [Expr.scorePoly_apply]
    constructor <;> linarith [mul_nonneg hξ.le hn]
  · intro M hM
    let q := Expr.mul .input p
    have hq := Expr.lip_nonneg hM.le q
    refine ⟨1 + Expr.lip M q, by positivity, ?_⟩
    intro K _ _ Z Y hz hy
    rw [Expr.scorePoly_apply,Expr.scorePoly_apply,eval,eval,← sub_div,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |(Expr.run Z q).trace.re - (Expr.run Y q).trace.re| / 2 ≤ _
    have hl := Expr.trace_bound hz hy q
    linarith [nuclear_nonneg (Z-Y), mul_nonneg hq (nuclear_nonneg (Z-Y))]

end QuantumCDS.Choi
