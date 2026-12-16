import Quantum.Radial

/-! # Equal-trace entropy differences scale linearly -/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable [DecidableEq K] {P M : Mat K}

theorem diagonal_eigen_sum (hp : P.IsHermitian) (h : M.IsHermitian) (f : K → ℝ)
    (he : M = diagOf hp f) (g : ℝ → ℝ) :
    ∑ i, g (h.eigenvalues i) = ∑ i, g (f i) := by
  have hc : M.charpoly = (Loss.D f).charpoly := by
    have hu : hp.eigenvectorUnitary.valᴴ * hp.eigenvectorUnitary.val = 1 :=
      hp.eigenvectorUnitary.property.1
    rw [he,diagOf,charpoly_mul_comm,← Matrix.mul_assoc,hu,one_mul]
  have hr := h.roots_charpoly_eq_eigenvalues
  rw [hc,Loss.D,charpoly_diagonal,Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map (fun x => g x.re)).sum) hr.symm
    simp only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] at hh
    exact hh
  · exact prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

theorem entropy_scaled (hp : 0 ≤ P) {a : ℝ} (ha : 0 < a) :
    entropy (a • P) = a * entropy P - a * Real.logb 2 a * P.trace.re := by
  let h := hp.posSemidef.isHermitian
  let h' := (hp.posSemidef.smul ha.le).isHermitian
  have he : a • P = diagOf h (fun i => a * h.eigenvalues i) := by
    conv_lhs => rw [← diag_self h,diag_smul]
  rw [entropy,dite_eq_left h',entropy,dite_eq_left h,
    diagonal_eigen_sum h h' _ he (fun z => -(z * Real.logb 2 z)),trace_sum_eigs h,
    mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : h.eigenvalues i = 0
  · simp [hh]
  · rw [Real.logb_mul ha.ne' hh]
    ring

theorem deficit_scaled (hp : 0 ≤ P) (hm : 0 ≤ M) (he : P.trace = M.trace)
    {a : ℝ} (ha : 0 < a) :
    deficit (a • P) - deficit (a • M) = a * (deficit P - deficit M) := by
  rw [deficit,deficit,deficit,deficit, entropy_scaled hp ha,entropy_scaled hm ha, he]
  ring

end
end QuantumCDS.Uniform
