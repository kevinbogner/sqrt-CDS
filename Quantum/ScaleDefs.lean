import Quantum.FilterDefs
import Quantum.Radial

/-! # Scalar profiles for the filtered state and the comparison decoder -/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def kernel (q : Polynomial ℝ) (a u : ℝ) := (a/(a+u)) * q.eval (a/(a+u)) * rfun u a

def damp (q : Polynomial ℝ) (a u : ℝ) := (a/(a+u)) * kernel q a u

theorem ratio_good {a : ℝ} (ha : 0 ≤ a) : Good (fun u => a/(a+u)) :=
  continuousOn_const.div (continuousOn_const.add continuousOn_id)
    fun _ h => (add_pos_of_nonneg_of_pos ha h).ne'

theorem kernel_good {a : ℝ} (ha : 0 ≤ a) (q : Polynomial ℝ) : Good (kernel q a) :=
  ((ratio_good ha).mul (q.continuous.comp_continuousOn (ratio_good ha))).mul (rfun_contOn a)

theorem damp_good {a : ℝ} (ha : 0 ≤ a) (q : Polynomial ℝ) : Good (damp q a) :=
  (ratio_good ha).mul (kernel_good ha q)

variable {K : Type} [Fintype K] [DecidableEq K] {P : Mat K} {Z : Op K}

theorem diag_filter (hz : 0 ≤ P) (q : Polynomial ℝ) (u : ℝ) :
    filterOp q P u = diagOf hz.posSemidef.isHermitian
      (fun i => kernel q (hz.posSemidef.isHermitian.eigenvalues i) u) := by
  rw [filterOp, hz.posSemidef.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

theorem filter_cont (hz : 0 ≤ P) (q : Polynomial ℝ) :
    ContinuousOn (filterOp q P) (Ioi 0) := by
  let h := hz.posSemidef.isHermitian
  have hd : ContinuousOn (fun u => Loss.D (fun i => kernel q (h.eigenvalues i) u)) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp
      (kernel_good (hz.posSemidef.eigenvalues_nonneg i) q))
  rw [show filterOp q P = _ from funext (diag_filter hz q)]
  exact (continuousOn_const.mul hd).mul continuousOn_const

omit [Fintype K] [DecidableEq K] in
theorem lift_continuous : Continuous (lift (K := K)) := by
  apply continuous_matrix
  intro i j
  simp only [lift_apply]
  split <;> fun_prop

theorem scaled_cont (hz : 0 ≤ Z) (q : Polynomial ℝ) (r : ℝ) :
    ContinuousOn (scaled q r Z) (Set.Ioi 0) := by
  have h := lift_continuous.comp_continuousOn (filter_cont (marginal_nonneg hz) q)
  exact (continuousOn_const (c := r)).smul ((h.mul (continuousOn_const (c := Z))).mul h)

end
end QuantumCDS.Uniform
