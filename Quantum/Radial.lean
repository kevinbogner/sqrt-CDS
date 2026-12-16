import Quantum.Average
import Quantum.Resolvent

/-!
# Scalar calculus in one eigenbasis

The shifted determinant and the squared normalized marginal have
particularly simple traces. These formulas include zero eigenvalues.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Loss
variable [DecidableEq K] {P : Mat K}

def diagOf (h : P.IsHermitian) (f : K → ℝ) :=
  h.eigenvectorUnitary.val * D f * h.eigenvectorUnitary.valᴴ

theorem diag_self (h : P.IsHermitian) : diagOf h h.eigenvalues = P := by
  exact h.spectral_theorem.symm

theorem diag_one (h : P.IsHermitian) : diagOf h (fun _ => 1) = 1 := by
  have he : D (fun _ : K => 1) = 1 := by ext i j; simp [D, Matrix.one_apply, diagonal_apply]
  rw [diagOf, he, mul_one]
  exact h.eigenvectorUnitary.property.2

theorem diag_star (h : P.IsHermitian) (f : K → ℝ) : (diagOf h f)ᴴ = diagOf h f := by
  rw [diagOf, conjTranspose_mul, conjTranspose_mul, D_star, conjTranspose_conjTranspose, mul_assoc]

theorem diag_mul (h : P.IsHermitian) (f g : K → ℝ) :
    diagOf h f * diagOf h g = diagOf h (fun i => f i * g i) := by
  let V := h.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  unfold diagOf
  rw [← D_mul, ← mul_assoc, ← mul_assoc, mul_assoc (V * D f) Vᴴ, hv, mul_one,
    mul_assoc V (D f)]

theorem diag_add (h : P.IsHermitian) (f g : K → ℝ) :
    diagOf h f + diagOf h g = diagOf h (fun i => f i + g i) := by
  rw [diagOf, diagOf, diagOf, ← D_add, Matrix.mul_add, Matrix.add_mul]

theorem diag_smul (h : P.IsHermitian) (r : ℝ) (f : K → ℝ) :
    r • diagOf h f = diagOf h (fun i => r * f i) := by
  have he : D (fun i => r * f i) = r • D f := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.real_smul]
  rw [diagOf, diagOf, he, Matrix.mul_smul, Matrix.smul_mul]

theorem diag_pow (h : P.IsHermitian) (f : K → ℝ) (n : ℕ) :
    diagOf h f ^ n = diagOf h (fun i => f i ^ n) := by
  induction n with
  | zero => simp [diag_one]
  | succ n ih => simp only [pow_succ, ih, diag_mul]

theorem diag_trace (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 :=
    h.eigenvectorUnitary.property.1
  rw [diagOf, trace_mul_comm, ← Matrix.mul_assoc, hv, one_mul, D, trace_diagonal,
    Complex.ofReal_sum]

theorem diag_det (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).det = ((∏ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.val * h.eigenvectorUnitary.valᴴ = 1 :=
    h.eigenvectorUnitary.property.2
  rw [diagOf, det_mul, det_mul, mul_right_comm, ← det_mul, hv, det_one, one_mul, D, det_diagonal,
    Complex.ofReal_prod]

theorem diag_nn (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ diagOf h f :=
  ((Matrix.PosSemidef.diagonal (d := fun i => (f i : ℂ)) (fun i =>
    by exact ⟨hf i, rfl⟩)).mul_mul_conjTranspose_same _).nonneg

theorem trace_power (h : P.IsHermitian) (n : ℕ) :
    (P ^ n).trace.re = ∑ i, h.eigenvalues i ^ n := by
  conv_lhs => rw [← diag_self h, diag_pow, diag_trace, Complex.ofReal_re]

theorem trace_sum_eigs (h : P.IsHermitian) :
    P.trace.re = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [← diag_self h, diag_trace, Complex.ofReal_re]

theorem rad_star (h : P.IsHermitian) (u : ℝ) : (rad P u)ᴴ = rad P u := by
  rw [rad_eq h]
  exact diag_star h (fun i => rfun u (h.eigenvalues i))

theorem diag_rad (h : P.IsHermitian) (u : ℝ) :
    rad P u = diagOf h (fun i => rfun u (h.eigenvalues i)) := rad_eq h _

theorem diag_shift (h : P.IsHermitian) (u : ℝ) :
    P + u • (1 : Mat K) = diagOf h (fun i => h.eigenvalues i + u) := by
  conv_lhs => rw [← diag_self h, ← diag_one h, diag_smul, diag_add]
  simp only [mul_one]

theorem rad_shift (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    rad P u * (P + u • (1 : Mat K)) * rad P u = 1 := by
  let e := h.posSemidef.isHermitian
  rw [diag_rad e, diag_shift e, diag_mul, diag_mul, ← diag_one e]
  congr 1
  funext i
  have hi : 0 ≤ e.eigenvalues i := h.posSemidef.eigenvalues_nonneg i
  rw [rfun, max_eq_left hi, mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_cancel₀ (by positivity)]

theorem diag_wrap (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    wrap P P u = diagOf h.posSemidef.isHermitian
      (fun i => h.posSemidef.isHermitian.eigenvalues i / (h.posSemidef.isHermitian.eigenvalues i + u)) := by
  let e := h.posSemidef.isHermitian
  rw [wrap, diag_rad e]
  conv_lhs => arg 1; arg 2; rw [← diag_self e]
  rw [diag_mul, diag_mul]
  congr 1
  funext i
  have hi : 0 ≤ e.eigenvalues i := h.posSemidef.eigenvalues_nonneg i
  rw [rfun, max_eq_left hi, mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity),
    mul_comm, div_eq_mul_inv]

def squareMass (P : Mat K) (u : ℝ) := ((wrap P P u)^2).trace.re

theorem squareMass_formula (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    squareMass P u = ∑ i, (h.posSemidef.isHermitian.eigenvalues i /
      (h.posSemidef.isHermitian.eigenvalues i + u))^2 := by
  rw [squareMass, diag_wrap h hu, diag_pow, diag_trace, Complex.ofReal_re]

theorem avg_squareMass (h : 0 ≤ P) :
    Tendsto (avg (squareMass P)) atTop (𝓝 P.trace.re) := by
  rw [trace_sum_eigs h.posSemidef.isHermitian]
  refine (tendsto_finsetSum univ (fun i _ =>
    avg_mass_limit (h.posSemidef.eigenvalues_nonneg i))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact (avg_sum univ hT (fun i => mass_good (h.posSemidef.eigenvalues_nonneg i))).symm.trans
    (avg_eq hT fun _ hu => (squareMass_formula h hu).symm)

end
end QuantumCDS.Uniform
