import Quantum.LogDet

/-!
# A finite trace expansion of the logarithm

For a Hermitian contraction the scalar Taylor remainder is bounded
by twice the next power of the step, times the sum of squared
eigenvalues. This form of the remainder survives integration over scales.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


def coeff (t : ℝ) (i : ℕ) := t^(i+1) / ((i:ℝ)+1)

variable {a t : ℝ}

theorem scalar_expansion (n : ℕ) (ha : |a| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2) :
    |(∑ k ∈ range (n+1), coeff t k * a^(k+1)) + Real.log (1 - t*a)| ≤
      2 * t^(n+2) * a^2 := by
  have hh : |t*a| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le ha).trans ht'
  have he (k : ℕ) : coeff t k * a^(k+1) = (t*a)^(k+1) / ((k:ℝ)+1) := by
    rw [coeff, mul_pow, div_mul_eq_mul_div]
  simp only [he]
  refine (Real.abs_log_sub_add_sum_range_le (show |t*a| < 1 by linarith) (n+1)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-|t*a|)]
  rw [show n+1+1 = n+2 from rfl, abs_mul, abs_of_pos ht, mul_pow]
  have hb : |a|^(n+2) ≤ a^2 := by
    rw [pow_add, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
  have he' : (1:ℝ)/2 ≤ 1 - t*|a| := by rw [abs_mul, abs_of_pos ht] at hh; linarith
  calc
    _ ≤ t^(n+2) * a^2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * t^(n+2) * a^2 * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)

variable [DecidableEq K] {N : Mat K}

theorem eigen_abs (hn : N.IsHermitian) (h1 : -1 ≤ N) (h2 : N ≤ 1) (i : K) :
    |hn.eigenvalues i| ≤ 1 := by
  let V := hn.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := hn.eigenvectorUnitary.property.1
  have he : Vᴴ * N * V = Loss.D hn.eigenvalues := by
    have hh := hn.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at hh
    exact hh
  have hu := (Complex.le_def.mp (((sub_nonneg.mpr h2).posSemidef.conjTranspose_mul_mul_same V).diag_nonneg (i := i))).1
  have hl := (Complex.le_def.mp (((sub_nonneg.mpr h1).posSemidef.conjTranspose_mul_mul_same V).diag_nonneg (i := i))).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, mul_one, hv, he,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, Loss.D, diagonal_apply_eq,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.zero_re, Complex.ofReal_re] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem trace_expansion (n : ℕ) (hn : N.IsHermitian) (h1 : -1 ≤ N) (h2 : N ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    |(∑ k ∈ range (n+1), coeff t k * (N^(k+1)).trace.re) + logDet (1 - t • N)| ≤
      2 * t^(n+2) * (N^2).trace.re := by
  have hx : 1 - t • N = diagOf hn (fun i => 1 - t * hn.eigenvalues i) := by
    conv_lhs => rw [sub_eq_add_neg, ← neg_smul, ← diag_self hn, ← diag_one hn, diag_smul, diag_add]
    simp [sub_eq_add_neg]
  have he (i : K) : 0 < 1 - t * hn.eigenvalues i := by
    have hh := mul_le_of_le_one_right ht.le ((le_abs_self _).trans (eigen_abs hn h1 h2 i))
    linarith
  simp only [hx, logDet_diag hn _ he, trace_power hn, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => scalar_expansion n (eigen_abs hn h1 h2 i) ht ht')

end
end QuantumCDS.Uniform
