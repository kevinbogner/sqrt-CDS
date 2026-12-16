import Quantum.CycleRelative
import Quantum.Relative

/-!
# State and spectral bounds for the cycle

The base at the identity equals twice the identity. Applying its
positive map to a spectral bound controls the perturbed output
because the relative perturbation at most doubles the base.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K]

lemma trace_base (n : ℕ) (Z : Op K) : (base n Z).trace = n * Z.trace := by
  rw [← trace_marginal, trace, Fintype.sum_prod_type]
  simp [base, trace]

variable {n : ℕ} [NeZero n]

lemma cycle_density (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {Z : Op K} (hZ : density Z) :
    density (cycle w z t Z) := by
  have hm : Relative (base n Z) (direction w z Z) := cycle_relative w z hz Z hZ.1.nonneg
  constructor
  · exact ((hm.shrink (cycle_base n Z hZ.1.nonneg) ht ht').posSemidef.smul
      (by positivity : 0 ≤ (n:ℝ)⁻¹))
  · rw [cycle, trace_smul, trace_sub, trace_smul, cycle_trace hn, smul_zero, sub_zero,
      trace_base, hZ.2, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)]

variable [DecidableEq K]

lemma spectral_real (Z : Mat K) (b : ℝ) :
    boundedSpectrum Z b ↔ (Fintype.card K : ℝ) • Z ≤ (2:ℝ)^b • (1 : Mat K) := by
  have he (r : ℝ) (X : Mat K) : (r:ℂ) • X = r • X := by ext; simp [Complex.real_smul]
  rw [← sub_nonneg, ← he, ← he, Complex.ofReal_natCast]
  exact ⟨fun h => h.nonneg, fun h => h.posSemidef⟩

lemma base_bound (n : ℕ) {Z : Op K} {b : ℝ} (hb : boundedSpectrum Z b) :
    (Fintype.card (Q × K) : ℝ) • base n Z ≤ (2:ℝ)^(b+1) • (1 : Mat (Fin n × K)) := by
  have hm := cycle_base n _ (sub_nonneg.mpr ((spectral_real _ _).mp hb))
  rw [← sub_nonneg]
  convert hm using 1
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  by_cases hi : i = j <;> by_cases hx : x = y <;>
    simp [base, marginal, block, hi, hx, Complex.real_smul] <;> ring

lemma cycle_spectral (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {Z : Op K} {b : ℝ} (hZ : density Z)
    (hb : boundedSpectrum Z b) : boundedSpectrum (cycle w z t Z) (b+1) := by
  have hm : Relative (base n Z) (-direction w z Z) := by
    obtain ⟨hp,hm⟩ := cycle_relative w z hz Z hZ.1.nonneg
    simpa [Relative, sub_eq_add_neg, and_comm] using And.intro hp hm
  have he : base n Z - t • direction w z Z ≤ (2:ℝ) • base n Z := by
    rw [← sub_nonneg, two_smul, add_sub_sub_cancel, ← sub_neg_eq_add, ← smul_neg]
    exact hm.shrink (cycle_base n Z hZ.1.nonneg) ht ht'
  rw [spectral_real, cycle, smul_smul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_comm (n:ℝ), mul_inv_cancel_right₀ (by exact_mod_cast NeZero.ne n)]
  refine (smul_le_smul_of_nonneg_left he (by positivity : 0 ≤ (Fintype.card K : ℝ))).trans ?_
  rw [smul_smul, mul_comm]
  simpa [Q, Fintype.card_prod] using base_bound n hb

end
end QuantumCDS.Uniform
