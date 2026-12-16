import Quantum.ChoiPair
import Quantum.Radial

/-!
# Optimal binary measurement of a traceless Hermitian matrix

The projector onto the positive eigenspace maximizes the trace pairing.
For a traceless matrix the positive eigenvalues sum to half the nuclear
norm.
-/
namespace QuantumCDS.Helstrom
noncomputable section
open Matrix Choi QuantumCDS.Uniform Loss Finset
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A : Mat K}

theorem nuclear_hermitian (ha : A.IsHermitian) :
    nuclear A = ∑ i, |ha.eigenvalues i| := by
  let V := ha.eigenvectorUnitary.val
  have hu : V * Vᴴ = 1 := ha.eigenvectorUnitary.property.2
  have hv : Vᴴ * V = 1 := ha.eigenvectorUnitary.property.1
  have he : A * V = V * D ha.eigenvalues := by
    conv_lhs => arg 1; rw [← diag_self ha]
    rw [diagOf,mul_assoc,hv,mul_one]
  have hg : (A*V)ᴴ * (A*V) = D (fun i => |ha.eigenvalues i| ^ 2) := by
    rw [he,conjTranspose_mul,D_star,mul_assoc,← mul_assoc Vᴴ,hv,one_mul,D_mul]
    simp only [sq_abs,← pow_two]
  exact sum_singular_of_gram hu (fun i => abs_nonneg (ha.eigenvalues i)) hg id

theorem positive_mass (ha : A.IsHermitian) (ht : A.trace = 0) :
    (diagOf ha (fun i => max (ha.eigenvalues i) 0)).trace.re = nuclear A / 2 := by
  have he : (∑ i, ha.eigenvalues i) = 0 := by rw [← trace_sum_eigs ha,ht,Complex.zero_re]
  rw [nuclear_hermitian ha,diag_trace,Complex.ofReal_re,eq_div_iff (by norm_num)]
  conv_rhs => rw [← add_zero (∑ i, |ha.eigenvalues i|),← he, ← sum_add_distrib]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (ha.eigenvalues i) 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]; ring
  · rw [max_eq_left h,abs_of_nonneg h]; ring

theorem upper (ha : A.IsHermitian) (ht : A.trace = 0)
    {F : Mat K} (hf : 0 ≤ F) (hf' : F ≤ 1) : pair A F ≤ nuclear A / 2 := by
  let p := fun i => max (ha.eigenvalues i) 0
  have hp := diag_nn ha p (fun i => le_max_right _ _)
  have he : A ≤ diagOf ha p := by
    have hh := diag_nn ha (fun i => p i - ha.eigenvalues i)
      (fun _ => sub_nonneg.mpr (le_max_left _ _))
    apply le_trans (le_add_of_nonneg_right hh)
    conv_lhs => arg 1; rw [← diag_self ha]
    rw [Uniform.diag_add]
    simp only [add_sub_cancel,le_refl]
  rw [Choi.pair_comm]
  exact (pair_mono hf he).trans ((Choi.pair_comm F _).trans_le ((pair_mono hp hf').trans_eq
    ((pair_one _).trans (positive_mass ha ht))))

theorem attain (ha : A.IsHermitian) (ht : A.trace = 0) :
    ∃ F : Mat K, 0 ≤ F ∧ F ≤ 1 ∧ pair A F = nuclear A / 2 := by
  let f (i : K) : ℝ := if 0 < ha.eigenvalues i then 1 else 0
  have hf (i : K) : f i ∈ Set.Icc (0:ℝ) 1 := by unfold f; split <;> simp
  refine ⟨diagOf ha f, diag_nn ha _ (fun i => (hf i).1), ?_, ?_⟩
  · have hn := diag_nn ha (fun i => 1-f i) (fun i => sub_nonneg.mpr (hf i).2)
    apply le_trans (le_add_of_nonneg_right hn)
    rw [Uniform.diag_add]
    simpa only [add_sub_cancel] using (Uniform.diag_one ha).le
  · have he : A * diagOf ha f = diagOf ha (fun i => max (ha.eigenvalues i) 0) := by
      conv_lhs => arg 1; rw [← diag_self ha]
      rw [diag_mul]
      congr 1
      funext i
      unfold f
      split
      next h => rw [mul_one,max_eq_left h.le]
      next h => rw [mul_zero,max_eq_right (not_lt.mp h)]
    rw [pair,he,positive_mass ha ht]

end
end QuantumCDS.Helstrom
