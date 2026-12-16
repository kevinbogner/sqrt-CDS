import Quantum.EstimateDyadic
import Quantum.Deficit
import Quantum.LossTensor
import Quantum.ProjectionNuclear

/-!
# Splitting a density matrix simultaneously at all scales

The spectral projections only enter the proof. The actual estimator has
no dependence on these projections or on the eigenbasis of the input.
-/

namespace QuantumCDS.Estimate
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def sqSize (M : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

def scale (P : Matrix I I ℂ) := (Fintype.card I : ℂ) • P

structure Split (m : ℕ) (P : Matrix I I ℂ) where
  small : Fin m → Matrix I I ℂ
  large : Fin m → Matrix I I ℂ
  avg : Fin m → ℝ
  split : ∀ j, small j + large j = scale P
  trace : ∀ j, (small j).trace = (Fintype.card I : ℂ) * (avg j : ℂ)
  low : (∑ j, sqSize (small j) / 2^j.val) ≤ 2 * Fintype.card I
  high : (∑ j, Real.sqrt (2^j.val) * loss (large j)) ≤ 24/7
  round : |(m - ∑ j, avg j) - deficit P| ≤ 7/4

lemma size_unitary {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (M : Matrix I I ℂ) :
    sqSize (U * M * Uᴴ) = sqSize M := by
  rw [sqSize, sqSize, ← singular_sum_sq, ← singular_sum_sq,
    singular_unitary hu (by rw [conjTranspose_conjTranspose, hu])]

def build (U : Matrix I I ℂ) (s : I → ℝ) := U * Loss.D s * Uᴴ

private lemma sums_build {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) (f : ℝ → ℝ) :
    (∑ i, f (singular (build U s) i)) = ∑ i, f (s i) := by
  rw [build, singular_unitary hu (by rw [conjTranspose_conjTranspose, hu])]
  apply Loss.sum_singular_of_gram (U := 1) (by simp) hs
  rw [mul_one, Loss.D_star, Loss.D_mul]
  simp [sq]

lemma nuclear_density {P : Matrix I I ℂ} (hp : density P) : nuclear P = 1 := by
  let U : Matrix I I ℂ := hp.1.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hb : P = build U hp.1.isHermitian.eigenvalues := hp.1.isHermitian.spectral_theorem
  have h := sums_build hu hp.1.eigenvalues_nonneg id
  rw [← hb] at h
  exact h.trans (spectrum_sum hp.1 hp.2)

private lemma build_trace {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (s : I → ℝ) :
    (build U s).trace = (↑(∑ i, s i) : ℂ) := by
  rw [build, trace_mul_cycle, hu, one_mul, Loss.D, trace_diagonal, Complex.ofReal_sum]

private lemma size_build {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) :
    sqSize (build U s) = ∑ i, s i ^ 2 := by
  rw [sqSize, ← singular_sum_sq]
  exact sums_build hu hs (fun x => x ^ 2)

private lemma loss_build {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) :
    loss (build U s) = (∑ i, Real.sqrt (s i)) / Fintype.card I := by
  rw [loss, sums_build hu hs]

omit [DecidableEq I] in
private lemma round_error {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hm : ∀ i, s i ≤ 2 ^ m)
    (ht : ∑ i, s i = (Fintype.card I : ℝ)) [Nonempty I] :
    |((m:ℝ) - ∑ j : Fin m, (∑ i, low (s i) j.val) / Fintype.card I) -
      (∑ i, s i * Real.logb 2 (s i)) / Fintype.card I| ≤ 7/4 := by
  have hd : (0:ℝ) < Fintype.card I := by positivity
  have he (j : Fin m) : (∑ i, low (s i) j.val) / Fintype.card I =
      1 - (∑ i, high (s i) j.val) / Fintype.card I := by
    apply eq_sub_of_add_eq
    rw [← add_div, ← sum_add_distrib, div_eq_iff hd.ne', one_mul]
    simpa only [low_add_high] using ht
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_sub_cancel, ← sum_div]
  rw [sum_comm, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have hl (i : I) := rounded (hs i) (hm i)
  have he' (i : I) : ∑ j : Fin m, high (s i) j.val = ∑ j ∈ range m, high (s i) j :=
    Fin.sum_univ_eq_sum_range _ _
  simp only [he']
  rw [abs_of_nonneg (sub_nonneg.mpr (sum_le_sum (fun i _ => (hl i).1)))]
  have hu := sum_le_sum (s := univ) (fun i _ => (hl i).2)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht] at hu
  linarith

lemma split_exists {P : Matrix I I ℂ} (hp : density P) (hb : boundedSpectrum P m) :
    Nonempty (Split m P) := by
  have := hp.nonempty
  have hd : (0:ℝ) < Fintype.card I := by positivity
  let U : Matrix I I ℂ := hp.1.isHermitian.eigenvectorUnitary
  let s := fun i => (Fintype.card I : ℝ) * hp.1.isHermitian.eigenvalues i
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hs : ∀ i, 0 ≤ s i := fun i => mul_nonneg hd.le (hp.1.eigenvalues_nonneg i)
  have hm : ∀ i, s i ≤ 2 ^ m := fun i => by simpa [s] using hb.eigen hp.1 i
  have ht : ∑ i, s i = (Fintype.card I : ℝ) := by
    rw [show (∑ i, s i) = _ from (mul_sum _ _ _).symm, spectrum_sum hp.1 hp.2, mul_one]
  let l := fun (j : Fin m) i => low (s i) j.val
  let r := fun (j : Fin m) i => high (s i) j.val
  have hl j i : 0 ≤ l j i := low_nonneg (hs i) _
  have hr j i : 0 ≤ r j i := high_nonneg (hs i) _
  refine ⟨⟨fun j => build U (l j), fun j => build U (r j),
    fun j => (∑ i, l j i) / Fintype.card I, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have he : P = build U hp.1.isHermitian.eigenvalues := hp.1.isHermitian.spectral_theorem
    rw [build, build, ← add_mul, ← mul_add, Loss.D_add, scale, he, build,
      ← smul_mul_assoc, ← mul_smul_comm]
    simp only [l, r, low_add_high, s, Loss.D, ← diagonal_smul,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    rfl
  · intro j
    rw [build_trace hu, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ (by positivity)]
  · simp only [size_build hu (hl _), l, sum_div]
    rw [sum_comm]
    simpa only [← mul_sum, ht] using sum_le_sum (s := univ) (fun i _ => low_bound (hs i) (hm i))
  · simp only [loss_build hu (hr _), r, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [div_le_iff₀ hd, sum_comm]
    simpa only [← mul_sum, ht] using sum_le_sum (s := univ) (fun i _ => high_bound (hs i) m)
  · have he : deficit P = (∑ i, s i * Real.logb 2 (s i)) / Fintype.card I := by
      rw [hp.deficit_eq, eq_div_iff hd.ne', mul_comm, mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [he]
    exact round_error hs hm ht

end
end QuantumCDS.Estimate
