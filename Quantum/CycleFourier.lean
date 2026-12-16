import Quantum.Resolvent

/-!
# The highest Fourier coefficient of a matrix power

Use a common phase on all edges. At frequency n the only surviving
terms of degree n have either all forward or all backward factors.
The recursion keeps their order and never commutes two matrices.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable {N : ℕ} {ζ : ℂ}

theorem phase_norm (h : IsPrimitiveRoot ζ N) (hn : 0 < N) (j : ℕ) : ‖ζ^j‖ = 1 := by
  have he : ‖ζ‖^N = 1 := by rw [← norm_pow, h.pow_eq_one, norm_one]
  have hw : ‖ζ‖ = 1 := by
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by rwa [one_pow])
  rw [norm_pow,hw,one_pow]

private theorem phase_sum (h : IsPrimitiveRoot ζ N) {k : ℕ} (hk : k ≤ N) (hn : 0 < N) :
    (∑ j ∈ range N, (ζ^j)^k) =
      (if k = 0 then (N:ℂ) else 0) + (if k = N then (N:ℂ) else 0) := by
  by_cases hk0 : k = 0
  · simp [hk0, Ne.symm hn.ne']
  by_cases he : k = N
  · subst k
    have hu (j : ℕ) : (ζ^j)^N = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow]
    simp [hu,hn.ne']
  simp only [hk0,he,↓reduceIte,add_zero]
  have hz : ζ ^ k ≠ 1 := h.pow_ne_one_of_pos_of_lt hk0 (lt_of_le_of_ne hk he)
  apply (mul_left_injective₀ (sub_ne_zero.mpr hz))
  simp only [zero_mul]
  have hs : (∑ j ∈ range N, (ζ ^ j) ^ k) = ∑ j ∈ range N, (ζ^k)^j :=
    sum_congr rfl fun _ _ => by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [hs,geom_sum_mul,← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow,sub_self]

variable [DecidableEq K]

def sym (z : ℂ) (A B : Mat K) := z • A + star z • B

private def harmonic (N : ℕ) (ζ : ℂ) (A B : Mat K) (m k : ℕ) :=
  ∑ j ∈ range N, ((ζ^j)^k : ℂ) • (sym (ζ^j) A B)^m

private theorem harmonic_step (h : IsPrimitiveRoot ζ N) (hn : 0 < N)
    (A B : Mat K) (m k : ℕ) :
    harmonic N ζ A B (m+1) (k+1) =
      harmonic N ζ A B m (k+2) * A + harmonic N ζ A B m k * B := by
  unfold harmonic
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hunit : ζ^j * star (ζ^j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm h hn, one_pow,
      Complex.ofReal_one]
  rw [pow_succ (sym _ _ _), sym, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    smul_add, smul_smul, smul_smul, ← pow_succ, pow_succ (ζ^j) k, mul_assoc, hunit,
    mul_one, Matrix.smul_mul, Matrix.smul_mul]

private theorem harmonic_eval (h : IsPrimitiveRoot ζ N) (hn : 0 < N)
    (A B : Mat K) (m k : ℕ) (hl : m ≤ k) (hu : k+m ≤ N) :
    harmonic N ζ A B m k = (if k+m = N then (N:ℂ) • A^m else 0) +
      (if k=m then (N:ℂ) • B^m else 0) := by
  induction m generalizing k with
  | zero =>
    simp only [harmonic,pow_zero,← sum_smul,phase_sum h (by omega : k ≤ N) hn,
      add_smul,ite_smul,zero_smul,Nat.add_zero,add_comm]
  | succ m ih =>
    obtain _|k := k
    · omega
    rw [harmonic_step h hn, ih (k+2) (by omega) (by omega), ih k (by omega) (by omega)]
    have hi : k+2 ≠ m := by omega
    have hj : k+m ≠ N := by omega
    have he : k+2+m = k+1+(m+1) := by omega
    simp only [hi,hj,he,Nat.succ.injEq,↓reduceIte,add_zero,zero_add,ite_mul,zero_mul,
      Matrix.smul_mul, ← pow_succ]

theorem fourier_trace {n : ℕ} (h : IsPrimitiveRoot ζ (2*n)) (hn : 0 < n) (A : Mat K) :
    (∑ j ∈ range (2*n), ((ζ^j)^n).re *
      (((1/2:ℝ) • sym (ζ^j) A Aᴴ)^n).trace.re) =
      ((1/2:ℝ)^n * (4*n)) * (A^n).trace.re := by
  have he := harmonic_eval h (by omega) A Aᴴ n n le_rfl (by omega)
  simp only [show n+n = 2*n by omega, ite_true, harmonic] at he
  have he' := congrArg (fun M : Mat K => M.trace.re) he
  have hi (j : ℕ) : ((ζ^j)^n).im = 0 := by
    have hs : ((ζ^j)^n)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm n, ← pow_mul, Nat.mul_comm j, pow_mul, h.pow_eq_one, one_pow]
    rcases sq_eq_one_iff.mp hs with hh|hh <;> simp [hh]
  simp only [trace_sum,trace_smul,trace_add, Complex.re_sum, smul_eq_mul, Complex.mul_re,
    hi, Complex.add_re, ← conjTranspose_pow, trace_conjTranspose, Complex.star_def,
    Complex.conj_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at he'
  simp only [smul_pow, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  conv_lhs => arg 2; ext j; rw [mul_left_comm]
  rw [← mul_sum, he']
  push_cast
  ring

end
end QuantumCDS.Uniform
