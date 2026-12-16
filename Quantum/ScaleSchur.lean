import Quantum.ScaleDefs
import Quantum.ChoiAlgorithm

/-!
# Weighted estimate on the score

Split an entrywise error at the diagonal in decreasing eigenvalue order.
For either orientation a weighted sum of squares is bounded by the trace
of the marginal times the squared operator norm of the decoder. A positive
square converts this into a bound on the trace pairing.
-/
namespace QuantumCDS.Uniform.Scale
noncomputable section
open Matrix Choi Filter Finset Loss
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mat I}

def weight (w : I → I → ℝ) (B : Mat I) : Mat I := fun i j => w j i * B i j

omit [DecidableEq I] in
theorem weight_score (A B : Mat I) (w : I → I → ℝ) :
    pair A (weight w B) = ∑ i, ∑ j, (A i j * B j i).re * w i j := by
  simp only [pair, weight, Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_comm]

private theorem weighted_square (d : I → ℝ) (R : Mat I) :
    (Rᴴ * D d * R).trace.re = ∑ i, ∑ j, d j * ‖R j i‖ ^ 2 := by
  unfold Matrix.trace
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [D, Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def, mul_right_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re,mul_comm]

private theorem reference_square (d : I → ℝ) (B : Mat I) :
    pair (Bᴴ * B) (D d) = ∑ i, ∑ j, d i * ‖B j i‖ ^ 2 := by
  unfold pair Matrix.trace
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, D, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem square_bound {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (hb : ‖B‖ ≤ 2) {w : I → I → ℝ} {a : ℝ} (hw : ∀ i j, d j * w i j ^ 2 ≤ d i * a^2) :
    ((weight w B)ᴴ * D d * weight w B).trace.re ≤ 8*a^2 := by
  have hp : 0 ≤ D d := (PosSemidef.diagonal (d := fun i => (d i:ℂ)) fun i =>
    by exact ⟨hd i,rfl⟩).nonneg
  have hD : nuclear (D d) = 2 := by
    rw [nuclear_of_nonneg hp,D,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re,hs]
  have hnorm : ‖Bᴴ*B‖ ≤ 4 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg B]
  have hpair := pair_nuclear (Bᴴ*B) (D d)
  rw [hD] at hpair
  calc
    _ ≤ pair (Bᴴ*B) (D d) * a^2 := by
      rw [weighted_square,reference_square,Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [weight,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      linarith [mul_le_mul_of_nonneg_right (hw i j) (sq_nonneg ‖B j i‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem young (ha : 0 ≤ A) (ht : A.trace.re = 1) (R : Mat I) (a : ℝ) :
    2*a*pair A R ≤ (Rᴴ * A * R).trace.re + a^2 := by
  have h := (ha.posSemidef.conjTranspose_mul_mul_same (R - a • (1 : Mat I))).trace_nonneg
  have h0 : 0 ≤ ((R - a • (1 : Mat I))ᴴ * A * (R - a • (1 : Mat I))).trace.re :=
    (Complex.le_def.mp h).1
  have he : (Rᴴ * A).trace.re = (A * R).trace.re := by
    have hh := trace_conjTranspose (A * R)
    rw [conjTranspose_mul,ha.posSemidef.isHermitian.eq] at hh
    rw [hh]
    rfl
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_sub,trace_smul,Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,ht,he] at h0
  unfold pair
  linarith

theorem score_bound {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (ha : 0 ≤ A) (ht : A.trace.re = 1) (hA : A ≤ 2 * D d) (hb : ‖B‖ ≤ 2)
    {w : I → I → ℝ} {a : ℝ} (h : 0 < a) (hw : ∀ i j, d j * w i j ^ 2 ≤ d i * a^2) :
    pair A (weight w B) ≤ 9*a := by
  let R := weight w B
  have h0 := ((sub_nonneg.mpr hA).posSemidef.conjTranspose_mul_mul_same R).trace_nonneg
  rw [two_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, trace_sub,
    trace_add] at h0
  have h1 := (Complex.le_def.mp h0).1
  rw [Complex.zero_re,Complex.sub_re,Complex.add_re] at h1
  have h2 : (Rᴴ * D d * R).trace.re ≤ 8*a^2 := square_bound hd hs hb hw
  change pair A R ≤ _
  apply le_of_mul_le_mul_left _ h
  linarith [young ha ht R a, sq_nonneg a]

theorem symmetric_score_bound {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (ha : 0 ≤ A) (ht : A.trace.re = 1) (hA : A ≤ 2 * D d) (hB : B.IsHermitian) (hb : ‖B‖ ≤ 2)
    {w : I → I → ℝ} {a : ℝ} (h : 0 < a) (hsym : ∀ i j, w i j = w j i)
    (hw : ∀ i j, d j ≤ d i → d j * w i j ^ 2 ≤ d i * a^2) :
    pair A (weight w B) ≤ 18*a := by
  let f (i j : I) := if d j ≤ d i then w i j else 0
  let g (i j : I) := if d j < d i then w i j else 0
  have hf (i j : I) : d j * f i j ^ 2 ≤ d i * a^2 := by
    unfold f
    split
    · exact hw _ _ (by assumption)
    · simpa using mul_nonneg (hd i) (sq_nonneg a)
  have hg (i j : I) : d j * g i j ^ 2 ≤ d i * a^2 := by
    unfold g
    split
    · exact hw _ _ (le_of_lt (by assumption))
    · simpa using mul_nonneg (hd i) (sq_nonneg a)
  have he : weight w B = weight f B + (weight g B)ᴴ := by
    ext i j
    rw [Matrix.add_apply,conjTranspose_apply, weight, weight, weight, star_mul, ← conjTranspose_apply,
      hB.eq, Complex.star_def, Complex.conj_ofReal, mul_comm (B i j)]
    by_cases hji : d i ≤ d j
    · simp [f,g,hji,not_lt.mpr hji]
    · simp [f,g,hji,lt_of_not_ge hji,hsym i j]
  have he' : pair A (weight g B)ᴴ = pair A (weight g B) := by
    have hh := trace_conjTranspose (weight g B * A)
    rw [conjTranspose_mul,ha.posSemidef.isHermitian.eq,trace_mul_comm (weight g B)] at hh
    rw [pair,pair,hh]
    rfl
  rw [he,pair_add',he']
  linarith [score_bound hd hs ha ht hA hb h hf, score_bound hd hs ha ht hA hb h hg]

end
end QuantumCDS.Uniform.Scale
