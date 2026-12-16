import Quantum.EstimateSpectrum

/-!
# Second moments of finite independent samples

Coordinates of a uniform random function are independent. We split
off a single coordinate by an equivalence of finite types, obtaining
the vanishing cross terms for centered complex-valued functions.
-/

namespace QuantumCDS.Estimate
open Matrix Finset
open scoped BigOperators ComplexConjugate
noncomputable section

variable {J R : Type} [Fintype J] [DecidableEq J] [Fintype R] [Nonempty R]

omit [Nonempty R] in
private lemma cross (i j : J) (f g : R → ℂ) (hg : 𝔼 r, g r = 0) (h : i ≠ j) :
    (𝔼 w : J → R, f (w i) * g (w j)) = 0 := by
  let G := fun p : R × ({ k // k ≠ j } → R) => f (p.2 ⟨i,h⟩) * g p.1
  rw [Fintype.expect_equiv (Equiv.funSplitAt j R) (fun w => f (w i) * g (w j)) G (fun _ => rfl),
    ← univ_product_univ, expect_product, expect_comm]
  simp [G, ← mul_expect, hg]

private lemma single (i : J) (f : R → ℂ) :
    (𝔼 w : J → R, f (w i)) = 𝔼 r, f r := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i R) (fun w => f (w i)) (fun p => f p.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp

private lemma independent (f : J → R → ℂ) (hf : ∀ i, 𝔼 r, f i r = 0) :
    (𝔼 w : J → R, ‖∑ j, f j (w j)‖ ^ 2) = ∑ j, 𝔼 r, ‖f j r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_sum]
  simp_rw [sum_mul, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · exact single i (fun r => conj (f i r) * f i r)
  · intro j _ h
    exact cross i j (fun r => conj (f i r)) (f j) (hf j) (Ne.symm h)
  · simp

lemma variance_le (f : R → ℂ) {a : ℂ} (ha : 𝔼 r, f r = a) :
    (𝔼 r, ‖f r - a‖^2) ≤ 𝔼 r, ‖f r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_sub, expect_sub_distrib, expect_add_distrib,
    Fintype.expect_const, ← mul_expect, ← Complex.re_expect, ← expect_mul, ha,
    Complex.mul_conj, Complex.ofReal_re]
  linarith [Complex.normSq_nonneg a]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma independent_size (f : J → R → Matrix I I ℂ)
    (hf : ∀ j x y, 𝔼 r, f j r x y = 0) :
    (𝔼 w : J → R, sqSize (∑ j, f j (w j))) = ∑ j, 𝔼 r, sqSize (f j r) := by
  unfold sqSize
  simp only [Matrix.sum_apply, expect_sum_comm]
  calc
    _ = ∑ x, ∑ y, ∑ j, 𝔼 r, ‖f j r x y‖^2 := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        independent (fun j r => f j r x y) (fun j => hf j x y)
    _ = _ := by
      simp_rw [sum_comm (f := fun y j => 𝔼 r, ‖f j r _ y‖ ^ 2)]
      rw [sum_comm]

omit [DecidableEq I] in
lemma size_smul (c : ℂ) (M : Matrix I I ℂ) : sqSize (c • M) = ‖c‖ ^ 2 * sqSize M := by
  simp [sqSize, Matrix.smul_apply, mul_pow, mul_sum]

/-- A tangent upper bound chosen to make the average estimate a rational
calculation once the normalized second moment is at most two. -/
private lemma tangent [Nonempty I] (M : Matrix I I ℂ) :
    loss M ≤ 9/10 + (125/864 / Fintype.card I) * sqSize M := by
  have hd : (0 : ℝ) < Fintype.card I := by positivity
  let v := nuclear M / Fintype.card I
  have hx : loss M ^ 2 ≤ v := by
    refine (pow_le_pow_left₀ (loss_nonneg M) (loss_le_sqrt_nuclear_div M) 2).trans_eq ?_
    exact Real.sq_sqrt (div_nonneg (nuclear_nonneg M) hd.le)
  have hv : v ^ 2 ≤ sqSize M / Fintype.card I := by
    unfold v
    rw [div_pow, sq (Fintype.card I : ℝ), div_le_div_iff₀ (by positivity) hd, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd.le
    rw [mul_comm]
    exact nuclear_sq_le M
  have hlin : loss M ≤ 9/10 + 125/864 * (sqSize M / Fintype.card I) := by
    linarith only [hx, hv, sq_nonneg (loss M - 6/5), sq_nonneg (v - 36/25)]
  convert hlin using 1
  ring

lemma average_loss [Nonempty I] (M : R → Matrix I I ℂ)
    (h : (𝔼 r, sqSize (M r)) ≤ 2 * Fintype.card I) : (𝔼 r, loss (M r)) ≤ 6/5 := by
  have hd : (0 : ℝ) < Fintype.card I := by positivity
  refine (expect_le_expect (s := univ) (fun r _ => tangent (M r))).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
  field_simp
  norm_num

end
end QuantumCDS.Estimate
