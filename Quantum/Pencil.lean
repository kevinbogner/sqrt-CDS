import Quantum.Tests
import Quantum.LogDet

/-!
# The spectrum of a pair of density matrices

Congruence preserves the number of positive eigenvalues. We use this
fact at every threshold to compare a normalized difference with two
ordinary matrix pencils. The same eigenvalues give the log determinant
difference, so integration can use scalar functions throughout.
-/

namespace QuantumCDS.Tests
noncomputable section
open Matrix Choi QuantumCDS.Uniform Loss
open scoped ComplexOrder MatrixOrder
variable {K : Type} [Fintype K] [DecidableEq K]

/-- On the positive coordinates of the left diagonal, the transported
positive part of the right diagonal has full rank. -/
private theorem positive_count_le {f g : K → ℝ} (M : Mat K)
    (h : D f = M * D g * Mᴴ) :
    Fintype.card {i // 0 < f i} ≤ Fintype.card {i // 0 < g i} := by
  let e : {i // 0 < f i} → K := Subtype.val
  let p := fun i => max (g i) 0
  let q := fun i => p i - g i
  have hp : D p = D g + D q := by
    rw [D_add]
    simp [q]
  have hq : (D q).PosSemidef := PosSemidef.diagonal fun i =>
    Complex.le_def.mpr ⟨sub_nonneg.mpr (le_max_left (g i) 0), rfl⟩
  have hf : ((D f).submatrix e e).PosDef := by
    rw [D, submatrix_diagonal _ _ Subtype.val_injective]
    exact PosDef.diagonal fun i => Complex.lt_def.mpr ⟨i.property, rfl⟩
  have hd : ((M * D p * Mᴴ).submatrix e e).PosDef := by
    rw [hp, Matrix.mul_add, Matrix.add_mul, ← h]
    exact hf.add_posSemidef ((hq.mul_mul_conjTranspose_same M).submatrix e)
  calc
    _ = ((M * D p * Mᴴ).submatrix e e).rank := (rank_of_isUnit _ hd.isUnit).symm
    _ ≤ (M * D p * Mᴴ).rank := rank_submatrix_le _ _ _
    _ ≤ (M * D p).rank := rank_mul_le_left _ _
    _ ≤ (D p).rank := rank_mul_le_right _ _
    _ = _ := by
      rw [D, rank_diagonal]
      apply Fintype.card_congr
      refine Equiv.subtypeEquivRight fun i => ?_
      rw [Complex.ofReal_ne_zero]
      rw [ne_comm, ← (show 0 ≤ p i from le_max_right _ _).lt_iff_ne]
      simp [p]

variable {X Y : Mat K}

private theorem positive_count_diag_le (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f g : K → ℝ) (R : Mat K) (h : diagOf hx f = R * diagOf hy g * Rᴴ) :
    Fintype.card {i // 0 < f i} ≤ Fintype.card {i // 0 < g i} := by
  let U := hx.eigenvectorUnitary.val
  let V := hy.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := hx.eigenvectorUnitary.property.1
  apply positive_count_le (Uᴴ * R * V)
  have he : D f = Uᴴ * diagOf hx f * U := by
    change D f = Uᴴ * (U * D f * Uᴴ) * U
    rw [← mul_assoc Uᴴ, ← mul_assoc Uᴴ U, hu, one_mul, mul_assoc (D f), hu, mul_one]
  rw [he, h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [diagOf, V, mul_assoc]

/-- Sylvester's law of inertia in two chosen orthonormal bases. -/
private theorem positive_count_eq (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f g : K → ℝ) (R L : Mat K) (hl : L * R = 1)
    (h : diagOf hx f = R * diagOf hy g * Rᴴ) :
    (∑ i, if 0 < f i then (1:ℝ) else 0) = ∑ i, if 0 < g i then (1:ℝ) else 0 := by
  rw [Finset.sum_boole, Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_subtype]
  congr 1
  refine le_antisymm (positive_count_diag_le hx hy f g R h)
    (positive_count_diag_le hy hx g f L ?_)
  rw [h, ← mul_assoc, ← mul_assoc, hl, one_mul, mul_assoc, ← conjTranspose_mul, hl,
    conjTranspose_one, mul_one]

private theorem diag_sub_const (hx : X.IsHermitian) (f : K → ℝ) (t : ℝ) :
    diagOf hx (fun i => f i - t) = diagOf hx f - t • (1 : Mat K) := by
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul, ← diag_one hx, Uniform.diag_smul, Uniform.diag_add]
  simp [sub_eq_add_neg]

/-- Count a single signed tail, after translating each spectrum by its threshold. -/
private theorem tail_count (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f : K → ℝ) (t u : ℝ) (R L : Mat K) (hl : L * R = 1)
    (h : diagOf hx f - t • (1 : Mat K) = R * (Y - (t*u) • (1 : Mat K)) * Rᴴ) :
    (∑ i, if t * u < hy.eigenvalues i then (1:ℝ) else 0) =
      ∑ i, if t < f i then (1:ℝ) else 0 := by
  have he := positive_count_eq hx hy (fun i => f i - t) (fun i => hy.eigenvalues i - t*u)
    R L hl (by rw [diag_sub_const, diag_sub_const, diag_self, h])
  simpa only [sub_pos] using he.symm

private theorem diag_positive (hx : X.IsHermitian) (f : K → ℝ)
    (hp : (diagOf hx f).PosDef) (i : K) : 0 < f i := by
  let U := hx.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := hx.eigenvectorUnitary.property.1
  have hi : Function.Injective U.mulVec :=
    mulVec_injective_of_isUnit (isUnit_of_mul_isUnit_right (show IsUnit (Uᴴ * U) by rw [hu]; simp))
  have hd := hp.conjTranspose_mul_mul_same hi
  change (Uᴴ * (U * D f * Uᴴ) * U).PosDef at hd
  rw [← mul_assoc Uᴴ, ← mul_assoc Uᴴ U, hu, one_mul, mul_assoc (D f), hu, mul_one] at hd
  exact (Complex.lt_def.mp (posDef_diagonal_iff.mp hd i)).1

private theorem shifted_log_diag (hx : X.IsHermitian) {P A R : Mat K}
    (hp : 0 ≤ P) (ha : 0 ≤ A) {u : ℝ} (hu : 0 < u)
    (hs : R * (P + u • (1 : Mat K)) * R = 1) (hr : Rᴴ = R)
    (f : K → ℝ) (h : diagOf hx f = R * (A + u • (1 : Mat K)) * R) :
    (∀ i, 0 < f i) ∧ shifted P u - shifted A u = -(∑ i, Real.log (f i)) := by
  have hi : Function.Injective R.mulVec :=
    mulVec_injective_of_isUnit (isUnit_of_mul_isUnit_right (show
      IsUnit (R * (P + u • (1 : Mat K)) * R) by rw [hs]; simp))
  have hd : (A + u • (1 : Mat K)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul hu).add_posSemidef ha.posSemidef
  have hf : ∀ i, 0 < f i := by
    apply diag_positive hx
    rw [h]
    simpa only [hr] using hd.conjTranspose_mul_mul_same hi
  exact ⟨hf, by rw [logDet_ratio hp ha hu _ hs, ← h, logDet_diag hx f hf]⟩

variable {A B : Matrix K K ℂ}

private theorem count_one_side (hx : X.IsHermitian) (ha : density A) (hb : density B)
    {R : Mat K} {u : ℝ} (hs : R * (mid A B + u • (1 : Mat K)) * R = 1) (hr : Rᴴ = R)
    (f : K → ℝ) (hf : diagOf hx f = R * diff A B * R) (t : ℝ) :
    count A B u t = ∑ i, if t < f i then (1:ℝ) else 0 := by
  have hd : (diff A B).IsHermitian :=
    (ha.1.isHermitian.sub hb.1.isHermitian).smul (star_trivial _)
  have hm : (mid A B).IsHermitian :=
    (ha.1.isHermitian.add hb.1.isHermitian).smul (star_trivial _)
  have hy : (pencil A B t).IsHermitian := hd.sub (hm.smul (star_trivial _))
  rw [count, dite_eq_left hy]
  refine tail_count hx hy f t u _ _ hs ?_
  have he : pencil A B t - (t*u) • (1 : Mat K) =
      diff A B - t • (mid A B + u • (1 : Mat K)) := by
    rw [pencil, smul_add, smul_smul, ← sub_sub]
  rw [hr, he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hs, hf]

/-- One spectrum gives both the logarithmic gap and the number of
eigenvalues beyond each of the two opposite thresholds. -/
theorem pencil_spectrum (ha : density A) (hb : density B) {u : ℝ} (hu : 0 < u) :
    ∃ f : K → ℝ, (∀ i, |f i| < 1) ∧
      Uniform.shifted (mid A B) u - (Uniform.shifted A u + Uniform.shifted B u)/2 =
        (∑ i, -Real.log (1 - (f i)^2)/2) ∧
      ∀ t : ℝ, 0 < t → t < 1 → count A B u t + count B A u t =
        ∑ i, if t < |f i| then (1:ℝ) else 0 := by
  have hp : 0 ≤ mid A B := ((ha.1.add hb.1).smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg
  let R := rad (mid A B) u
  have hr : Rᴴ = R := rad_star hp.posSemidef.isHermitian u
  have hs : R * (mid A B + u • (1 : Mat K)) * R = 1 := rad_shift hp hu
  have hd : (diff A B).IsHermitian :=
    (ha.1.isHermitian.sub hb.1.isHermitian).smul (star_trivial _)
  let N := R * diff A B * R
  have hn : N.IsHermitian := by
    change Nᴴ = N
    rw [show N = R * diff A B * R from rfl, conjTranspose_mul, conjTranspose_mul,
      hr, hd.eq, mul_assoc]
  let f := hn.eigenvalues
  have hf : diagOf hn f = R * diff A B * R := diag_self hn
  have hf' : diagOf hn (fun i => -f i) = R * diff B A * R := by
    have hg : diff B A = -diff A B := by rw [diff, diff, ← smul_neg, neg_sub]
    rw [hg, Matrix.mul_neg, Matrix.neg_mul, ← hf]
    simpa only [neg_one_smul, neg_one_mul] using (Uniform.diag_smul hn (-1) f).symm
  have h₀ : mid A B + diff A B = A := by unfold mid diff; module
  have h₁ : mid A B + diff B A = B := by unfold mid diff; module
  have he₀ : diagOf hn (fun i => 1 + f i) = R * (A + u • (1 : Mat K)) * R := by
    have ha' : A + u • (1 : Mat K) = mid A B + u • (1 : Mat K) + diff A B := by
      rw [add_right_comm, h₀]
    rw [ha', Matrix.mul_add, Matrix.add_mul, hs, ← Uniform.diag_add, Uniform.diag_one, hf]
  have he₁ : diagOf hn (fun i => 1 + -f i) = R * (B + u • (1 : Mat K)) * R := by
    have hb' : B + u • (1 : Mat K) = mid A B + u • (1 : Mat K) + diff B A := by
      rw [add_right_comm, h₁]
    rw [hb', Matrix.mul_add, Matrix.add_mul, hs, ← Uniform.diag_add, Uniform.diag_one, hf']
  obtain ⟨hl, el⟩ := shifted_log_diag hn hp ha.1.nonneg hu hs hr _ he₀
  obtain ⟨hr', er⟩ := shifted_log_diag hn hp hb.1.nonneg hu hs hr _ he₁
  refine ⟨f, fun i => abs_lt.mpr ⟨by linarith [hl i], by linarith [hr' i]⟩, ?_, ?_⟩
  · have he (i : K) : Real.log (1 - (f i)^2) =
        Real.log (1 + f i) + Real.log (1 + -f i) := by
      rw [show 1 - (f i)^2 = (1 + f i)*(1 + -f i) by ring, Real.log_mul
        (hl i).ne' (hr' i).ne']
    simp only [he, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    linarith
  · intro t ht _
    have hs' : R * (mid B A + u • (1 : Mat K)) * R = 1 := by
      rw [show mid B A = mid A B by rw [mid, mid, add_comm B A]]
      exact hs
    rw [count_one_side hn ha hb hs hr f hf, count_one_side hn hb ha hs' hr _ hf',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (f i) with hi | hi
    · rw [abs_of_nonneg hi, ite_eq_right (by linarith : ¬t < -f i), add_zero]
    · rw [abs_of_nonpos hi, ite_eq_right (by linarith : ¬t < f i), zero_add]

end
end QuantumCDS.Tests
