import Quantum.ProjectionSample

/-!
# Sampling a complex table

Apply the exponential estimate to the signed real and imaginary parts
of all the centered entries. The variance bound is independent of the
clipping threshold, so the number of draws grows quadratically with
inverse precision.
-/
namespace QuantumCDS.Projection
open Finset
open scoped BigOperators
noncomputable section

variable {Ω T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T]

private theorem centered_second (f : Ω → ℝ) :
    (𝔼 s, (f s - 𝔼 r, f r)^2) ≤ 𝔼 s, f s ^ 2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const]
  nlinarith [sq_nonneg (𝔼 r, f r)]

private def project (part neg : Bool) (z : ℂ) : ℝ :=
  let v := if part then z.im else z.re
  if neg then -v else v

private theorem project_abs (part neg : Bool) (z : ℂ) : |project part neg z| ≤ ‖z‖ := by
  cases part <;> cases neg <;> simp only [project, Bool.false_eq_true, ↓reduceIte, abs_neg]
  all_goals first | exact Complex.abs_re_le_norm _ | exact Complex.abs_im_le_norm _

omit [Nonempty Ω] in
private theorem project_expect (part neg : Bool) (z : Ω → ℂ) :
    (𝔼 s, project part neg (z s)) = project part neg (𝔼 s, z s) := by
  cases part <;> cases neg <;>
    simp [project, expect_neg_distrib, Complex.re_expect, Complex.im_expect]

private theorem centered_abs {a : ℝ} (ha : 0 < a) (f : Ω → ℝ) (hf : ∀ s, |f s| ≤ 12/a)
    (s : Ω) : |a/48 * (f s - 𝔼 r, f r)| ≤ 1 := by
  have hb : |𝔼 r, f r| ≤ 12/a :=
    (abs_expect_le _ f).trans (expect_le univ_nonempty fun r _ => hf r)
  rw [abs_mul, abs_of_pos (by positivity : 0 < a/48)]
  calc
    _ ≤ a/48 * (12/a + 12/a) := mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hf s) hb)) (by positivity)
    _ ≤ 1 := by field_simp; linarith

theorem sample_complex (z : T → Ω → ℂ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ j s, ‖z j s‖ ≤ 12/a) (hv : ∀ j, (𝔼 s, ‖z j s‖ ^ 2) ≤ 3)
    {m : ℕ} (hm : 0 < m)
    (hmul : Real.log (2 + 4*(Fintype.card T : ℝ)) ≤ m * a^2/256) :
    ∃ p : Fin m → Ω, ∀ j, ‖(𝔼 s, z j s) - (𝔼 i, z j (p i))‖ ≤ a/2 := by
  let f (k : T × Bool × Bool) (s : Ω) := project k.2.1 k.2.2 (z k.1 s)
  let c (k : T × Bool × Bool) (s : Ω) := f k s - 𝔼 r, f k r
  have hz (k) : (𝔼 s, c k s) = 0 := by
    unfold c
    rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hv' (k) : (𝔼 s, c k s ^ 2) ≤ 3 := by
    apply (centered_second (f k)).trans
    apply le_trans _ (hv k.1)
    exact expect_le_expect fun s _ => sq_le_sq.mpr
      ((project_abs _ _ _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  have hb' (k) (s) : |a/48 * c k s| ≤ 1 :=
    centered_abs ha (f k) (fun r => (project_abs _ _ _).trans (hb k.1 r)) s
  have hd : Real.log (2 + (Fintype.card (T × Bool × Bool) : ℝ)) ≤ m * (9*(a/48)^2) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (Fintype.card T : ℝ) * (2 * 2) = 4 * (Fintype.card T : ℝ) by ring]
    linarith
  obtain ⟨p,hp⟩ := finite_sample c hz hv' (by positivity : 0 < a/48) hb' hm hd
  refine ⟨p, fun j => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  have he (part neg : Bool) :
      project part neg (𝔼 i, z j (p i)) - project part neg (𝔼 s, z j s) ≤ a/4 := by
    have h := hp (j,part,neg)
    simp only [c, f, expect_sub_distrib, Fintype.expect_const] at h
    rw [project_expect part neg (fun i => z j (p i)), project_expect part neg (z j)] at h
    linarith
  have hr : |(𝔼 s, z j s).re - (𝔼 i, z j (p i)).re| ≤ a/4 := by
    have h₀ := he false false
    have h₁ := he false true
    simp only [project, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
    rw [abs_le]
    constructor <;> linarith
  have hi : |(𝔼 s, z j s).im - (𝔼 i, z j (p i)).im| ≤ a/4 := by
    have h₀ := he true false
    have h₁ := he true true
    simp only [project, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
    rw [abs_le]
    constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

end
end QuantumCDS.Projection
