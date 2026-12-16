import Mathlib

/-!
# A finite sampling estimate

For a family of bounded random variables, the mean exponential of the sum
of m independent draws is the m-th power of the one-draw mean. A single
sample therefore controls all the empirical means simultaneously.
-/
namespace QuantumCDS.Projection
open Finset
open scoped BigOperators

variable {Ω T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T]

private theorem mgf (z : Ω → ℝ) (hz : 𝔼 s, z s = 0)
    (hv : (𝔼 s, z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (𝔼 s, Real.exp (t * z s)) ≤ Real.exp (3 * t^2) := by
  calc
    _ ≤ 𝔼 s, (1 + t * z s + t^2 * z s ^ 2) := by
      refine expect_le_expect fun s _ => ?_
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb s))).2
      linarith
    _ = 1 + t^2 * (𝔼 s, z s ^ 2) := by
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
        Fintype.expect_const, hz, mul_zero, add_zero]
    _ ≤ 3*t^2 + 1 := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_mgf (m : ℕ) (z : Ω → ℝ) (hz : 𝔼 s, z s = 0)
    (hv : (𝔼 s, z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (𝔼 p : Fin m → Ω, Real.exp (t * ∑ i, z (p i))) ≤ Real.exp (m * (3*t^2)) := by
  have hh := pow_le_pow_left₀
    (expect_nonneg fun s _ => Real.exp_nonneg (t * z s)) (mgf z hz hv hb) m
  rw [expect_pow, Fintype.piFinset_univ] at hh
  simp only [mul_sum, Real.exp_sum, Real.exp_nat_mul]
  exact hh

theorem finite_sample (z : T → Ω → ℝ)
    (hz : ∀ j, (𝔼 s, z j s) = 0) (hv : ∀ j, (𝔼 s, z j s ^ 2) ≤ 3)
    {t : ℝ} (ht : 0 < t) (hb : ∀ j s, |t * z j s| ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmul : Real.log (2 + (Fintype.card T : ℝ)) ≤ m * (9*t^2)) :
    ∃ p : Fin m → Ω, ∀ j, (𝔼 i, z j (p i)) ≤ 12*t := by
  let F (p : Fin m → Ω) (j : T) := Real.exp (t * ∑ i, z j (p i))
  have hav : (𝔼 p, ∑ j, F p j) ≤ (Fintype.card T : ℝ) * Real.exp (m * (3*t^2)) := by
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _ : T, Real.exp (m * (3*t^2)) :=
        sum_le_sum fun j _ => product_mgf m (z j) (hz j) (hv j) (hb j)
      _ = _ := by simp
  obtain ⟨p, _, hp⟩ := exists_le_of_expect_le univ_nonempty hav
  refine ⟨p, fun j => ?_⟩
  have hc : (Fintype.card T : ℝ) ≤ Real.exp (m * (9*t^2)) := by
    calc
      _ ≤ 2 + (Fintype.card T : ℝ) := le_add_of_nonneg_left (by norm_num)
      _ = Real.exp (Real.log (2 + (Fintype.card T : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hmul
  have hl : F p j ≤ Real.exp (m * (9*t^2) + m * (3*t^2)) := by
    rw [Real.exp_add]
    exact (single_le_sum (f := F p) (fun _ _ => Real.exp_nonneg _) (mem_univ j)).trans
      (hp.trans (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)))
  have hx := Real.exp_le_exp.mp hl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith

end QuantumCDS.Projection
