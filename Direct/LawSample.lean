import Direct.Defs

/-! Simultaneous one-sided control of finitely many means under a weighted law. -/
namespace ExplicitCDS.Direct
noncomputable section
open Real Finset
open scoped BigOperators

variable {Ω T : Type} [Fintype Ω] [Fintype T] (μ : Law Ω)

private theorem mgf (z : Ω → ℝ) (hz : μ.avg z = 0)
    (hv : (μ.avg fun s => z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (μ.avg fun s => exp (t * z s)) ≤ exp (3 * t^2) := by
  calc
    _ ≤ μ.avg fun s => 1 + t * z s + t^2 * z s ^ 2 := by
      refine μ.avg_mono fun s => ?_
      have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (hb s))).2
      linarith
    _ = 1 + t^2 * (μ.avg fun s => z s ^ 2) := by
      rw [μ.avg_add, μ.avg_add, μ.mul_avg, μ.mul_avg, μ.avg_const, hz, mul_zero, add_zero]
    _ ≤ 3*t^2 + 1 := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_mgf (m : ℕ) (z : Ω → ℝ) (hz : μ.avg z = 0)
    (hv : (μ.avg fun s => z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    ((Law.table (fun _ : Fin m => μ)).avg fun p => exp (t * ∑ i, z (p i))) ≤
      exp (m * (3*t^2)) := by
  have hh := pow_le_pow_left₀
    (sum_nonneg fun s _ => mul_nonneg (μ.nonneg s) (exp_nonneg (t * z s))) (mgf μ z hz hv hb) m
  rw [exp_nat_mul]
  simp only [Law.avg, Law.table, mul_sum, exp_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin m => fun s => μ.mass s * exp (t * z s))]
  simpa only [prod_const, card_univ, Fintype.card_fin] using hh

theorem finite_sample (z : T → Ω → ℝ)
    (hz : ∀ j, μ.avg (z j) = 0) (hv : ∀ j, (μ.avg fun s => z j s ^ 2) ≤ 3)
    {t : ℝ} (ht : 0 < t) (hb : ∀ j s, |t * z j s| ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmul : log (2 + (Fintype.card T : ℝ)) ≤ m * (9*t^2)) :
    ∃ p : Fin m → Ω, ∀ j, (𝔼 i, z j (p i)) ≤ 12*t := by
  let F (p : Fin m → Ω) (j : T) := exp (t * ∑ i, z j (p i))
  let ν := Law.table (fun _ : Fin m => μ)
  have hav : (ν.avg fun p => ∑ j, F p j) ≤ (Fintype.card T : ℝ) * exp (m * (3*t^2)) := by
    rw [ν.avg_sum]
    calc
      _ ≤ ∑ _ : T, exp (m * (3*t^2)) :=
        sum_le_sum fun j _ => product_mgf μ m (z j) (hz j) (hv j) (hb j)
      _ = _ := by simp
  have : Nonempty (Fin m → Ω) := ν.nonempty
  obtain ⟨p, _, hmin⟩ := exists_min_image univ (fun p => ∑ j, F p j) univ_nonempty
  have hp := ((ν.avg_const (∑ j, F p j)).symm.le.trans (ν.avg_mono
    (g := fun r => ∑ j, F r j) (fun r => hmin r (mem_univ r)))).trans hav
  refine ⟨p, fun j => ?_⟩
  have hc : (Fintype.card T : ℝ) ≤ exp (m * (9*t^2)) := by
    calc
      _ ≤ 2 + (Fintype.card T : ℝ) := le_add_of_nonneg_left (by norm_num)
      _ = exp (log (2 + (Fintype.card T : ℝ))) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr hmul
  have hl : F p j ≤ exp (m * (9*t^2) + m * (3*t^2)) := by
    rw [exp_add]
    exact (single_le_sum (f := F p) (fun _ _ => exp_nonneg _) (mem_univ j)).trans
      (hp.trans (mul_le_mul_of_nonneg_right hc (exp_nonneg _)))
  have hx := exp_le_exp.mp hl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith

end
end ExplicitCDS.Direct
