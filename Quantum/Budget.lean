import Quantum.Analytic

/-! # Absorbing the logarithmic overhead and charging the two costs -/

namespace QuantumCDS
noncomputable section
open Real Filter

theorem budget_scale (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : Scale n (budget n u) := by
  have hh : 0 ≤ Real.logb 2 ((n:ℝ)+2) := logb_nonneg (by norm_num) (by linarith)
  unfold budget Scale
  constructor <;> linarith

theorem overhead_small {δ : ℝ} (hd : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 + Real.logb 2 ((n:ℝ)+2) ≤ δ * Real.sqrt n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show 0 < δ * Real.log 2 / 4 by positivity)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.1 he
  obtain ⟨k,hk⟩ := exists_nat_ge x₀
  refine ⟨max 1 k, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
  have hn2 : x₀ ≤ (n:ℝ)+2 := by
    have := hk.trans (Nat.cast_le.mpr (le_of_max_le_right hn))
    linarith
  have h := h₀ _ hn2
  have hlog := Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ (n:ℝ)+2)
  simp only [Real.norm_eq_abs, abs_of_pos (hl.trans_le hlog), ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hs : Real.sqrt ((n:ℝ)+2) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [Real.logb, ← le_sub_iff_add_le', div_le_iff₀ hl]
  linarith

def CostBound (cost : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U]
    [Fintype V], ℝ) : Prop :=
  ∀ g : ℝ, 0 < g → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ |bias (optimal w e)| → d * Real.sqrt n ≤ cost L R U V

theorem cost_bound (hr : RecoveryBound)
    (cost : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U] [Fintype V], ℝ)
    (hnn : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U] [Fintype V],
      0 ≤ cost L R U V) (hp : Preparation cost) : CostBound cost := by
  intro g hg
  let η := min (g/2) (1/20)
  obtain ⟨c,hc,H⟩ := hp η (by unfold η; positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨d,hd,m,hrec⟩ := hr (g/2) c (by positivity) hc
  obtain ⟨k,hk⟩ := overhead_small (δ := d/2) (by positivity)
  refine ⟨d/2, by positivity, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨A,B,_,_,_,_,M,hm,hgood⟩ := H n L R X Y U V w e
  have hst := bias_lipschitz hgood
  have htest : g / 2 ≤ |bias (fun x y => best (M x y))| := by
    have := abs_sub_abs_le_abs_sub (bias (optimal w e)) (bias (fun x y => best (M x y)))
    rw [abs_sub_comm] at hst
    linarith only [h, this, hst, show η ≤ g / 2 from min_le_left _ _]
  have hl := hrec n (le_of_max_le_right hn) _ (budget_scale n (hnn L R U V)) A B M hm htest
  unfold budget at hl
  linarith only [hl, hk n (le_of_max_le_left hn)]

theorem log_card_nonneg (I : Type) [Fintype I] : 0 ≤ logb 2 (Fintype.card I) := by
  by_cases h : Fintype.card I = 0
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h)

theorem dimension_of_recovery (hr : RecoveryBound)
    (hp : PriorPreparation) (hm : MessagePreparation) : DimensionBound := by
  intro g hg
  obtain ⟨a,ha,k,hk⟩ := cost_bound hr (fun L R _ _ => width L R)
    (fun L R _ _ _ _ _ _ => le_min (log_card_nonneg L) (log_card_nonneg R)) hp g hg
  obtain ⟨b,hb,m,hm'⟩ := cost_bound hr (fun _ _ U V => communication U V)
    (fun _ _ U V _ _ _ _ => add_nonneg (log_card_nonneg U) (log_card_nonneg V)) hm g hg
  refine ⟨min a b, lt_min ha hb, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)).trans
            (hk n (le_of_max_le_left hn) L R X Y U V w e h),
         (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)).trans
            (hm' n (le_of_max_le_right hn) L R X Y U V w e h)⟩

end
end QuantumCDS
