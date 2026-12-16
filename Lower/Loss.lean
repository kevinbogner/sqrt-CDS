import Lower.Mixture

/-! The price of clipping one sender's conditional law. The test only
depends on one message. We may therefore apply the relative entropy
inequality to the joint transcript without using any chain rule. -/
namespace ExplicitCDS.Law
open Finset Real
noncomputable section

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] {K : ℕ}

def high (u μ : Law A) (K : ℕ) (a : A) := (K : ℝ) * μ.mass a < u.mass a

theorem loss_event (u μ : Law A) (K : ℕ) :
    u.loss μ K ≤ u.avg (fun a => flag (u.high μ K a)) := by
  refine sum_le_sum fun a _ => ?_
  by_cases h : u.high μ K a
  · simp only [h, flag_true, mul_one]
    exact sub_le_self _ (clip_nn _ _ _ _)
  · have hh := le_of_not_gt (show ¬ (K:ℝ) * μ.mass a < u.mass a from h)
    simp [clipped, min_eq_left hh, h]

theorem high_rare (u μ v : Law A) (K : ℕ) (hv : ∀ a, v.mass a ≤ 2*μ.mass a) :
    (K:ℝ) * v.avg (fun a => flag (u.high μ K a)) ≤ 2 := by
  unfold avg
  rw [mul_sum]
  have he : ∑ a, 2 * u.mass a = 2 := by rw [← mul_sum, total, mul_one]
  refine le_trans (sum_le_sum (fun a _ => ?_)) he.le
  by_cases h : u.high μ K a
  · simp only [h, flag_true, mul_one]
    unfold high at h
    linarith [mul_le_mul_of_nonneg_left (hv a) (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  · simp [h, mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (u.nonneg a)]

variable (ρ : Law R) (u : Bool → R → Law A) (v : Bool → R → Law B)

def stepLoss (K : ℕ) (s : Bool) :=
  ρ.avg fun r => (u s r).loss (ρ.proposal u) K

def dropMass (K : ℕ) := (ρ.stepLoss u K false + ρ.stepLoss u K true)/2

theorem drop_mem (K : ℕ) : ρ.dropMass u K ∈ Set.Icc (0:ℝ) 1 := by
  have he (s : Bool) : ρ.stepLoss u K s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(ρ.avg_const 0).symm.trans_le (ρ.avg_mono (fun _ => (loss_mem _ _ _).1)),
     (ρ.avg_mono (fun _ => (loss_mem _ _ _).2)).trans_eq (ρ.avg_const _)⟩
  unfold dropMass
  constructor <;> linarith [(he true).1,(he true).2,(he false).1,(he false).2]

theorem drop_left (s : Bool) (hK : 0 < K) :
    logb 2 K * ρ.stepLoss u K s ≤ ρ.infoCost (joint (u s) (v s)) + 4 := by
  unfold stepLoss infoCost
  conv_rhs => rhs; rw [← ρ.avg_const 4]
  rw [← mul_avg, ← avg_add]
  refine ρ.avg_mono_pos fun r hr => ?_
  let E := (u s r).high (ρ.proposal u) K
  have hh : (K:ℝ) * (ρ.mix (joint (u s) (v s))).avg (fun z => flag (E z.1)) ≤ 2 := by
    rw [joint_left ρ (u s) (v s) (fun a => flag (E a))]
    exact high_rare _ _ _ _ (ρ.proposal_le u s)
  have hc := rare _ _ (ρ.mix_ac (joint (u s) (v s)) r hr) (fun z => E z.1) hK hh
  change logb 2 K * ((u s r).prod (v s r)).avg (fun z => flag (E z.1)) ≤ _ at hc
  rw [prod_left _ _ (fun a => flag (E a))] at hc
  exact le_trans (mul_le_mul_of_nonneg_left (loss_event _ _ _)
    (logb_nonneg (by norm_num) (by exact_mod_cast hK))) hc

theorem drop_right (s : Bool) (hK : 0 < K) :
    logb 2 K * ρ.stepLoss v K s ≤ ρ.infoCost (joint (u s) (v s)) + 4 := by
  unfold stepLoss infoCost
  conv_rhs => rhs; rw [← ρ.avg_const 4]
  rw [← mul_avg, ← avg_add]
  refine ρ.avg_mono_pos fun r hr => ?_
  let E := (v s r).high (ρ.proposal v) K
  have hh : (K:ℝ) * (ρ.mix (joint (u s) (v s))).avg (fun z => flag (E z.2)) ≤ 2 := by
    rw [joint_right ρ (u s) (v s) (fun b => flag (E b))]
    exact high_rare _ _ _ _ (ρ.proposal_le v s)
  have hc := rare _ _ (ρ.mix_ac (joint (u s) (v s)) r hr) (fun z => E z.2) hK hh
  change logb 2 K * ((u s r).prod (v s r)).avg (fun z => flag (E z.2)) ≤ _ at hc
  rw [prod_right _ _ (fun b => flag (E b))] at hc
  exact le_trans (mul_le_mul_of_nonneg_left (loss_event _ _ _)
    (logb_nonneg (by norm_num) (by exact_mod_cast hK))) hc

end
end ExplicitCDS.Law
