import Lower.Test

/-! Local clipping. The proposal probabilities depend only on the two
local inputs. No message is sent as part of the certificate. -/
namespace ExplicitCDS
open Finset
noncomputable section

namespace Law
variable {A B : Type} [Fintype A] [Fintype B] (u μ : Law A)

def clipped (K : ℕ) (a : A) := min (u.mass a) (K * μ.mass a : ℝ)
def ratio (K : ℕ) (a : A) := u.clipped μ K a / (K * μ.mass a)
def loss (K : ℕ) := ∑ a, (u.mass a - u.clipped μ K a)

theorem clip_le (K : ℕ) (a : A) : u.clipped μ K a ≤ u.mass a := min_le_left _ _

theorem clip_nn (K : ℕ) (a : A) : 0 ≤ u.clipped μ K a :=
  le_min (u.nonneg a) (mul_nonneg (Nat.cast_nonneg _) (μ.nonneg a))

theorem ratio_mem (K : ℕ) (a : A) : u.ratio μ K a ∈ Set.Icc (0:ℝ) 1 :=
  have hn := mul_nonneg (Nat.cast_nonneg K) (μ.nonneg a)
  ⟨div_nonneg (u.clip_nn μ K a) hn, div_le_one_of_le₀ (min_le_right _ _) hn⟩

theorem cancel_ratio (K : ℕ) (a : A) :
    (K * μ.mass a : ℝ) * u.ratio μ K a = u.clipped μ K a := by
  unfold ratio
  by_cases h : (K * μ.mass a : ℝ) = 0
  · rw [h, zero_mul]
    exact le_antisymm (clip_nn _ _ _ _) ((min_le_right _ _).trans_eq h)
  · exact mul_div_cancel₀ _ h

theorem loss_eq (K : ℕ) : u.loss μ K = 1 - ∑ a, u.clipped μ K a := by
  rw [loss, sum_sub_distrib, total]

theorem loss_mem (K : ℕ) : u.loss μ K ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun a _ => sub_nonneg.mpr (clip_le _ _ _ _)),?_⟩
  rw [loss_eq]
  exact sub_le_self _ (sum_nonneg fun a _ => clip_nn _ _ _ _)

theorem prod_loss (v ν : Law B) (K : ℕ) :
    (∑ z : A × B, (u.mass z.1 * v.mass z.2 - u.clipped μ K z.1 * v.clipped ν K z.2))
      ≤ u.loss μ K + v.loss ν K := by
  rw [Fintype.sum_prod_type, loss_eq, loss_eq]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, u.total, v.total, mul_one]
  have h := mul_nonneg (loss_mem u μ K).1 (loss_mem v ν K).1
  rw [loss_eq, loss_eq] at h
  nlinarith

end Law

namespace Scheme
variable {n K : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B)

theorem local_nonneg (x y : Word n) (s : Bool) (r : R) (z : A × B) :
    0 ≤ p.localLaw x y s r z :=
  mul_nonneg ((p.alice _ _ _).nonneg _) ((p.bob _ _ _).nonneg _)

theorem local_total (x y : Word n) (s : Bool) (r : R) :
    ∑ z, p.localLaw x y s r z = 1 :=
  ((p.alice x s r).prod (p.bob y s r)).total

theorem transcript_nonneg (x y : Word n) (s : Bool) (z : A × B) :
    0 ≤ p.transcript x y s z :=
  sum_nonneg fun r _ => mul_nonneg (p.prior.nonneg r) (p.local_nonneg _ _ _ _ _)

theorem transcript_total (x y : Word n) (s : Bool) : ∑ z, p.transcript x y s z = 1 := by
  unfold transcript
  rw [sum_comm]
  simp_rw [← mul_sum, local_total, mul_one, p.prior.total]

def common (x y : Word n) := ∑ z, min (p.transcript x y false z) (p.transcript x y true z)

theorem common_eq (x y : Word n) : p.common x y = 1 - p.distance x y := by
  have he (z : A × B) :
      |p.transcript x y false z - p.transcript x y true z| =
      p.transcript x y false z + p.transcript x y true z -
        2*min (p.transcript x y false z) (p.transcript x y true z) := by
    rcases le_total (p.transcript x y false z) (p.transcript x y true z) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold distance common
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, transcript_total]
  ring

theorem common_le (x y : Word n) : p.common x y ≤ 1 :=
  (sum_le_sum fun _ _ => min_le_left _ _).trans_eq (p.transcript_total x y false)

variable (μ : Word n → Law A) (ν : Word n → Law B) (K : ℕ)

def clippedLaw (x y : Word n) (s : Bool) (z : A × B) :=
  p.prior.avg fun r => (p.alice x s r).clipped (μ x) K z.1 *
                       (p.bob y s r).clipped (ν y) K z.2

def retained (x y : Word n) :=
  ∑ z, min (p.clippedLaw μ ν K x y false z) (p.clippedLaw μ ν K x y true z)

theorem clipped_le (x y : Word n) (s : Bool) (z : A × B) :
    p.clippedLaw μ ν K x y s z ≤ p.transcript x y s z :=
  p.prior.avg_mono (g:=fun r => p.localLaw x y s r z) fun r =>
    mul_le_mul (Law.clip_le _ _ _ _) (Law.clip_le _ _ _ _) (Law.clip_nn _ _ _ _)
      ((p.alice x s r).nonneg _)

theorem retained_le (x y : Word n) : p.retained μ ν K x y ≤ p.common x y :=
  sum_le_sum fun _ _ => min_le_min (p.clipped_le _ _ _ _ _ _ _) (p.clipped_le _ _ _ _ _ _ _)

def trial (s : Bool) (u : Word n × A) (v : Word n × B) :=
  p.prior.avg fun r => (p.alice u.1 s r).ratio (μ u.1) K u.2 *
                       (p.bob v.1 s r).ratio (ν v.1) K v.2

theorem trial_draw (s : Bool) : Draw 1 (p.trial μ ν K s) := by
  exact Draw.mix p.prior (a:=fun r (u : Word n × A) (v : Word n × B) => (p.alice u.1 s r).ratio (μ u.1) K u.2 *
    (p.bob v.1 s r).ratio (ν v.1) K v.2) fun r =>
    Draw.rankOne (u:=fun u : Word n × A => (p.alice u.1 s r).ratio (μ u.1) K u.2)
      (v:=fun v : Word n × B => (p.bob v.1 s r).ratio (ν v.1) K v.2)
      (fun _ => Law.ratio_mem _ _ _ _) (fun _ => Law.ratio_mem _ _ _ _)

theorem trial_scale (x y : Word n) (s : Bool) (z : A × B) :
    ((K*K:ℕ):ℝ) * ((μ x).prod (ν y)).mass z * p.trial μ ν K s (x,z.1) (y,z.2) =
      p.clippedLaw μ ν K x y s z := by
  unfold trial clippedLaw
  rw [← Law.mul_avg]
  refine p.prior.avg_congr fun r => ?_
  change ((K*K:ℕ):ℝ) * ((μ x).mass z.1 * (ν y).mass z.2) *
    ((p.alice x s r).ratio (μ x) K z.1 * (p.bob y s r).ratio (ν y) K z.2) = _
  rw [← Law.cancel_ratio, ← Law.cancel_ratio (p.bob y s r)]
  push_cast
  ring

theorem retained_scale (x y : Word n) :
    ((K*K:ℕ):ℝ) * ((μ x).prod (ν y)).avg
      (fun z => min (p.trial μ ν K false (x,z.1) (y,z.2)) (p.trial μ ν K true (x,z.1) (y,z.2))) =
      p.retained μ ν K x y := by
  unfold Law.avg retained
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_min_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg _)
    (((μ x).prod (ν y)).nonneg z)), p.trial_scale, p.trial_scale]

theorem cover {δ : ℝ} {k M : ℕ} (hK : 0 < K) (hd : Precision δ k M) :
    ∃ u : Word n → Word n → ℝ, Draw (budget k M (K*K)) u ∧
      ∀ x y, δ*p.retained μ ν K x y - 5*δ^2 ≤ u x y ∧ u x y ≤ δ*p.retained μ ν K x y :=
  amplify μ ν (p.trial_draw μ ν K false) (p.trial_draw μ ν K true) hd
    (Nat.mul_pos hK hK) (p.retained μ ν K)
    (fun x y => (p.retained_le μ ν K x y).trans (p.common_le x y)) (p.retained_scale μ ν K)

end Scheme
end
end ExplicitCDS
