import Lower.Loss

/-! Local clipping losses, information, and communication in the model of
Statement.lean. -/
namespace ExplicitCDS.Scheme
open Finset Real
noncomputable section

variable {n K : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B)

/-- Proposals keep the secret hidden from the choice of transcript. -/
def left (x : Word n) := p.prior.proposal (p.alice x)
def right (y : Word n) := p.prior.proposal (p.bob y)
def saved (K : ℕ) := p.retained p.left p.right K
def loseA (K : ℕ) (x : Word n) := p.prior.dropMass (p.alice x) K
def loseB (K : ℕ) (y : Word n) := p.prior.dropMass (p.bob y) K
def spend (x y : Word n) := (p.info x y false + p.info x y true)/2

theorem info_eq (x y : Word n) (s : Bool) :
    p.info x y s = p.prior.infoCost (Law.joint (p.alice x s) (p.bob y s)) := rfl

theorem spend_nn (x y : Word n) : 0 ≤ p.spend x y := by
  simp only [spend, info_eq]
  exact div_nonneg (add_nonneg (Law.infoCost_nn _ _) (Law.infoCost_nn _ _)) (by norm_num)

theorem spend_entropy (x y : Word n) : p.spend x y ≤ p.tapeEntropy := by
  have he (s : Bool) : p.info x y s ≤ p.tapeEntropy :=
    p.prior.infoCost_entropy (Law.joint (p.alice x s) (p.bob y s))
  unfold spend
  linarith [he true, he false]

theorem spend_comm (x y : Word n) : p.spend x y ≤ p.communication := by
  have ha := (p.prior.mix (p.alice x false)).nonempty
  have hb := (p.prior.mix (p.bob y false)).nonempty
  have he (s : Bool) : p.info x y s ≤ p.communication := by
    rw [info_eq, communication]
    refine le_trans (Law.infoCost_alphabet _ _) ?_
    rw [Fintype.card_prod, Nat.cast_mul, logb_mul (by positivity) (by positivity)]
  unfold spend
  linarith [he true, he false]

theorem spend_left (hK : 0 < K) (x y : Word n) :
    logb 2 K * p.loseA K x ≤ p.spend x y + 4 := by
  simp only [loseA, Law.dropMass, spend, info_eq]
  linarith [p.prior.drop_left (p.alice x) (p.bob y) false hK,
    p.prior.drop_left (p.alice x) (p.bob y) true hK]

theorem spend_right (hK : 0 < K) (x y : Word n) :
    logb 2 K * p.loseB K y ≤ p.spend x y + 4 := by
  simp only [loseB, Law.dropMass, spend, info_eq]
  linarith [p.prior.drop_right (p.alice x) (p.bob y) false hK,
    p.prior.drop_right (p.alice x) (p.bob y) true hK]

theorem transcript_loss (K : ℕ) (x y : Word n) (s : Bool) :
    (∑ z, (p.transcript x y s z - p.clippedLaw p.left p.right K x y s z)) ≤
      p.prior.stepLoss (p.alice x) K s + p.prior.stepLoss (p.bob y) K s := by
  change (∑ z, (p.prior.avg (fun r => p.localLaw x y s r z) - _)) ≤ _
  simp_rw [clippedLaw, ← Law.avg_sub]
  rw [← Law.avg_sum, Law.stepLoss, Law.stepLoss, ← Law.avg_add]
  exact p.prior.avg_mono fun r =>
    (p.alice x s r).prod_loss (p.left x) (p.bob y s r) (p.right y) K

private theorem min_loss {a b c d : ℝ} (hc : c ≤ a) (hd : d ≤ b) :
    min a b - min c d ≤ (a-c)+(b-d) := by
  rcases le_total c d with h|h
  · rw [min_eq_left h]; linarith [min_le_left a b]
  · rw [min_eq_right h]; linarith [min_le_right a b]

theorem saved_gap (K : ℕ) (x y : Word n) :
    p.common x y - p.saved K x y ≤ 2*p.loseA K x + 2*p.loseB K y := by
  unfold common saved retained
  rw [← sum_sub_distrib]
  have h := sum_le_sum (s:=univ) fun z _ =>
    min_loss (p.clipped_le p.left p.right K x y false z)
      (p.clipped_le p.left p.right K x y true z)
  rw [sum_add_distrib] at h
  unfold loseA loseB Law.dropMass
  linarith [p.transcript_loss K x y false, p.transcript_loss K x y true]

theorem saved_nn (K : ℕ) (x y : Word n) : 0 ≤ p.saved K x y := by
  have he (s : Bool) (z : A × B) : 0 ≤ p.clippedLaw p.left p.right K x y s z :=
    sum_nonneg fun r _ => mul_nonneg (p.prior.nonneg r)
      (mul_nonneg (Law.clip_nn _ _ _ _) (Law.clip_nn _ _ _ _))
  exact sum_nonneg fun z _ => le_min (he false z) (he true z)

end
end ExplicitCDS.Scheme
