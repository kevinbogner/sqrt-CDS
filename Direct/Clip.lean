import Direct.Defs
import Lower.Charges

/-!
# A bounded product representation of clipped distinguishing distance

Draw one proposed message independently for each possible local input.
At any fixed pair, multiplying the bounded ratios by the proposal
probabilities cancels both denominators. The resulting inner average
is the clipped transcript law divided by twice the proposal mass.
-/
namespace ExplicitCDS.Direct
open Finset Real
noncomputable section

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
  (p : Scheme n R A B) (K : ℕ)

private abbrev Seed (n : ℕ) (A B : Type) := (Word n → A) × (Word n → B)

private def seeds : Law (Seed n A B) := (Law.table p.left).prod (Law.table p.right)

private theorem local_avg (x y : Word n) (f : A × B → ℝ) :
    (seeds p).avg (fun z => f (z.1 x,z.2 y)) =
      ((p.left x).prod (p.right y)).avg f := by
  rw [seeds, Law.prod_avg, Law.prod_avg]
  have h (a : Word n → A) : (Law.table p.right).avg (fun b => f (a x,b y)) =
      (p.right y).avg (fun b => f (a x,b)) :=
    Law.table_avg p.right y (fun b => f (a x,b))
  simp_rw [h]
  exact Law.table_avg p.left x (fun a => (p.right y).avg fun b => f (a,b))

private def weights : Weights n (Seed n A B) R :=
  fun s z r x y => ((K*K:ℕ):ℝ) / 2 *
    ((p.alice x s r).ratio (p.left x) K (z.1 x) * (p.bob y s r).ratio (p.right y) K (z.2 y))

private def atPair (x y : Word n) (s : Bool) (z : A × B) : ℝ :=
  ((K*K:ℕ):ℝ) / 2 * p.trial p.left p.right K s (x,z.1) (y,z.2)

private theorem atPair_eq (x y : Word n) (s : Bool) (z : Seed n A B) :
    p.prior.avg (fun r => weights p K s z r x y) = atPair p K x y s (z.1 x,z.2 y) :=
  p.prior.mul_avg _ _

private theorem scale (x y : Word n) (s : Bool) (z : A × B) :
    ((p.left x).prod (p.right y)).mass z * atPair p K x y s z =
      p.clippedLaw p.left p.right K x y s z / 2 := by
  rw [atPair, ← p.trial_scale p.left p.right K x y s z]
  ring

private theorem mass_le (s : Bool) (x y : Word n) :
    (seeds p).avg (fun z => p.prior.avg fun r => weights p K s z r x y) ≤ 1 := by
  simp_rw [atPair_eq]
  rw [local_avg p x y (atPair p K x y s), Law.avg]
  simp_rw [scale, ← sum_div]
  have hh := sum_le_sum (s:=univ) fun z _ => p.clipped_le p.left p.right K x y s z
  rw [p.transcript_total] at hh
  linarith

private theorem signal_eq (x y : Word n) :
    signal (seeds p) p.prior (weights p K) x y =
      (∑ z, |p.clippedLaw p.left p.right K x y false z -
        p.clippedLaw p.left p.right K x y true z|) / 2 := by
  unfold signal
  simp_rw [atPair_eq]
  rw [local_avg p x y (fun z => |atPair p K x y false z - atPair p K x y true z|),
    Law.avg, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← abs_of_nonneg (((p.left x).prod (p.right y)).nonneg z), ← abs_mul, mul_sub,
    scale, scale, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem approximation (x y : Word n) :
    |signal (seeds p) p.prior (weights p K) x y - p.distance x y| ≤
      p.loseA K x + p.loseB K y := by
  let c := p.clippedLaw p.left p.right K x y
  let t := p.transcript x y
  have hh (z : A × B) :
      abs (|c false z - c true z| - |t false z - t true z|) ≤
        (t false z - c false z) + (t true z - c true z) := by
    have hu := abs_sub_abs_le_abs_sub (c false z - c true z) (t false z - t true z)
    have hv := abs_sub_abs_le_abs_sub (t false z - t true z) (c false z - c true z)
    rw [abs_sub_comm (t false z - t true z)] at hv
    refine (abs_sub_le_iff.mpr ⟨hu,hv⟩).trans ?_
    have h₀ : c false z ≤ t false z := p.clipped_le _ _ _ _ _ _ _
    have h₁ : c true z ≤ t true z := p.clipped_le _ _ _ _ _ _ _
    rw [abs_le]
    constructor <;> linarith
  rw [signal_eq, Scheme.distance, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ => hh z)).trans ?_)
  rw [sum_add_distrib]
  unfold t c Scheme.loseA Scheme.loseB Law.dropMass
  linarith [p.transcript_loss K x y false, p.transcript_loss K x y true]

theorem clipped_signal (k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (W : Weights n Ω R),
      Good μ p.prior W (2*(k:ℝ)) ∧ ∀ x y, |signal μ p.prior W x y - p.distance x y| ≤
        p.loseA (2^k) x + p.loseB (2^k) y := by
  let l := (2:ℕ)^k
  refine ⟨Seed n A B,inferInstance,seeds p,weights p l,⟨?_,?_,mass_le p l⟩,approximation p l⟩
  · intro s z r
    refine ⟨fun x => ((l*l:ℕ):ℝ)/2 * (p.alice x s r).ratio (p.left x) l (z.1 x),
      fun y => (p.bob y s r).ratio (p.right y) l (z.2 y), fun x y => ?_⟩
    exact (mul_assoc _ _ _).symm
  · intro s z r x y
    have hu := (p.alice x s r).ratio_mem (p.left x) l (z.1 x)
    have hv := (p.bob y s r).ratio_mem (p.right y) l (z.2 y)
    refine ⟨mul_nonneg (by positivity) (mul_nonneg hu.1 hv.1), ?_⟩
    refine (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right hu.1 hv.2).trans hu.2)).trans ?_
    unfold l
    rw [two_mul, rpow_add (by norm_num : (0:ℝ) < 2), rpow_natCast]
    push_cast
    linarith [sq_nonneg ((2:ℝ)^k)]

end
end ExplicitCDS.Direct
