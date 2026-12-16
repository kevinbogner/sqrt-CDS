import Lower.Clipping

/-!
# The perfect protocol for inner product

Alice masks the secret times her word with the n shared fair bits.
Bob sends the parity of that mask against his word. Given Alice's
message, the extra bit differs from its inner product with Bob's word
by the secret times the predicate value.
-/

namespace ExplicitCDS
open Finset Real
noncomputable section

namespace Perfect

variable {n : ℕ}

def uniform (n : ℕ) : Law (Word n) where
  mass _ := (Fintype.card (Word n) : ℝ)⁻¹
  nonneg _ := by positivity
  total := by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

def shift (x y : Word n) : Word n := fun i => x i ^^ y i

lemma unshift (x y : Word n) : shift (shift x y) y = x := by
  funext i
  simp [shift]

private lemma sign (x y : Word n) :
    (if ip x y then (-1:ℝ) else 1) = ∏ i, if x i && y i then (-1:ℝ) else 1 := by
  rw [← prod_filter, prod_const]
  unfold ip
  generalize (univ.filter fun i => x i && y i).card = k
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [Nat.odd_iff.mp h]

lemma ip_shift (x y z : Word n) : ip (shift x y) z = (ip x z ^^ ip y z) := by
  have he : (if ip (shift x y) z then (-1:ℝ) else 1) =
      (if ip x z then (-1:ℝ) else 1) * (if ip y z then (-1:ℝ) else 1) := by
    simp only [sign, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold shift
    cases x i <;> cases y i <;> cases z i <;> norm_num
  cases h : ip (shift x y) z <;> cases hx : ip x z <;> cases hy : ip y z <;>
    norm_num [h,hx,hy] at he <;> rfl

private def fixed {T : Type} [Fintype T] [DecidableEq T] (t : T) : Law T where
  mass i := if i = t then 1 else 0
  nonneg i := by split <;> simp
  total := by simp

def scheme (n : ℕ) : Scheme n (Word n) (Word n) Bool where
  prior := uniform n
  alice x s r := fixed (if s then shift r x else r)
  bob y _ r := fixed (ip r y)

lemma formula (x y : Word n) (s : Bool) (z : Word n × Bool) :
    (scheme n).transcript x y s z =
      if z.2 = (ip z.1 y ^^ (s && ip x y)) then (uniform n).mass z.1 else 0 := by
  have he (r : Word n) : z.1 = shift r x ↔ shift z.1 x = r :=
    ⟨fun h => by rw [h, unshift], fun h => by rw [← h, unshift]⟩
  have hi : ip (shift z.1 x) y = (ip z.1 y ^^ ip x y) :=
    ip_shift _ _ _
  rw [Scheme.transcript, sum_eq_single (if s then shift z.1 x else z.1)]
  · cases s <;> simp [Scheme.localLaw, scheme, fixed, hi, uniform, unshift]
  · intro r _ hr
    cases s <;> simp_all [Scheme.localLaw, scheme, fixed, Ne.symm]
  · simp

lemma errors (n : ℕ) : (scheme n).Errors 0 0 := by
  refine ⟨⟨fun _ y z => flag (z.2 = ip z.1 y), fun _ _ _ => flag_mem _, ?_⟩, ?_⟩
  · intro x y hxy
    constructor
    · rw [sub_zero, ← (scheme n).transcript_total x y false]
      refine sum_le_sum fun z _ => ?_
      by_cases h : z.2 = ip z.1 y <;> simp [formula, flag, h]
    · refine sum_nonpos fun z _ => ?_
      cases hb : ip z.1 y <;> cases hz : z.2 <;> simp [formula, flag, hxy, hb, hz]
  · intro x y hxy
    refine ⟨⟨_,(scheme n).transcript_nonneg x y false,(scheme n).transcript_total x y false⟩, ?_⟩
    intro s
    simp [formula, hxy]

end Perfect

open ExplicitCDS.Perfect

theorem perfect_upper (n : ℕ) :
    ∃ p : Scheme n (Word n) (Word n) Bool,
      (∀ r, p.prior.mass r = (Fintype.card (Word n) : ℝ)⁻¹) ∧
      p.Errors 0 0 ∧ p.communication = (n:ℝ) + 1 ∧ p.tapeEntropy = (n:ℝ) := by
  have hl : logb 2 (Fintype.card (Word n)) = n := by
    simp [Word, logb_pow, logb_self_eq_one]
  refine ⟨Perfect.scheme n, fun _ => rfl, Perfect.errors n, ?_, ?_⟩
  · rw [Scheme.communication, hl]
    simp [logb_self_eq_one]
  · change (∑ r, (uniform n).mass r * logb 2 (1 / (Fintype.card (Word n) : ℝ)⁻¹)) = _
    rw [← sum_mul, (uniform n).total, one_mul, one_div, inv_inv, hl]

end
end ExplicitCDS
