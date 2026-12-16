import Quantum.BitSource
import Quantum.Optimal

/-!
# From guessing a classical bit to Bell recovery

Alice's selector becomes the reference. Bob keeps his selector in the
discarded environment. The two labels agree, so a Bell projection sums
probabilities over the two secrets and contributes half the probability
of a correct guess.
-/
namespace QuantumCDS
open Finset
noncomputable section

namespace Selector
variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def control (a : Q → Iso L X) : Iso (L × Q) (Q × X) where
  amp j i := if j.1 = i.2 then (a j.1).amp j.2 i.1 else 0
  preserves v := by
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun s _ => ?_
    have h := (a s).preserves (fun l => v (l,s))
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact h

private def regroup (a : Iso L (Q × Y × V)) : Iso L ((Q × Y) × V) where
  amp j := a.amp (j.1.1,j.1.2,j.2)
  preserves v := by
    refine Eq.trans ?_ (a.preserves v)
    exact (Equiv.prodAssoc Q Y V).sum_comp (fun z => ‖∑ i, a.amp z i * v i‖ ^ 2)

def enc (e : BitEncoders n L R X Y U V) :
    Encoders n (L × Q) (R × Q) X (Q × Y) U V where
  a x := control (e.a x)
  b y := regroup (control (e.b y))

theorem wave_enc (e : BitEncoders n L R X Y U V) (x y : Word n) (v : Pure L R)
    (s : Q) (t : X) (r : Q) (z : Y) (u : U × V) :
    (enc e).wave (attach v) x y s (t,r,z) u =
      if s = r then coeff * e.wave v x y s (t,z) u else 0 := by
  simp only [Encoders.wave, encode, enc, control, regroup, attach,
    Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases hs : s = r
  · subst r
    simp only [↓reduceIte, BitEncoders.wave, mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by ring
  · simp [hs]

/-- Probability of the computational outcome s on a pure input. -/
def probability (e : BitEncoders n L R X Y U V) (v : Pure L R)
    (x y : Word n) (d : Decoder (U × V)) (s : Q) : ℝ :=
  ∑ t : X × Y, ∑ j : d.Env, ‖∑ u, d.op.amp (s,j) u * e.wave v x y s t u‖ ^ 2

private theorem selector_contract (e : BitEncoders n L R X Y U V) (x y : Word n)
    (v : Pure L R) (d : Decoder (U × V)) (j : d.Env) (t : X) (r : Q) (z : Y) :
    ‖∑ s, ∑ u, d.op.amp (s,j) u * (enc e).wave (attach v) x y s (t,r,z) u‖ ^ 2 =
      1/2 * ‖∑ u, d.op.amp (r,j) u * e.wave v x y r (t,z) u‖ ^ 2 := by
  rw [← coeff_norm, ← mul_pow, ← norm_mul]
  congr 2
  rw [sum_eq_single r]
  · simp only [wave_enc, ↓reduceIte, mul_sum]
    exact sum_congr rfl fun u _ => mul_left_comm _ _ _
  · intro s _ h
    simp [wave_enc, h]
  · simp

theorem score_enc (e : BitEncoders n L R X Y U V) (x y : Word n) (v : Pure L R)
    (d : Decoder (U × V)) :
    score ((enc e).wave (attach v) x y) d = (∑ s, probability e v x y d s) / 4 := by
  unfold score probability
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 1
    arg 2
    ext t
    rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 1
    arg 2
    ext s
    rw [Fintype.sum_prod_type]
  simp only [selector_contract, ← mul_sum]
  rw [sum_comm]
  ring

theorem recover_enc (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) :
    recover (source w) (enc e) x y d = bitGuess w e x y d / 2 := by
  unfold recover source bitGuess bitCorrect
  simp only [score_enc, ← mul_div_assoc, ← sum_div, mul_sum, probability]
  rw [sum_comm]
  ring

theorem distance_eq (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n) :
    bitDistance w e x y = 4 * optimal (source w) (enc e) x y - 1 := by
  let opt := optimal (source w) (enc e) x y
  have hub (d : Decoder (U × V)) : bitGuess w e x y d ≤ 2 * opt := by
    have hh := recover_le_optimal (source w) (enc e) x y d
    rw [recover_enc] at hh
    unfold opt
    linarith
  have hsup : sSup (Set.range (bitGuess w e x y)) = 2 * opt := by
    apply le_antisymm
    · exact csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ (by rintro _ ⟨d,rfl⟩; exact hub d)
    · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      unfold opt optimal
      refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
      rintro _ ⟨d,rfl⟩
      rw [recover_enc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact le_csSup ⟨2 * opt, by rintro _ ⟨d',rfl⟩; exact hub d'⟩ (Set.mem_range_self d)
  rw [bitDistance, hsup]
  unfold opt
  ring

end Selector
end
end QuantumCDS
