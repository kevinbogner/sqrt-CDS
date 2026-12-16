import Quantum.Reduction

/-! # The Bell input and two binary effects

A decoder followed by a Bell test is itself a binary test on the
reference and the message. An independent simulation passes that test
with probability exactly one quarter for every decoder.
-/

namespace QuantumCDS
noncomputable section
open Finset
variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def halfAmp : ℂ := (Real.sqrt (1/2) : ℝ)

theorem half_sq : ‖halfAmp‖ ^ 2 = 1/2 := by
  simp [halfAmp, Real.sq_sqrt]

def bell (s i : Q) : ℂ := if i = s then halfAmp else 0

theorem bell_norm : (∑ s, ∑ i, ‖bell s i‖ ^ 2) = 1 := by
  simp [bell, Q, Fin.sum_univ_two, half_sq]
  norm_num

def bellIso (a : Iso (Q × L) (X × U)) : Iso L (Q × X × U) where
  amp := fun z l => halfAmp * a.amp z.2 (z.1,l)
  preserves := by
    intro v
    have H (s : Q) : (∑ x, ‖∑ l, a.amp x (s,l) * v l‖ ^ 2) = ∑ l, ‖v l‖ ^ 2 := by
      have h := a.preserves (fun p => if p.1 = s then v p.2 else 0)
      simp [Fintype.sum_prod_type, apply_ite] at h
      simpa only [Fintype.sum_prod_type] using h
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum, norm_mul, mul_pow, half_sq, H]
    simp [Q]

def Operations.bellEnc (p : Operations n L R X Y U V) : Encoders n L R X Y U V :=
  ⟨fun x => bellIso (p.a x), p.b⟩

theorem Operations.out_bell (p : Operations n L R X Y U V) (x y : Word n)
    (v : Pure L R) : p.out x y v bell = p.bellEnc.wave v x y := by
  funext z t u
  simp [Operations.out, bell, ite_mul, Operations.bellEnc, Encoders.wave,
    encode, bellIso, mul_assoc, mul_sum]

private theorem contract_bell (v : Q → Q → ℂ) :
    ‖∑ s, ∑ a, bell s a * v s a‖^2 = ‖∑ s, v s s‖^2 / 2 := by
  simp only [bell, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    ← mul_sum, norm_mul, mul_pow, half_sq]
  ring

def bellTest : Effect Q Q where
  K := Unit
  amp := fun _ => bell
  contraction v := by rw [Fintype.sum_unique, contract_bell]; exact bell_le_one v

theorem bellTest_prob (v : Q → Q → ℂ) :
    bellTest.prob v = ‖∑ s, v s s‖^2 / 2 := by
  change (∑ _ : Unit, ‖∑ s, ∑ a, bell s a * v s a‖^2) = _
  rw [Fintype.sum_unique, contract_bell]

theorem bell_success : bellTest.prob bell = 1 := by
  rw [bellTest_prob]
  simp only [bell, ↓reduceIte, Fin.sum_univ_two, ← two_mul, norm_mul, mul_pow, half_sq]
  norm_num

theorem decoded_bell (v : Wave X Y) (d : Decoder Y) :
    decoded v d bellTest = score v d := by
  simp only [decoded, bellTest_prob, score, sum_div]

private theorem decoder_prob (d : Decoder Y) (j : d.Env) (v : Q → Y → ℂ) :
    ‖∑ s, ∑ y, halfAmp * d.op.amp (s,j) y * v s y‖ ^ 2 =
      ‖∑ s, ∑ y, d.op.amp (s,j) y * v s y‖ ^ 2 / 2 := by
  simp only [mul_assoc, ← mul_sum, norm_mul, mul_pow, half_sq]
  ring

def decoderTest (d : Decoder Y) : Effect Q Y where
  K := d.Env
  amp := fun j s y => halfAmp * d.op.amp (s,j) y
  contraction v := by
    simp only [decoder_prob]
    calc
      _ ≤ ∑ j : d.Env, ∑ s, ∑ a : Q, ‖∑ y, d.op.amp (a,j) y * v s y‖ ^ 2 :=
        sum_le_sum fun j _ => bell_le_one (fun s a => ∑ y, d.op.amp (a,j) y * v s y)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        have h := d.op.preserves (v s)
        rw [Fintype.sum_prod_type_right] at h
        exact h

theorem decoderTest_prob (d : Decoder Y) (v : Q → Y → ℂ) :
    (decoderTest d).prob v =
    ∑ j : d.Env, ‖∑ s, ∑ y, d.op.amp (s,j) y * v s y‖ ^ 2 / 2 := by
  simp only [decoderTest, Effect.prob, decoder_prob]
  rfl

theorem decoderTest_score (v : Wave X Y) (d : Decoder Y) :
    (∑ t, (decoderTest d).prob (fun s y => v s t y)) = score v d := by
  simp only [decoderTest_prob, score, sum_div]

theorem simulator_quarter {K : Type} [Fintype K] (m : K → Y → ℂ)
    (hm : (∑ k, ∑ y, ‖m k y‖^2) = 1) (d : Decoder Y) :
    (∑ i, ∑ k, (decoderTest d).prob (fun z b => bell z i * m k b)) = 1/4 := by
  have H (k : K) (i : Q) (j : d.Env) :
      ‖∑ z, ∑ b, d.op.amp (z,j) b * (bell z i * m k b)‖ ^ 2 =
       1/2 * ‖∑ b, d.op.amp (i,j) b * m k b‖ ^ 2 := by
    have h : (∑ z, ∑ b, d.op.amp (z,j) b * (bell z i * m k b)) =
        halfAmp * ∑ b, d.op.amp (i,j) b * m k b := by
      rw [sum_eq_single i]
      · simp only [bell, ↓reduceIte, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      · intro z _ hzi
        simp [bell, Ne.symm hzi]
      · simp
    rw [h, norm_mul, mul_pow, half_sq]
  simp only [decoderTest_prob,H]
  rw [sum_comm]
  have hk (k : K) := d.op.preserves (m k)
  simp only [Fintype.sum_prod_type] at hk
  simp only [← sum_div, ← mul_sum, hk, hm]
  norm_num

end
end QuantumCDS
