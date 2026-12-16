import Quantum.Bit
import Quantum.ClassMean

/-!
# Operational errors for a bit

The decoder's computational measurement is a binary test on the messages.
For zero inputs, its success probabilities at the two secrets sum to at
most one plus twice the privacy error. For one inputs the decoder from
correctness witnesses a lower bound on the optimal success probability.
-/
namespace QuantumCDS
open Finset
noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def Decoder.outcome (d : Decoder Y) (s : Q) : Effect Unit Y where
  K := d.Env
  amp j _ y := d.op.amp (s,j) y
  contraction v := by
    simp only [Fintype.sum_unique]
    have hp := d.op.preserves (v ())
    rw [Fintype.sum_prod_type] at hp
    rw [← hp]
    exact single_le_sum (f := fun z : Q => ∑ j : d.Env, ‖∑ y,
      d.op.amp (z,j) y * v () y‖ ^ 2) (fun _ _ => by positivity) (mem_univ s)

theorem Decoder.outcome_prob (d : Decoder Y) (s : Q) (v : Y → ℂ) :
    (d.outcome s).prob (fun _ => v) = ∑ j : d.Env, ‖∑ y, d.op.amp (s,j) y * v y‖ ^ 2 := by
  simp only [outcome, Effect.prob, Fintype.sum_unique]
  rfl

theorem Decoder.outcome_total (d : Decoder Y) {K : Type} [Fintype K]
    (m : K → Y → ℂ) (hm : (∑ k, ∑ y, ‖m k y‖ ^ 2) = 1) :
    (∑ s, ∑ k, (d.outcome s).prob (fun _ => m k)) = 1 := by
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) hm
  simp only [Decoder.outcome_prob]
  have hd := d.op.preserves (m k)
  rw [Fintype.sum_prod_type] at hd
  exact hd

variable {w : Source L R} {e : BitEncoders n L R X Y U V} {u p : ℝ}

theorem bitDistance_lower (h : BitErrors w e u p) {x y : Word n} (hxy : ip x y = true) :
    1 - 2*u ≤ bitDistance w e x y := by
  obtain ⟨d,hd⟩ := h.1 x y hxy
  have hh := recover_le_optimal (Selector.source w) (Selector.enc e) x y d
  rw [Selector.recover_enc, bitGuess, Fin.sum_univ_two] at hh
  rw [Selector.distance_eq]
  linarith [hd 0, hd 1]

theorem bitDistance_upper (h : BitErrors w e u p) {x y : Word n} (hxy : ip x y = false) :
    bitDistance w e x y ≤ 2*p := by
  obtain ⟨K, _, m, hm, hs⟩ := h.2 x y hxy
  have hsup : sSup (Set.range (bitGuess w e x y)) ≤ (1+2*p)/2 := by
    refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
    rintro _ ⟨d,rfl⟩
    unfold bitGuess
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ ∑ s, ((∑ k, (d.outcome s).prob (fun _ => m k)) + p) := by
        refine sum_le_sum fun s _ => ?_
        have hv := (abs_le.mp (hs s (d.outcome s))).2
        rw [add_comm, ← sub_le_iff_le_add]
        simpa only [bitCorrect, Decoder.outcome_prob] using hv
      _ = _ := by
        rw [sum_add_distrib, d.outcome_total m hm, Fin.sum_univ_two, two_mul]
  unfold bitDistance
  linarith

theorem bit_imperfect_of_bit (main : BitBound) : BitImperfectBound := by
  intro u p hup
  obtain ⟨c,hc,m,H⟩ := main (1 - 2*u - 2*p) (by linarith)
  refine ⟨c,hc,max 1 m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn₁,hnm⟩ := max_le_iff.mp hn
  exact H n hnm L R X Y U V w e (sub_le_sub
    (classMean_lower hn₁ fun _ _ hxy => bitDistance_lower h hxy)
    (classMean_upper hn₁ fun _ _ hxy => bitDistance_upper h hxy))

end
end QuantumCDS
