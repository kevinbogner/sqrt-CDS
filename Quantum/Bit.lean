import Quantum.BitChannels
import Quantum.Inputs

/-!
# Disclosure of a bit by quantum messages

The shared selector divides the gap of the conditional means by four.
It leaves the message spaces unchanged and adds one bit to each marginal
entropy. Absorbing that bit into the lower bound changes only its constant.
-/
namespace QuantumCDS
open Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem Selector.distance_mean (w : Source L R) (e : BitEncoders n L R X Y U V)
    (hn : 1 ≤ n) (b : Bool) :
    classMean b (bitDistance w e) = 4 * classMean b (optimal (source w) (enc e)) - 1 := by
  apply mul_left_cancel₀ (size_pos hn b).ne'
  rw [size_classMean hn, mul_sub, mul_left_comm, size_classMean hn, mul_one]
  unfold size total
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ip x y = b
  · simpa only [h, ↓reduceIte] using distance_eq w e x y
  · simp [h]

theorem bit_of_disclosure (main : DisclosureBound) : BitBound := by
  intro g hg
  obtain ⟨c,hc,m,H⟩ := main (g/4) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_ge ((2/c)^2)
  refine ⟨c/2, by positivity, max 1 (max m k), ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn₁,hnmk⟩ := max_le_iff.mp hn
  obtain ⟨hnm,hnk⟩ := max_le_iff.mp hnmk
  rw [Selector.distance_mean w e hn₁, Selector.distance_mean w e hn₁] at h
  obtain ⟨hs,hm⟩ := H n hnm (L × Q) (R × Q) X (Q × Y) U V
    (Selector.source w) (Selector.enc e) (by linarith)
  rw [Selector.shared_source] at hs
  have hroot : 2/c ≤ Real.sqrt n := by
    have hsq := hk.trans (Nat.cast_le.mpr hnk)
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have htwo := (div_le_iff₀ hc).mp hroot
  constructor <;> linarith

end QuantumCDS
