import Quantum.Interfaces
import Quantum.Monogamy

/-!
# Simultaneous decoding

Apply the two isometries on disjoint registers. Either isometry preserves
the Bell-test probability on the opposite output, because it preserves
the norm after taking that Bell contraction.
-/

namespace QuantumCDS
noncomputable section
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Collect the two outputs of an isometric decoder. -/
private theorem preserve (d : Decoder X) (v : X → ℂ) :
    (∑ i : d.Env, ∑ a : Q, ‖∑ x, d.op.amp (a,i) x * v x‖ ^ 2) = ∑ x, ‖v x‖ ^ 2 := by
  have h := d.op.preserves v
  rw [Fintype.sum_prod_type_right] at h
  exact h

theorem score_le_mass (v : Wave X Y) (b : Decoder Y) : score v b ≤ mass v := by
  unfold score mass
  rw [sum_comm (f := fun s x => ∑ y, ‖v s x y‖ ^ 2), sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [sum_div]
  calc
    _ ≤ ∑ j : b.Env, ∑ s, ∑ z : Q, ‖∑ y, b.op.amp (z,j) y * v s x y‖ ^ 2 :=
      sum_le_sum fun j _ => bell_le_one (fun s z => ∑ y, b.op.amp (z,j) y * v s x y)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => preserve b (v s x)

private def joint (v : Wave X Y) (a : Decoder X) (b : Decoder Y)
    (i : a.Env) (j : b.Env) (s p q : Q) : ℂ :=
  ∑ x, a.op.amp (p,i) x * ∑ y, b.op.amp (q,j) y * v s x y

private theorem joint_swap (v : Wave X Y) (a : Decoder X) (b : Decoder Y)
    (i : a.Env) (j : b.Env) (s p q : Q) :
    joint v a b i j s p q = joint (swap v) b a j i s q p := by
  simp only [joint, swap, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

private theorem joint_score (v : Wave X Y) (a : Decoder X) (b : Decoder Y) :
    (∑ i : a.Env, ∑ j : b.Env, (∑ p, ‖∑ s, joint v a b i j s p s‖ ^ 2) / 2) =
       score v b := by
  unfold score
  simp only [← sum_div]
  rw [sum_comm, sum_comm (f := fun x j => ‖∑ s, ∑ y, b.op.amp (s,j) y * v s x y‖ ^ 2)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← preserve a (fun x => ∑ s, ∑ y, b.op.amp (s,j) y * v s x y)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  simp only [joint, mul_sum]
  rw [sum_comm]

private theorem joint_mass (v : Wave X Y) (a : Decoder X) (b : Decoder Y) :
    (∑ i : a.Env, ∑ j : b.Env, ∑ s, ∑ p, ∑ q, ‖joint v a b i j s p q‖ ^ 2) =
      mass v := by
  rw [sum_comm]
  calc
    _ = ∑ j : b.Env, ∑ s, ∑ q : Q, ∑ x, ‖∑ y, b.op.amp (q,j) y * v s x y‖ ^ 2 := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      conv_lhs =>
        arg 2
        ext i
        rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => preserve a (fun x => ∑ y, b.op.amp (q,j) y * v s x y)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      conv_lhs =>
        arg 2
        ext j
        rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => preserve b (v s x)

/-- Two independent decoders acting on a common wave satisfy Bell monogamy. -/
theorem score_add_le (v : Wave X Y) (a : Decoder X) (b : Decoder Y) :
    score (swap v) a + score v b ≤ 3 / 2 * mass v := by
  rw [← joint_score (swap v) b a, ← joint_score v a b, ← joint_mass v a b,
    sum_comm, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [← joint_swap v a b]
  exact bell_monogamy (joint v a b i j)

end
end QuantumCDS
