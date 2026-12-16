import Quantum.Output

/-! # Local matrix coefficients for a density after the two channels -/
namespace QuantumCDS
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

namespace Output

def effect (f g : X → L → ℂ) (i j : L) : ℂ :=
  ∑ t, f t i * star (g t j)

def aSlice (e : Encoders n L R X Y U V) (x : Word n) (i : Q × U) (t : X) (l : L) : ℂ :=
  (e.a x).amp (i.1,t,i.2) l

def bSlice (e : Encoders n L R X Y U V) (y : Word n) (k : V) (z : Y) (r : R) : ℂ :=
  (e.b y).amp (z,k) r

def alice (e : Encoders n L R X Y U V) (x : Word n) (i j : Q × U) :=
  effect (aSlice e x i) (aSlice e x j)

def bob (e : Encoders n L R X Y U V) (y : Word n) (k l : V) :=
  effect (bSlice e y k) (bSlice e y l)

variable (w : Source L R) (e : Encoders n L R X Y U V)
  (x y : Word n) (i j : Q × U) (k l : V)

theorem component (z : Pure L R) :
    (∑ t, e.wave z x y i.1 t (i.2,k) * star (e.wave z x y j.1 t (j.2,l))) =
    ∑ r, ∑ m, (∑ j', alice e x i j j' m * z.amp j' r) *
      (∑ t, bob e y k l r t * star (z.amp m t)) := by
  rw [Fintype.sum_prod_type]
  simp only [Encoders.wave, encode, star_sum, star_mul, mul_sum, sum_mul,
    alice, bob, effect, aSlice, bSlice]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext b; rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]
    arg 2; ext l; rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]
    arg 2; ext b; rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem entry :
    output w e x y (i,k) (j,l) =
    ∑ h, (w.p h : ℂ) * ∑ r, ∑ m, (∑ j', alice e x i j j' m * (w.state h).amp j' r) *
      (∑ t, bob e y k l r t * star ((w.state h).amp m t)) := by
  exact sum_congr rfl fun h _ => congrArg ((w.p h : ℂ) * ·) (component e x y i j k l _)

theorem split :
    output w e x y (i,k) (j,l) =
    ∑ u, ∑ m, alice e x i j u m *
      ∑ r, ∑ t, bob e y k l r t * w.density (u,r) (m,t) := by
  rw [entry]
  simp only [Source.density, mul_sum, sum_mul]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext r; rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
    arg 2; ext t; rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext m; rw [sum_comm]
    arg 2; ext r; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype A] [Fintype B] in
theorem from_index {M : Table n A B} (u : Word n → A → A → L → L → ℂ)
    (v : Word n → B → B → L → L → ℂ)
    (he : ∀ x y i j k l, M x y (i,k) (j,l) = ∑ p, ∑ q, u x i j p q * v y k l p q) :
    HasRank M (Fintype.card L ^ 2) := by
  let e := Fintype.equivFinOfCardEq (α := L × L)
    (by rw [Fintype.card_prod, sq] : Fintype.card (L × L) = Fintype.card L ^ 2)
  refine ⟨fun x i j t => u x i j (e.symm t).1 (e.symm t).2,
          fun y k l t => v y k l (e.symm t).1 (e.symm t).2, ?_⟩
  intro x y i j k l
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, he]
  simp

theorem rank_left : HasRank (output w e) (Fintype.card L ^ 2) :=
  from_index (alice e) (fun y k l u m =>
    ∑ r, ∑ t, bob e y k l r t * w.density (u,r) (m,t)) (split w e)

theorem rank_right : HasRank (output w e) (Fintype.card R ^ 2) := by
  refine from_index (fun x i j r t => ∑ u, ∑ m, alice e x i j u m * w.density (u,r) (m,t))
    (bob e) ?_
  intro x y i j k l
  rw [split]
  simp only [mul_sum, sum_mul]
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext r
    arg 2; ext u; rw [sum_comm]
  conv_lhs =>
    arg 2; ext r; rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
end Output

theorem output_rank (w : Source L R) (e : Encoders n L R X Y U V) :
    HasRank (output w e) (min (Fintype.card L) (Fintype.card R) ^ 2) := by
  rcases min_choice (Fintype.card L) (Fintype.card R) with h | h
  · rw [h]; exact Output.rank_left w e
  · rw [h]; exact Output.rank_right w e

end
end QuantumCDS
