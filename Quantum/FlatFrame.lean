import Quantum.OutputVectors
import Quantum.Basis

/-!
# Local arrays with a common summation index

The index type I will have the dimension of the smaller shared register.
A frame has a spectator register S, a retained register U and a discarded
register X. Alice's spectator is the reference qubit and Bob's is trivial.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


abbrev Frame (I S U X : Type) := I → S → U → X → ℂ

def energy (f : Frame I S U X) (c : I → ℂ) : ℝ :=
  ∑ s, ∑ u, ∑ x, ‖∑ i, f i s u x * c i‖ ^ 2

def Thin (f : Frame I S U X) : Prop :=
  ∀ i, ∑ s, ∑ u, ∑ x, ‖f i s u x‖ ^ 2 ≤ 1

def Consistent (f : Word n → Frame I S U X) : Prop :=
  ∀ p q c, energy (f p) c = energy (f q) c

def join (f : Frame I Q U X) (g : Frame I Unit V Y) : Wave (X × Y) (U × V) :=
  fun s x u => ∑ i, f i s u.1 x.1 * g i () u.2 x.2

def edge (f : Frame I S U X) (g : Frame I T V Y) (u : U) (x : X) : ℝ :=
  ∑ s, energy g (fun i => f i s u x)

theorem edge_symm (f : Frame I S U X) (g : Frame I T V Y) :
    (∑ u, ∑ x, edge f g u x) = ∑ v, ∑ y, edge g f v y := by
  let h := fun u x s t v y => ‖∑ i, g i t v y * f i s u x‖ ^ 2
  calc
    _ = ∑ p : U × X × S, ∑ q : T × V × Y, h p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type, edge, energy, h]
    _ = ∑ q : T × V × Y, ∑ p : U × X × S, h p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, h, edge, energy]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x _ =>
        by simp only [mul_comm (g _ _ _ _)]

theorem join_mass (f : Frame I Q U X) (g : Frame I Unit V Y) :
    mass (join f g) = ∑ u, ∑ x, edge f g u x := by
  simp only [mass, join, Fintype.sum_prod_type, edge, energy,
    Fintype.sum_unique, mul_comm (g _ _ _ _)]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

omit [Fintype X] [Fintype U] in
theorem edge_eq (f : Frame I S U X) {g : Word n → Frame I T V Y} (hg : Consistent g)
    (p q : Word n) : edge f (g p) = edge f (g q) := by
  funext u x
  exact sum_congr rfl fun s _ => hg p q _

def turn (f : Frame I S U X) (a : Iso U A) (b : Iso X B) : Frame I S A B :=
  fun i s => pair a b (f i s)

theorem turn_energy (f : Frame I S U X) (a : Iso U A) (b : Iso X B) (c : I → ℂ) :
    energy (turn f a b) c = energy f c := by
  refine sum_congr rfl fun s _ => Eq.trans ?_ (pair_preserves a b
    (fun u x => ∑ i, f i s u x * c i))
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  simp only [turn, pair, sum_mul, mul_sum, mul_assoc]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

omit [Fintype I] in
theorem turn_thin {f : Frame I S U X} (hf : Thin f) (a : Iso U A) (b : Iso X B) :
    Thin (turn f a b) := by
  intro i
  simp only [turn, pair_preserves]
  exact hf i

theorem turn_consistent {f : Word n → Frame I S U X} (hf : Consistent f)
    (a : Word n → Iso U A) (b : Word n → Iso X B) :
    Consistent (fun p => turn (f p) (a p) (b p)) := by
  intro p q c
  rw [turn_energy, turn_energy, hf p q]

open scoped ComplexOrder
open Output

def present (v : Wave X (U × V)) := ∑ i, gram (unpack v i)

theorem present_density (v : Wave X (U × V)) (h : mass v = 1) : density (present v) := by
  refine ⟨Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [present, gram_trace, h, Complex.ofReal_one]

theorem present_response (v : Wave X (U × V)) (d : Decoder (U × V)) :
    response (present v) d = score v d := by
  change (contraction d (present v)).re / 2 = _
  simp only [present, contraction_sum, contraction_gram, ← Complex.ofReal_sum,
    Complex.ofReal_re, score]

def value (v : Wave X Y) : ℝ := sSup (Set.range (score v))

theorem present_best (v : Wave X (U × V)) : best (present v) = value v := by
  rw [best, value, show response (present v) = score v from funext (present_response v)]

end
end QuantumCDS.Flat
