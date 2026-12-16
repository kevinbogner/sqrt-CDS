import Quantum.FlatFrame
import Quantum.Stability

/-!
# Processing the retained register

Composing a channel with any decoder gives a decoder. In particular,
changing bases in the retained and discarded registers preserves the
optimal Bell score.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

open Matrix

theorem score_le_value (v : Wave X Y) (d : Decoder Y) : score v d ≤ value v := by
  apply le_csSup _ (Set.mem_range_self d)
  exact ⟨mass v, by rintro _ ⟨d',rfl⟩; exact score_le_mass _ _⟩

theorem value_le (v : Wave X Y) {a : ℝ} (h : ∀ d, score v d ≤ a) : value v ≤ a :=
  csSup_le ⟨_, Decoder.discard Y, rfl⟩ (by rintro _ ⟨d,rfl⟩; exact h d)

def process (a : Iso Y A) (b : Iso X B) (v : Wave X Y) : Wave B A :=
  fun s x y => pair a b (fun u t => v s t u) y x

theorem process_score (a : Iso Y A) (b : Iso X B) (v : Wave X Y) (d : Decoder A) :
    score (process a b v) d = score v ⟨d.Env, comp d.op a⟩ := by
  have he (j : d.Env) (x : B) :
      (∑ s, ∑ y, d.op.amp (s,j) y * process a b v s x y) =
      ∑ t, b.amp x t * ∑ s, ∑ u, (comp d.op a).amp (s,j) u * v s t u := by
    conv_rhs => simp only [mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    change (∑ y, d.op.amp (s,j) y * pair a b (fun u t => v s t u) y x) = _
    rw [← pair_comp_left, pair_swap]
    simp only [pair, mul_sum]
  simp only [score, he]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => b.preserves _

theorem process_value (a : Iso Y A) (b : Iso X B) (v : Wave X Y) :
    value (process a b v) ≤ value v := by
  apply value_le
  intro d
  rw [process_score]
  exact score_le_value _ _

def both (a : Iso U A) (b : Iso V B) : Iso (U × V) (A × B) where
  amp := fun p q => a.amp p.1 q.1 * b.amp p.2 q.2
  preserves v := by
    simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum]
    exact pair_preserves a b (fun u v' => v (u,v'))

theorem join_turn (f : Frame I Q U X) (g : Frame I Unit V Y)
    (a : Iso U A) (b : Iso V B) (r : Iso X L) (t : Iso Y R) :
    join (turn f a r) (turn g b t) = process (both a b) (both r t) (join f g) := by
  funext s x u
  simp only [process, pair, both, join, turn, Fintype.sum_prod_type, mul_sum, sum_mul]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j
    arg 2; ext k; rw [sum_comm]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_rhs => arg 2; ext i; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => arg 2; ext z; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem process_mass (a : Iso Y A) (b : Iso X B) (v : Wave X Y) :
    mass (process a b v) = mass v := by
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact pair_preserves a b (fun u t => v s t u)

omit [Fintype I] [Fintype S] in
theorem turn_inverse [DecidableEq U] [DecidableEq X] (f : Frame I S U X)
    (a : unitaryGroup U ℂ) (b : unitaryGroup X ℂ) :
    turn (turn f (unitIso a) (unitIso b)) (unitIso (star a)) (unitIso (star b)) = f := by
  funext i s
  simpa only [turn, star_star] using pair_inverse (star a) (star b) (f i s)

theorem join_turn_value [DecidableEq U] [DecidableEq X] [DecidableEq V] [DecidableEq Y]
    (f : Frame I Q U X) (g : Frame I Unit V Y) (a : unitaryGroup U ℂ)
    (b : unitaryGroup X ℂ) (r : unitaryGroup V ℂ) (t : unitaryGroup Y ℂ) :
    value (join (turn f (unitIso a) (unitIso b)) (turn g (unitIso r) (unitIso t))) =
      value (join f g) := by
  apply le_antisymm
  · rw [join_turn]
    exact process_value _ _ _
  · conv_lhs =>
      rw [← turn_inverse f a b, ← turn_inverse g r t, join_turn]
    exact process_value _ _ _

end
end QuantumCDS.Flat
