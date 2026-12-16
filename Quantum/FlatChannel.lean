import Quantum.FlatValue

/-!
# Changes of the retained register with additional discarded labels

A decoder can first apply any isometric channel, keeping its discarded
label in the decoder environment. We use this both to add a random copy
label and to forget the label on a copied register.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


def channel (a : Iso U (A × T)) (v : Wave X U) : Wave (X × T) A :=
  fun s x i => ∑ u, a.amp (i,x.2) u * v s x.1 u

abbrev afterChannel (a : Iso U (A × T)) (d : Decoder A) : Decoder U where
  Env := T × d.Env
  op := {
    amp := fun p u => ∑ i, d.op.amp (p.1,p.2.2) i * a.amp (i,p.2.1) u
    preserves := by
      intro c
      have he (s : Q) (t : T) (j : d.Env) :
          (∑ u, (∑ i, d.op.amp (s,j) i * a.amp (i,t) u) * c u) =
            ∑ i, d.op.amp (s,j) i * ∑ u, a.amp (i,t) u * c u := by
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      rw [← a.preserves c]
      simp only [Fintype.sum_prod_type, he]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← Fintype.sum_prod_type' (fun s j => ‖∑ i, d.op.amp (s,j) i *
        ∑ u, a.amp (i,t) u * c u‖ ^ 2)]
      exact d.op.preserves _
  }

theorem after_score (a : Iso U (A × T)) (v : Wave X U) (d : Decoder A) :
    score (channel a v) d = score v (afterChannel a d) := by
  simp only [score, Fintype.sum_prod_type, channel, afterChannel, mul_sum, sum_mul, mul_assoc]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  congr 2
  exact sum_congr rfl fun s _ => sum_comm

theorem channel_value (a : Iso U (A × T)) (v : Wave X U) :
    value (channel a v) ≤ value v := by
  apply value_le
  intro d
  rw [after_score]
  exact score_le_value _ _

theorem channel_mass (a : Iso U (A × T)) (v : Wave X U) : mass (channel a v) = mass v := by
  simp only [mass, channel, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
  have h := a.preserves (v s x)
  rw [Fintype.sum_prod_type] at h
  exact sum_comm.trans h

theorem transfer {v w : Wave X U} (h : mass v = 1) {η : ℝ} (hη : 0 < η)
    (hw : mass (v - w) ≤ η ^ 2 / 4) : value v ≤ value w + η := by
  apply value_le
  intro d
  have hh := score_diff v w d (half_pos hη)
  have hv := (score_le_mass v d).trans_eq h
  have h' := (score_le_mass (v-w) d).trans hw
  have h'' : score v d ≤ score w d + η := by
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [hh, h', mul_le_mul_of_nonneg_left hv (sq_nonneg η)]
  exact h''.trans (add_le_add_left (score_le_value w d) η)

def embedIso (e : A ↪ U) : Iso A U := by
  classical
  refine ⟨fun u a => if e a = u then 1 else 0, ?_⟩
  intro c
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro u hu
    simp [show ∀ a, e a ≠ u from fun a h => hu ⟨a,h⟩]
  · intro a
    simp [e.injective.eq_iff]


end
end QuantumCDS.Flat
