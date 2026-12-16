import Quantum.Output
import Quantum.OutputVectors
import Quantum.Projection
import Quantum.ProjectionNuclear
import Quantum.MessageBudget

/-!
# Charging communication

Use the original output states and approximate their scalar entries by
one common family of projections. The error on each entry is small enough
to give the required trace norm estimate, regardless of the dimension of
the source. No approximation enters the optimal guessing probabilities.
-/
namespace QuantumCDS
open Finset

variable {n : ℕ} {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] (w : Source L R) (e : Encoders n L R X Y U V)

namespace Message

include w e in
theorem nonempty : Nonempty ((Q × U) × V) := by
  by_contra h
  have : IsEmpty ((Q × U) × V) := not_nonempty_iff.mp h
  have ht := (output_density w e (fun _ => false) (fun _ => false)).2
  simp [Matrix.trace] at ht

theorem approximate [Nonempty U] [Nonempty V] [DecidableEq U] [DecidableEq V] :
    ApproxRank (output w e) 64 (budget n (communication U V)) := by
  intro ξ hξ hξ1
  let D := (Fintype.card ((Q × U) × V) : ℝ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Fintype.card_pos (α := ((Q × U) × V))
  have hD' : 0 < D := by linarith
  have ha : 0 < ξ/D^2 := by positivity
  have ha1 : ξ/D^2 < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [one_le_pow₀ hD (n:=2)])
  obtain ⟨K,instK,a,b,hu,hv,he⟩ := output_vectors w e
  let u := fun p : Word n × (Q × U) × (Q × U) => a p.1 p.2.1 p.2.2
  let v := fun p : Word n × V × V => b p.1 p.2.1 p.2.2
  obtain ⟨r,A,B,hr,hab⟩ := approx_inner u v (fun p => hu _ _ _) (fun p => hv _ _ _) ha ha1
  let T : Table n (Q × U) V :=
    fun x y i j => ∑ t, A (x,i.1,j.1) t * B (y,i.2,j.2) t
  refine ⟨T, r, ⟨fun x i j => A (x,i,j), fun y k l => B (y,k,l), fun _ _ _ _ _ _ => rfl⟩, ?_, ?_⟩
  · have hsize : 4*(Fintype.card (Word n × (Q × U) × (Q × U)) : ℝ) *
          (Fintype.card (Word n × V × V) : ℝ) = 4*((2:ℝ)^n * D)^2 := by
      simp only [D, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hsize] at hr
    unfold budget
    rw [← log_dim]
    exact log_rank n hD hξ hξ1 (by positivity) hr
  · intro x y
    have hentry : ∀ i j, ‖(output w e x y - T x y) i j‖ ≤ ξ/D^2 := by
      rintro ⟨i,k⟩ ⟨j,l⟩
      rw [Matrix.sub_apply, he]
      exact hab (x,i,j) (y,k,l)
    refine (nuclear_of_entrywise ha.le hentry).trans_eq ?_
    change D^2 * (ξ/D^2) = ξ
    field_simp

end Message

theorem message_preparation : MessagePreparation := by
  intro η hη _
  refine ⟨64, by norm_num, ?_⟩
  intro n L R X Y U V _ _ _ _ _ _ _ _ w e
  classical
  obtain ⟨⟨_,u⟩,v⟩ := Message.nonempty w e
  have : Nonempty U := ⟨u⟩
  have : Nonempty V := ⟨v⟩
  refine ⟨U, V, inferInstance, inferInstance, inferInstance, inferInstance,
    output w e, ⟨?_, Message.approximate w e⟩, ?_⟩
  · intro x y
    exact ⟨output_density w e x y,
      density_bounded (output_density w e x y) (Message.dim_le n U V)⟩
  · intro x y
    rw [best_eq, sub_self, abs_zero]
    exact hη.le

end QuantumCDS
