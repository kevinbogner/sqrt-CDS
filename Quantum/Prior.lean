import Quantum.FlatPrior
import Quantum.FlatPrepare

/-!
# Preparation at the cost of the smaller prior register

Absorb the larger register into its local frame, diagonalize both pairs
of aggregate marginal matrices, and split the retained rows. No label
of the ensemble is exposed to the decoder.
-/
namespace QuantumCDS
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
open Flat Compression Matrix

private theorem index_positive {I : Type} [Fintype I] (f : Frame I Q U X) (g : Frame I Unit V Y)
    (hm : mass (Flat.join f g) = 1) : 1 ≤ Fintype.card I := by
  by_contra! h
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
  simp [mass, Flat.join] at hm

theorem prior_preparation : PriorPreparation := by
  classical
  intro η hη hη'
  obtain ⟨C,hC,hc⟩ := choices (show 0 < η ^ 2 / 32 by positivity) (by nlinarith)
  refine ⟨2+2*C,by linarith,?_⟩
  intro n L R X Y U V _ _ _ _ _ _ _ _ w e
  obtain ⟨I,A,B,_,_,_,f,g,hi,hf,hg,hfc,hgc,ho⟩ := frame_split w e
  have hid := index_positive (f default) (g default) (ho default default).1
  choose a b hab using fun x => axes (f x)
  choose r t hrt using fun y => axes (g y)
  let F := fun x => turn (f x) (unitIso (a x)) (unitIso (b x))
  let G := fun y => turn (g y) (unitIso (r y)) (unitIso (t y))
  have hF : ∀ x, Thin (F x) := fun x => turn_thin (hf x) _ _
  have hG : ∀ y, Thin (G y) := fun y => turn_thin (hg y) _ _
  have hFc : Consistent F := turn_consistent hfc _ _
  have hGc : Consistent G := turn_consistent hgc _ _
  have hm (x y : Word n) : mass (Flat.join (F x) (G y)) = 1 := by
    unfold F G
    rw [join_turn, process_mass, (ho x y).1]
  have hu (x y : Word n) : (∑ u, ∑ i, edge (F x) (G y) u i) = 1 :=
    (join_mass _ _).symm.trans (hm x y)
  have hv (y x : Word n) : (∑ v, ∑ j, edge (G y) (F x) v j) = 1 :=
    (edge_symm _ _).trans (hu x y)
  obtain ⟨D,hD,d,z,hz,hd,hdr⟩ := hc n I Q U A Unit V B hid (by simp [Q]) F G hF hG hGc hab hu
  obtain ⟨E,hE,k,o,ho',hk,hkr⟩ := hc n I Unit V B Q U A hid (by simp) G F hG hF hFc hrt hv
  have : NeZero D := ⟨by omega⟩
  have : NeZero E := ⟨by omega⟩
  let P := fun x => (d x).spread (F x)
  let R' := fun y => (k y).spread (G y)
  refine ⟨Fin D, Fin E, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x y => present (Flat.join (P x) (R' y)), ?_, ?_⟩
  · dsimp only
    rw [← hi]
    refine prepare hC hid P R' ?_ ?_ ?_
    · simpa only [Fintype.card_fin] using hd
    · simpa only [Fintype.card_fin] using hk
    · exact fun x y => ((d x).spread_mass (k y) (F x) (G y)).trans (hm x y)
  · intro x y
    have hh := (d x).spread_close (k y) (hz x) (ho' y) (hm x y) hη (hdr x y) (hkr y x)
    have hw : value (Flat.join (F x) (G y)) = optimal w e x y :=
      (join_turn_value _ _ _ _ _ _).trans (ho x y).2
    rw [present_best, ← hw]
    exact hh
end
end QuantumCDS
