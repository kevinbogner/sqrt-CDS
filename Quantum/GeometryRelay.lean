import Quantum.GeometryTile

/-! # Charging an index sent to a different position in the plane -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
noncomputable section

variable {X Y Z R : Type} {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {p q : ℝ} {f : X → Y} {g : X → Z}

def Relay (L : Layout Plane X) (M : Layout Plane Y) (f : X → Y) (p : ℝ) : Prop :=
  ∀ (R : Type) [Finite R] (D : Layout Plane R) (u : R → X), D.Local L u →
    ∀ {a : ℝ} {V : R × Y → ℂ}, TP (D.prod M) V a → TP D (fun r => V (r,f (u r))) (a+p)

lemma relay_local [Finite Y] (h : L.Local M f) : Relay L M f 0 := by
  intro R _ D u hu a V hV
  rw [add_zero]
  exact hV.pull (D.local_id.prod (h.comp hu))

lemma relocate [Finite Y] {s : Plane} (t : Plane) (h : L.At s f) :
    Relay L (Layout.atom t Y) f (dist s t * bits Y) := by
  intro R _ D u hu a V hV
  exact hV.send (s := s) (g := fun r => f (u r)) (fun _ _ h' => h _ _ (hu _ h'))

lemma Relay.pair [Finite Y] [Finite Z] (h : Relay L M f p) (k : Relay L N g q) :
    Relay L (M.prod N) (fun x => (f x,g x)) (p+q) := by
  intro R _ D u hu a V hV
  let V' : (R × Y) × Z → ℂ := fun z => V (z.1.1,z.1.2,z.2)
  have he : TP ((D.prod M).prod N) V' a :=
    hV.pull (M := (D.prod M).prod N) (f := fun z : (R × Y) × Z => (z.1.1,z.1.2,z.2))
      (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩)
  have hr := k _ (D.prod M) (fun z => u z.1) (hu.comp (D.local_fst M)) he
  rw [add_comm p q, ← add_assoc]
  exact h _ D u hu hr

lemma Relay.thenLocal [Finite Y] [Finite Z] {v : Y → Z} (h : Relay L M f p) (k : M.Local N v) :
    Relay L N (fun x => v (f x)) p := by
  intro R _ D u hu a V hV
  exact h _ D u hu (hV.pull (f := fun z : R × Y => (z.1,v z.2))
    ((D.local_fst M).prod (k.comp (D.local_snd M))))

lemma Relay.tp [Finite X] [Finite Y] {T : Y → ℂ} (h : Relay L M f p) (ht : TP M T q) :
    TP L (fun x => T (f x)) (q+p) :=
  h _ L id L.local_id (ht.pull (L.local_snd M))

lemma Relay.gather [Finite X] [Finite Y] {s : Plane}
    (h : Relay L M f p) (hs : ∀ x y, M.rel s x y → x = y) (T : Y → ℂ) :
    TP L (fun x => T (f x)) p := by
  have ht : M.At s T := fun x y h' => congrArg T (hs x y h')
  simpa only [zero_add] using h.tp ht.tp

lemma dist_pt (x y a b : ℝ) :
    dist (pt x y) (pt a b) = Real.sqrt ((x-a)^2+(y-b)^2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt,Fin.sum_univ_two,Real.dist_eq]

lemma bits_word (m : ℕ) : bits (Word m) = m := by
  simp [bits,Word,Nat.card_eq_fintype_card,Real.logb_pow]

end
end QuantumCDS.Geometry
