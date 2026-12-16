import Quantum.FlatError

/-!
# Copying both sides

The tensor product of the two channels produces the joint wave of the
two new local frames, up to reordering the four discarded registers.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

namespace Split
variable [DecidableEq T] [DecidableEq H] (d : Split U A T) (b : Split V B H)

omit [Fintype U] [Fintype X] [Fintype V] [Fintype Y] [Fintype A] [Fintype B] in
theorem spread_join (f : Frame I Q U X) (g : Frame I Unit V Y) (s : Q)
    (p : (X × T) × (Y × H)) (q : A × B) :
    join (d.spread f) (b.spread g) s p q =
      (d.prod b).copy (join f g) s ((p.1.1,p.2.1),p.1.2,p.2.2) q := by
  have hc : (d.prod b).code q = (((d.code q.1).1, (b.code q.2).1), (d.code q.1).2, (b.code q.2).2) := rfl
  have hz : (d.prod b).z = fun u t => d.z u.1 t.1 * b.z u.2 t.2 := rfl
  simp only [join, spread, copy, hc, hz, Prod.mk.injEq]
  by_cases h : (d.code q.1).2 = p.1.2
  · by_cases h' : (b.code q.2).2 = p.2.2
    · simp only [h,h', and_self, ite_true, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [h']
  · simp [h]

theorem spread_mass (f : Frame I Q U X) (g : Frame I Unit V Y) :
    mass (join (d.spread f) (b.spread g)) = mass (join f g) := by
  rw [← (d.prod b).copy_mass (join f g)]
  refine sum_congr rfl fun s _ => ?_
  refine Fintype.sum_equiv (Equiv.prodProdProdComm X T Y H) _ _ fun p => ?_
  exact sum_congr rfl fun q _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (d.spread_join b f g s p q)

omit [Fintype U] [Fintype V] in
theorem spread_value (f : Frame I Q U X) (g : Frame I Unit V Y) :
    value (join (d.spread f) (b.spread g)) = value ((d.prod b).copy (join f g)) := by
  suffices hh : score (join (d.spread f) (b.spread g)) = score ((d.prod b).copy (join f g)) from
    by rw [value, value, hh]
  funext r
  simp only [score]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodProdProdComm X T Y H) _ _ fun p => ?_
  simp only [spread_join]
  rfl

theorem spread_close {f : Frame I Q U X} {g : Frame I Unit V Y}
    {z : X → T → ℂ} {w : Y → H → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1)
    (hw : ∀ y, ∑ t, ‖w y t‖ ^ 2 = 1) (hm : mass (join f g) = 1) {η : ℝ} (hη : 0 < η)
    (hf : d.risk z f g ≤ η ^ 2 / 32) (hg : b.risk w g f ≤ η ^ 2 / 32) :
    |value (join (d.spread f) (b.spread g)) - value (join f g)| ≤ η := by
  rw [spread_value]
  refine (d.prod b).copy_close (z := fun p t => z p.1 t.1 * w p.2 t.2) ?_ hm hη ?_
  · intro p
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, hw, mul_one, hz]
  · exact (d.pair_error b z w f g).trans (by linarith)

end Split

end
end QuantumCDS.Flat
