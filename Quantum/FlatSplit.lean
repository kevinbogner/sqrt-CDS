import Quantum.FlatChannel

/-!
# Copying local labels

Each active output basis state names a pair consisting of the old
index and a copy label. The channel coherently copies the label to the
discarded register. Forgetting the retained label then implements a
dephasing channel whose coefficient vectors are the label amplitudes.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


structure Split (U A T : Type) [Fintype T] where
  code : A ↪ U × T
  z : U → T → ℂ
  unit : ∀ u, ∑ t, ‖z u t‖ ^ 2 = 1
  support : ∀ u t, z u t ≠ 0 → (u,t) ∈ Set.range code

namespace Split

def prod (d : Split U A T) (b : Split V B H) : Split (U × V) (A × B) (T × H) where
  code := {
    toFun := fun p => (((d.code p.1).1, (b.code p.2).1), (d.code p.1).2, (b.code p.2).2)
    inj' := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (d.code.injective (Prod.ext h.1.1 h.2.1))
        (b.code.injective (Prod.ext h.1.2 h.2.2))
  }
  z := fun u t => d.z u.1 t.1 * b.z u.2 t.2
  unit u := by
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, b.unit, mul_one, d.unit]
  support u t h := by
    obtain ⟨a,ha⟩ := d.support _ _ (left_ne_zero_of_mul h)
    obtain ⟨c,hc⟩ := b.support _ _ (right_ne_zero_of_mul h)
    refine ⟨(a,c), ?_⟩
    change (((d.code a).1, (b.code c).1), (d.code a).2, (b.code c).2) = _
    rw [ha,hc]

variable [DecidableEq T] (d : Split U A T)

def copy (v : Wave X U) : Wave (X × T) A := fun s x a =>
  if (d.code a).2 = x.2 then d.z (d.code a).1 x.2 * v s x.1 (d.code a).1 else 0

def op : Iso U (A × T) := by
  classical
  refine ⟨fun p u => if (d.code p.1).2 = p.2 then
    (if (d.code p.1).1 = u then d.z u p.2 else 0) else 0, ?_⟩
  intro c
  rw [Fintype.sum_prod_type]
  have he (a : A) (t : T) : (∑ u, (if (d.code a).2 = t then
      (if (d.code a).1 = u then d.z u t else 0) else 0) * c u) =
      if (d.code a).2 = t then d.z (d.code a).1 t * c (d.code a).1 else 0 := by
    by_cases h : (d.code a).2 = t <;> simp [h]
  simp only [he, apply_ite (fun x : ℂ => ‖x‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_ite_eq, mem_univ, ite_true]
  calc
    _ = ∑ p : U × T, ‖d.z p.1 p.2 * c p.1‖ ^ 2 := by
      refine Fintype.sum_of_injective d.code d.code.injective _ _ ?_ (fun _ => rfl)
      intro p hp
      have hh : d.z p.1 p.2 = 0 := by
        by_contra hn
        exact hp (d.support _ _ hn)
      simp [hh]
    _ = _ := by
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← sum_mul, d.unit, one_mul]

omit [Fintype X] in
theorem copy_eq (v : Wave X U) : d.copy v = channel d.op v := by
  classical
  funext s x a
  by_cases h : (d.code a).2 = x.2 <;> simp [channel, op, copy, h]

theorem copy_mass (v : Wave X U) : mass (d.copy v) = mass v := d.copy_eq v ▸ channel_mass d.op v

theorem copy_upper (v : Wave X U) : value (d.copy v) ≤ value v := by
  rw [copy_eq]
  exact channel_value _ _

def smear (v : Wave X U) : Wave (X × T) U := fun s x u => d.z u x.2 * v s x.1 u

def duplicate (w : Wave (X × T) U) : Wave ((X × T) × T) U :=
  fun s x u => if x.1.2 = x.2 then w s x.1 u else 0

theorem duplicate_score (w : Wave (X × T) U) (b : Decoder U) :
    score (duplicate w) b = score w b := by
  simp only [score, Fintype.sum_prod_type, duplicate]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  rw [sum_eq_single t]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [Fintype X] in
theorem uncopy (v : Wave X U) :
    channel (embedIso d.code) (d.copy v) = duplicate (d.smear v) := by
  classical
  funext s x u
  by_cases he : (u,x.2) ∈ Set.range d.code
  · obtain ⟨a,ha⟩ := he
    simp only [channel, embedIso, ite_mul, one_mul, zero_mul, ← ha, d.code.injective.eq_iff,
      sum_ite_eq', mem_univ, ite_true]
    simp [copy, smear, duplicate, ha, eq_comm]
  · have hh : ∀ a, d.code a ≠ (u,x.2) := fun a h => he ⟨a,h⟩
    have hz : d.z u x.2 = 0 := not_ne_iff.mp fun h => he (d.support _ _ h)
    by_cases hx : x.1.2 = x.2 <;> simp [channel, embedIso, duplicate, smear, hh, hx, hz]

theorem copy_lower (v : Wave X U) : value (d.smear v) ≤ value (d.copy v) := by
  apply value_le
  intro b
  rw [← duplicate_score (d.smear v) b, ← d.uncopy]
  exact (score_le_value _ _).trans (channel_value _ _)

end Split

end
end QuantumCDS.Flat
