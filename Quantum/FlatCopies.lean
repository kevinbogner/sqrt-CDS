import Quantum.FlatSplit
import Quantum.FlatEdge

/-!
# Integer multiplicities and the operator bound on copied rows

A common register of dimension D can hold the variable number of active
pairs. Inactive pairs fill any spare coordinates. Splitting a row into
m equal copies divides its weight by m.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

variable {D : ℕ}

def labels (D m : ℕ) (t : Fin D) : ℂ :=
  if t.val < m then (Real.sqrt m : ℂ)⁻¹ else 0

theorem label_count {m : ℕ} (hm : m ≤ D) :
    (∑ t : Fin D, if t.val < m then 1 else 0) = m := by
  calc
    _ = ∑ _ : Fin m, 1 := by
      symm
      refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
      · intro t ht
        simp [show ¬t.val < m from fun h => ht ⟨⟨t.val,h⟩,rfl⟩]
      · intro t
        simp [t.isLt]
    _ = _ := by simp

theorem labels_sq {m : ℕ} (t : Fin D) :
    ‖labels D m t‖ ^ 2 = if t.val < m then (m:ℝ)⁻¹ else 0 := by
  by_cases h : t.val < m <;>
    simp [labels, h, Real.sq_sqrt]

theorem labels_unit {m : ℕ} (h : 1 ≤ m) (hm : m ≤ D) :
    ∑ t : Fin D, ‖labels D m t‖ ^ 2 = 1 := by
  have he (t : Fin D) : ‖labels D m t‖ ^ 2 =
      ((if t.val < m then 1 else 0 : ℕ) : ℝ) * (m:ℝ)⁻¹ := by
    by_cases ht : t.val < m <;> simp [labels_sq, ht]
  have hp : (0 : ℝ) < m := by exact_mod_cast h
  simp only [he, ← sum_mul, ← Nat.cast_sum, label_count hm, mul_inv_cancel₀ hp.ne']

theorem make_split [Nonempty U] (m : U → ℕ) (hm : ∀ u, 1 ≤ m u) (hs : ∑ u, m u ≤ D) :
    ∃ d : Split U (Fin D) (Fin D), d.z = fun u => labels D (m u) := by
  classical
  have hd (u : U) : m u ≤ D := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (mem_univ u)).trans hs
  let s := univ.filter (fun p : U × Fin D => p.2.val < m p.1)
  have hc : s.card ≤ D := by
    simp only [s, card_filter, Fintype.sum_prod_type, label_count (hd _)]
    exact hs
  have hu : D ≤ (univ : Finset (U × Fin D)).card := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨r, hr, _, hcr⟩ := exists_subsuperset_card_eq (subset_univ s) hc hu
  let e := (Fintype.equivFinOfCardEq (α := ↥r) (by simpa using hcr)).symm
  let c : Fin D ↪ U × Fin D := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨c, fun u => labels D (m u), fun u => labels_unit (hm u) (hd u), ?_⟩, rfl⟩
  intro u t h
  have ht : t.val < m u := by
    by_contra hn
    simp [labels, hn] at h
  have hp : (u,t) ∈ r := hr (mem_filter.mpr ⟨mem_univ _, ht⟩)
  let p : ↥r := ⟨(u,t),hp⟩
  refine ⟨e.symm p, ?_⟩
  change (e (e.symm p)).val = _
  rw [e.apply_symm_apply]

namespace Split
variable [DecidableEq T] (d : Split U A T)

def spread (f : Frame I S U X) : Frame I S A (X × T) :=
  fun i s a x => if (d.code a).2 = x.2 then d.z (d.code a).1 x.2 * f i s (d.code a).1 x.1 else 0

theorem spread_bound {f : Frame I S U X} (hf : Rows f) {b : ℝ}
    (hb : ∀ u t, weight f u * ‖d.z u t‖ ^ 2 ≤ b) (c : A → ℂ) :
    (∑ i, ∑ s, ∑ x, ‖∑ a, d.spread f i s a x * c a‖ ^ 2) ≤ b * ∑ a, ‖c a‖ ^ 2 := by
  classical
  let v (p : U × T) := ∑ a, if d.code a = p then c a else 0
  have hv (a : A) : v (d.code a) = c a := by
    simp [v, d.code.injective.eq_iff]
  have hv' (p : U × T) (hp : p ∉ Set.range d.code) : v p = 0 := by
    simp [v, show ∀ a, d.code a ≠ p from fun a h => hp ⟨a,h⟩]
  have he (i : I) (s : S) (x : X) (t : T) :
      (∑ a, d.spread f i s a (x,t) * c a) = ∑ u, f i s u x * (d.z u t * v (u,t)) := by
    calc
      _ = ∑ p : U × T, if p.2 = t then f i s p.1 x * (d.z p.1 t * v p) else 0 := by
        refine Fintype.sum_of_injective d.code d.code.injective _ _ ?_ ?_
        · intro p hp
          simp [hv' p hp]
        · intro a
          rw [hv]
          by_cases h : (d.code a).2 = t <;> simp [spread, h, mul_comm, mul_left_comm]
      _ = _ := by simp [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, he]
  conv_lhs =>
    arg 2; ext i; arg 2; ext s; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  calc
    _ ≤ ∑ t, ∑ u, b * ‖v (u,t)‖ ^ 2 := by
      refine sum_le_sum fun t _ => ?_
      rw [hf (fun u => d.z u t * v (u,t))]
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb u t) (sq_nonneg _)
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum]
      congr 1
      rw [← Fintype.sum_prod_type' (fun u t => ‖v (u,t)‖ ^ 2)]
      symm
      refine Fintype.sum_of_injective d.code d.code.injective _ _ ?_ ?_
      · intro p hp
        simp [hv' p hp]
      · intro a
        rw [hv]

end Split

end
end QuantumCDS.Flat
