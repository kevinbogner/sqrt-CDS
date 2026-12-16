import Quantum.GeometryTile
import Quantum.Walsh

/-!
# Changing the Walsh sign to controlled addition

The two right legs undergo independent normalized Walsh transforms.
Both are local operations and preserve the squared Frobenius norm.
The resulting target is the indicator of an additive subgroup.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {m q : ℕ}

lemma twice (x : Word m) : x+x = 0 := by
  funext i
  exact Bool.xor_self (x i)

def gate (m q : ℕ) : AddSubgroup (Tile m q) :=
  AddSubgroup.ofSub {x | x.1.1.1 = x.1.2.1 ∧ x.1.1.1 + x.1.1.2 = x.1.2.2 ∧ x.2.1 = x.2.2}
    ⟨0, rfl, zero_add _, rfl⟩ (by
      intro x hx y hy
      exact ⟨congrArg₂ (·-·) hx.1 hy.1, by
        change (x.1.1.1-y.1.1.1) + (x.1.1.2-y.1.1.2) = x.1.2.2-y.1.2.2
        rw [← hx.2.1, ← hy.2.1]
        abel, congrArg₂ (·-·) hx.2.2 hy.2.2⟩)

lemma mem_gate (x : Tile m q) : x ∈ gate m q ↔
    x.1.1.1 = x.1.2.1 ∧ x.1.1.1 + x.1.1.2 = x.1.2.2 ∧ x.2.1 = x.2.2 := Iff.rfl

lemma binary_tile (m q : ℕ) (w b : ℝ) : Binary (tile m q w b) where
  double _ :=
    Prod.ext (Prod.ext (Prod.ext (twice _) (twice _)) (Prod.ext (twice _) (twice _)))
      (Prod.ext (twice _) (twice _))
  translate _ _ _ _ h :=
    ⟨⟨⟨fun e => congrArg₂ (·+·) (h.1.1.1 e) rfl, fun e => congrArg₂ (·+·) (h.1.1.2 e) rfl⟩,
      ⟨fun e => congrArg₂ (·+·) (h.1.2.1 e) rfl, fun e => congrArg₂ (·+·) (h.1.2.2 e) rfl⟩⟩,
      ⟨fun e => congrArg₂ (·+·) (h.2.1 e) rfl, fun e => congrArg₂ (·+·) (h.2.2 e) rfl⟩⟩

private lemma symm_walsh (x y : Word m) : walsh x y = walsh y x := by
  simp [walsh_product, Bool.and_comm]

private lemma add_walsh (x y z : Word m) : walsh (x+y) z = walsh x z * walsh y z := by
  simp only [walsh_product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change (if (x i ^^ y i) && z i then _ else _) = _
  cases x i <;> cases y i <;> cases z i <;> norm_num

private lemma sum_walsh (x y : Word m) :
    (∑ z, walsh x z * walsh y z) = if x=y then (Fintype.card (Word m):ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    have hs (z) : walsh x z * walsh x z = 1 := by unfold walsh; split <;> norm_num
    simp [hs]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let d : Word m := Pi.single i true
  have hd : walsh x d * walsh y d = -1 := by
    have hx (a : Word m) : walsh a d = if a i then -1 else 1 := by
      rw [walsh_product, prod_eq_single i]
      · simp [d]
      · intro j _ hj
        simp [d, Pi.single_eq_of_ne hj]
      · simp
    rw [hx, hx]
    cases h₁ : x i <;> cases h₂ : y i <;> simp_all
  have hr (z : Word m) : walsh x (z+d) * walsh y (z+d) = -(walsh x z * walsh y z) := by
    rw [symm_walsh x, symm_walsh y, add_walsh, add_walsh, mul_mul_mul_comm,
      symm_walsh d x, symm_walsh d y, hd, symm_walsh z x, symm_walsh z y, mul_neg_one]
  have he := Equiv.sum_comp (Equiv.addRight d) (fun z => walsh x z * walsh y z)
  simp only [Equiv.coe_addRight, hr, sum_neg_distrib] at he
  linarith

private def entry (x y : Word m) : ℂ :=
  ((walsh x y / Real.sqrt (Fintype.card (Word m)) : ℝ) : ℂ)

private lemma inner_entry (x y : Word m) :
    (∑ z, entry x z * entry y z) = if x=y then (1:ℂ) else 0 := by
  simp only [entry, ← Complex.ofReal_mul, ← Complex.ofReal_sum, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), ← sum_div, sum_walsh]
  split <;> simp

private lemma parseval (f : Word m → ℂ) :
    (∑ x, ‖∑ y, entry x y * f y‖^2) = ∑ y, ‖f y‖^2 := by
  have h (x y : Word m) : conj (entry x y) = entry x y := by simp [entry]
  have hs (x y : Word m) : entry x y = entry y x := by simp only [entry, symm_walsh x y]
  have hs' (x y z : Word m) :
      entry x y * conj (f y) * (entry x z * f z) =
        entry y x * entry z x * (conj (f y) * f z) := by
    rw [hs x y, hs x z, mul_mul_mul_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    map_sum, map_mul, h]
  simp_rw [sum_mul, mul_sum, hs']
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp [← sum_mul, inner_entry]

def up (T : Tile m q → ℂ) (z : Tile m q) : ℂ :=
  ∑ y, entry z.1.1.2 y * T (((z.1.1.1,y),z.1.2),z.2)

def down (T : Tile m q → ℂ) (z : Tile m q) : ℂ :=
  ∑ y, entry z.1.2.2 y * T ((z.1.1,(z.1.2.1,y)),z.2)

def transform (T : Tile m q → ℂ) := down (up T)

lemma transform_energy (T : Tile m q → ℂ) : energy (transform T) = energy T := by
  have h₁ (R : Tile m q → ℂ) : energy (up R) = energy R := by
    simp only [energy, Fintype.sum_prod_type_right (α₁ := (Word m × Word m) × (Word m × Word m)),
      Fintype.sum_prod_type_right (α₁ := Word m × Word m) (α₂ := Word m × Word m),
      Fintype.sum_prod_type (α₁ := Word m) (α₂ := Word m), up]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => parseval _
  have h₂ (R : Tile m q → ℂ) : energy (down R) = energy R := by
    simp only [energy, Fintype.sum_prod_type_right (α₁ := (Word m × Word m) × (Word m × Word m)),
      Fintype.sum_prod_type (α₁ := Word m × Word m) (α₂ := Word m × Word m),
      Fintype.sum_prod_type (α₁ := Word m) (α₂ := Word m), down]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => parseval _
  rw [transform, h₂, h₁]

lemma transform_sub (T R : Tile m q → ℂ) :
    transform (T-R) = transform T - transform R := by
  funext x
  simp [transform, down, up, mul_sub, sum_sub_distrib]

lemma transform_price {w b a : ℝ} {T : Tile m q → ℂ} (ht : TP (tile m q w b) T a) :
    TP (tile m q w b) (transform T) a := by
  have h₁ (R : Tile m q → ℂ) (h : TP (tile m q w b) R a) : TP (tile m q w b) (up R) a := by
    let D := (tile m q w b).prod (Layout.atom (pt (w/2) (1/2)) (Word m))
    have he : D.At (pt (w/2) (1/2)) (fun z => entry z.1.1.1.2 z.2) :=
      fun x y h => congrArg₂ entry (h.1.1.1.2 rfl) (h.2 rfl)
    have hh := h.pull (M := D) (f := fun z => (((z.1.1.1.1,z.2),z.1.1.2),z.1.2))
      (fun _ _ _ e => ⟨⟨⟨e.1.1.1.1,e.2⟩,e.1.1.2⟩,e.1.2⟩)
    exact (he.tp.mul hh).contract.mono (zero_add a).le
  let D := (tile m q w b).prod (Layout.atom (pt (w/2) (-1/2)) (Word m))
  have he : D.At (pt (w/2) (-1/2)) (fun z => entry z.1.1.2.2 z.2) :=
    fun x y h => congrArg₂ entry (h.1.1.2.2 rfl) (h.2 rfl)
  have hh := (h₁ T ht).pull (M := D) (f := fun z => ((z.1.1.1,(z.1.1.2.1,z.2)),z.1.2))
    (fun _ _ _ e => ⟨⟨e.1.1.1,⟨e.1.1.2.1,e.2⟩⟩,e.1.2⟩)
  exact (he.tp.mul hh).contract.mono (zero_add a).le

lemma target_transform (m q : ℕ) :
    transform (ideal m q) = fun x => ind (x ∈ gate m q) := by
  funext ⟨⟨⟨x,y⟩,⟨z,t⟩⟩,⟨i,j⟩⟩
  have he (v : Word m) : entry y v * (walsh x v : ℂ) = entry (x+y) v := by
    simp [entry, add_walsh]
    ring
  by_cases h : x = z ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h
    simp only [transform, down, up, ideal, true_and, and_true, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, he, inner_entry, mem_gate]
    by_cases hz : t = x+y <;> simp [hz, Ne.symm, ind]
  · have hh (u v : Word m) : ¬ (x=z ∧ u=v ∧ i=j) := fun hi => h ⟨hi.1,hi.2.2⟩
    simp [transform, down, up, ideal, hh, ind, mem_gate]

end
end QuantumCDS.Geometry
