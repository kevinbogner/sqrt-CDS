import Quantum.GeometrySwap

/-!
# Geometry and price of the three-layer bundle

The two slanted wires cross the rectangle of height one and width w/3.
Each vertical operator wire has length b/3. All intermediate identifications
are made at a single site, even after an arbitrary map of the plane.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry.Swap
open Finset
open scoped Classical
noncomputable section

variable {m q : ℕ} {w b : ℝ}

private lemma wire_cost (n : ℕ) (u v : Plane) :
    (wireLabel n u v).cost = dist u v * (n:ℝ) := by
  simp only [wireLabel, Label.cost, perim3, dist_self, dist_comm v u, bits_word]
  ring

lemma cost (m q : ℕ) (hw : 0 < w) (hw1 : w ≤ 1) (hb : 2 ≤ b) :
    2*m+b*q + 105/1000*((m:ℝ)*w^2) ≤ (wires m q w b).cost := by
  have hd : 1 + 21/400*w^2 ≤ Real.sqrt (1 + w^2/9) := by
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ hw.le hw1 (n := 2)) (sq_nonneg w)
    nlinarith
  have h₁ : 1 + 21/400*w^2 ≤
      dist (spin 0 (pt (-w/2) (1/2))) (spin 2 (pt (w/2) (-1/2))) := by
    rw [spin, spin, dist_pt]
    apply hd.trans_eq
    congr 1
    norm_num [pt]
    ring
  have h₂ : 1 + 21/400*w^2 ≤
      dist (spin 0 (pt (w/2) (1/2))) (spin 2 (pt (-w/2) (-1/2))) := by
    rw [spin, spin, dist_pt]
    apply hd.trans_eq
    congr 1
    norm_num [pt]
    ring
  have hv (j : Fin 3) : dist (spin j (pt 0 (b/2))) (spin j (pt 0 (-b/2))) = b/3 := by
    rw [spin_dist, vertical (by linarith : -b/2 ≤ b/2)]
    ring
  change _ ≤ ∑ j : Bool ⊕ Fin 3, ((wires m q w b).lab j).cost
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [wires, wire_cost, hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₁ hm, mul_le_mul_of_nonneg_right h₂ hm]

def stacked (m q : ℕ) (w b : ℝ) (g : Plane → Plane) : Layout Plane (Layers m q) :=
  Layout.pi fun j => (tile m q w b).map (g ∘ spin j)

lemma pack_local (g : Plane → Plane) :
    (stacked m q w b g).Local ((wires m q w b).layout.map g) (pack w b) := by
  intro s x y h p hp i
  rcases i with (_ | _) | j
  · exact ⟨fun e => (h 0 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.1.1 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.2 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.2 rfl⟩
  · exact ⟨fun e => (h 0 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.1.2 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.1 rfl,
      fun e => (h 2 _ (by rw [Function.comp_apply, ← hp, e]; rfl)).1.2.1 rfl⟩
  · exact ⟨fun e => (h j _ (by rw [Function.comp_apply, ← hp, e]; rfl)).2.1 rfl,
      fun e => (h j _ (by rw [Function.comp_apply, ← hp, e]; rfl)).2.2 rfl,
      fun e => (h j _ (by rw [Function.comp_apply, ← hp, e]; rfl)).2.2 rfl⟩

private lemma join_pair (g : Plane → Plane) (i j : Fin 3)
    (hl : spin i (pt (w/2) (-1/2)) = spin j (pt (-w/2) (1/2)))
    (hr : spin i (pt (-w/2) (-1/2)) = spin j (pt (w/2) (1/2))) :
    Pays (stacked m q w b g) (fun x => (x i).1.2.swap = (x j).1.1) 0 := by
  have ha : Pays (stacked m q w b g) (fun x => (x i).1.2.2 = (x j).1.1.1) 0 := by
    apply Pays.site (g (spin i (pt (w/2) (-1/2))))
    intro x y h
    exact congrArg₂ Eq ((h i _ rfl).1.2.2 rfl) ((h j _ (congrArg g hl.symm)).1.1.1 rfl)
  have hc : Pays (stacked m q w b g) (fun x => (x i).1.2.1 = (x j).1.1.2) 0 := by
    apply Pays.site (g (spin i (pt (-w/2) (-1/2))))
    intro x y h
    exact congrArg₂ Eq ((h i _ rfl).1.2.1 rfl) ((h j _ (congrArg g hr.symm)).1.1.2 rfl)
  exact (ha.both_zero hc).congr fun _ => by rw [Prod.ext_iff]; rfl

lemma join_price (g : Plane → Plane) : Pays (stacked m q w b g) join 0 := by
  refine (join_pair g 0 1 ?_ ?_).both_zero (join_pair g 1 2 ?_ ?_) <;>
    ext i <;> fin_cases i <;> norm_num [spin, pt] <;> ring

end
end QuantumCDS.Geometry.Swap
