import Quantum.GeometryTile

/-!
# From a finite expansion to a discount on wires

We use the wire obstruction and the finite routing machinery from
OAI.NumberTheory.Transcendence.Tensor.Robust. Only ordinary complex
error is present here. The alphabet consists of whole rows and no
constraint on denominators is needed. A positive charge on a row's
precision allows us to discard the expensive words in every power.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X I : Type} [Fintype I]

structure Rows (L : Layout Plane X) (Y : X → ℂ) (I : Type) [Fintype I] (c α : ℝ) where
  z : I → X → ℂ
  a : I → ℝ
  price : ∀ i, TP L (z i) (c + α * a i)
  total : ∀ x, (∑ i, z i x) = Y x

namespace Rows

variable {L : Layout Plane X} {Y : X → ℂ} {c α : ℝ}

def power [Finite X] (T : Rows L Y I c α) {U : Type} [Fintype U] [DecidableEq U]
    (f : U → Plane → Plane) {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    Rows (Layout.pi fun u => L.map (f u)) (tpi fun _ : U => Y) (U → I)
      (s * (Fintype.card U * c)) (s * α) where
  z i := tpi fun u => T.z (i u)
  a i := ∑ u, T.a (i u)
  price i := by
    refine (TP.tpi fun u => (T.price (i u)).map (f u) hs (fun x y => (hf u x y).le)).mono ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact le_of_eq (by ring)
  total x := by
    have h := Fintype.prod_sum (fun u i => T.z i (x u))
    simp only [T.total] at h
    exact h.symm

private lemma trim {M : Type} {W : M → ℂ} (Z : I → M → ℂ) (a : I → ℝ)
    (ht : ∀ x, ∑ i, Z i x = W x) (he : ∀ i x, ‖Z i x‖ ≤ (2:ℝ)^(-a i))
    (p : ℕ) {b : ℝ} (hb : (Fintype.card I : ℝ) ≤ (2:ℝ)^b) :
    ∃ S : Finset I, (∀ i ∈ S, a i ≤ p + b) ∧
      ∀ x, ‖W x - ∑ i ∈ S, Z i x‖ ≤ ((2:ℝ)^p)⁻¹ := by
  let S := univ.filter (fun i => a i ≤ p+b)
  refine ⟨S, fun i h => (mem_filter.mp h).2, ?_⟩
  intro x
  rw [← ht, ← sum_compl_add_sum S, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ Sᶜ, ‖Z i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Sᶜ, (2:ℝ)^(-((p:ℝ)+b)) := by
      refine sum_le_sum fun i hi => (he i x).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [S] using hi))
    _ ≤ (2:ℝ)^b * 2^(-((p:ℝ)+b)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans hb) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), show b + -((p:ℝ)+b) = -(p:ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma discount {H : Type} [Fintype H] [Nonempty H] [Nonempty I] {W : Wires Plane}
    {δ η : ℝ} {p : ℕ}
    (T : Rows (Layout.pi fun _ : H => W.layout) (tpi fun _ : H => W.tensor ℂ) I c α)
    (he : ∀ i x, ‖T.z i x‖ ≤ (2:ℝ)^(-T.a i))
    (hc : bits I ≤ η * Fintype.card H) (ha : 0 ≤ α)
    (hb : c + α * (p + η) * Fintype.card H ≤ (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I
    z := T.z
    price := fun i => c + α * T.a i
    tp := T.price
    card_le := (bits_le_iff _ _).mp hc
    expansion := ?_ }⟩
  intro k
  let a := fun f : Fin k → I => ∑ j, T.a (f j)
  let Z := fun (f : Fin k → I) (x : Fin k → H → W.Index) => ∏ j, T.z (f j) (x j)
  have ht (x : Fin k → H → W.Index) :
      ∑ f, Z f x = ∏ j, ∏ h, W.tensor ℂ (x j h) := by
    have h := Fintype.prod_sum (fun j i => T.z i (x j))
    simp only [T.total] at h
    exact h.symm
  have he' (f x) : ‖Z f x‖ ≤ (2:ℝ)^(-a f) := by
    rw [show Z f x = _ from rfl, norm_prod, show a f = _ from rfl, ← sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => he _ _)
  have hc' : (Fintype.card (Fin k → I) : ℝ) ≤ (2:ℝ)^(k * (η * Fintype.card H)) := by
    rw [← bits_le_iff, bits_fun, Nat.card_fin]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  obtain ⟨S, hS, hX⟩ := trim Z a ht he' (p*k*Fintype.card H) hc'
  refine ⟨S, ?_, ?_⟩
  · intro f hf
    have hx := hS f hf
    rw [Nat.cast_mul, Nat.cast_mul] at hx
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ha)).trans
    linear_combination (k:ℝ) * hb
  · intro x
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, mul_zero, sub_zero]
    exact hX x

end Rows

end
end QuantumCDS.Geometry
