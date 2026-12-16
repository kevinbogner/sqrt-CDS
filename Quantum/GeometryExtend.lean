import Quantum.GeometryRetain

/-! # Extending the same four operator wires after adding the retained terms -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Real Matrix
noncomputable section

variable {n t q : ℕ} {w b : ℝ} {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma extend {a : ℝ} (e : Word q → ArrayIndex t A B)
    (P : MatrixTable (t*n) (ArrayIndex t A B))
    (h : TP (center (t*n) (Fin t → A) (Fin t → B) w) (bundle (n := n) P) a) :
    TP (tile (t*n) q w b) (labelled e P)
      (a + √(b^2+w^2) * (t * bits (A × B))) := by
  let L := tile (t*n) q w b
  let l := pt (-w/2) 0
  let r := pt (w/2) 0
  have ha : L.At (pt 0 (b/2)) (fun z i => (e z.2.1 i).1) := fun x y h' => by
    dsimp only; rw [h'.2.1 rfl]
  have hb : L.At (pt 0 (b/2)) (fun z i => (e z.2.1 i).2) := fun x y h' => by
    dsimp only; rw [h'.2.1 rfl]
  have hc : L.At (pt 0 (-b/2)) (fun z i => (e z.2.2 i).1) := fun x y h' => by
    dsimp only; rw [h'.2.2 rfl]
  have hd : L.At (pt 0 (-b/2)) (fun z i => (e z.2.2 i).2) := fun x y h' => by
    dsimp only; rw [h'.2.2 rfl]
  have hr := (relay_local (show L.Local _ Prod.fst from Layout.local_fst _ _)).pair
    (((relocate l ha).pair (relocate r hb)).pair ((relocate l hc).pair (relocate r hd)))
  have he := hr.tp h
  apply he.mono
  have hd' (x y : ℝ) (hx : x^2 = (w/2)^2) (hy : y^2 = (b/2)^2) :
      dist (pt 0 y) (pt x 0) = √(b^2+w^2)/2 := by
    rw [dist_pt,zero_sub,sub_zero,neg_sq,hx,hy,
      show (w/2)^2+(b/2)^2 = (b^2+w^2)/2^2 by ring,Real.sqrt_div (by positivity),
      sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  simp only [l,r,hd' (-w/2) (b/2) (by ring) rfl,hd' (w/2) (b/2) rfl rfl,
    hd' (-w/2) (-b/2) (by ring) (by ring),hd' (w/2) (-b/2) rfl (by ring),
    bits_fun,Nat.card_fin,bits_prod]
  exact le_of_eq (by ring)

lemma wire_budget {d : ℝ} (hd : 0 ≤ d) (hb : 2 + 1000*d ≤ b)
    (hw : 0 < w) (hw1 : w ≤ 1) (hq : (t:ℝ)*d ≤ q+1)
    (ht : 10000*b ≤ t) :
    √(b^2+w^2) * (t*d) ≤ b*q + (t:ℝ)/100 := by
  have hb' : 0 < b := by linarith
  have hs : √(b^2+w^2) ≤ b+1/b := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq]
    have h : b*(1/b) = 1 := by field_simp
    nlinarith [sq_nonneg (1/b)]
  have he : 1/b*d ≤ 1/1000 := by
    rw [one_div, inv_mul_eq_div,div_le_iff₀ hb']
    linarith
  have hn := Nat.cast_nonneg (α := ℝ) t
  apply (mul_le_mul_of_nonneg_right hs (mul_nonneg hn hd)).trans
  linarith [mul_le_mul_of_nonneg_left hq hb'.le, mul_le_mul_of_nonneg_left he hn]

end
end QuantumCDS.Geometry
