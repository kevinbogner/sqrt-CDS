import Quantum.GeometryRelay

/-! # The width of the six sites and the price of an arbitrary table -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Real Finset
noncomputable section

lemma corner {x w : ℝ} (y : ℝ) (hx : x^2 = (w/2)^2) (hy : y^2 = (1/2:ℝ)^2) :
    dist (pt x y) (pt 0 0) ≤ 1/2+w^2/4 := by
  rw [dist_pt,sub_zero, sub_zero,hx,hy,sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_nonneg (w^2)]⟩

lemma vertical {x y : ℝ} (h : y ≤ x) : dist (pt 0 x) (pt 0 y) = x-y := by
  rw [dist_pt,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (sub_nonneg.mpr h)]

lemma central_price {m q : ℕ} {w b : ℝ} (hb : 2 ≤ b) (T : Tile m q → ℂ) :
    TP (tile m q w b) T (2*m+b*q+(m:ℝ)*w^2) := by
  let L := tile m q w b
  let o := pt 0 0
  have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ h => h.1.1.1 rfl
  have d : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ h => h.1.1.2 rfl
  have e : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ h => h.1.2.1 rfl
  have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ h => h.1.2.2 rfl
  have i : L.At (pt 0 (b/2)) (fun x => x.2.1) := fun _ _ h => h.2.1 rfl
  have j : L.At (pt 0 (-b/2)) (fun x => x.2.2) := fun _ _ h => h.2.2 rfl
  have h := (((relocate o a).pair (relocate o d)).pair
    ((relocate o e).pair (relocate o f))).pair ((relocate o i).pair (relocate o j))
  have hs := h.gather (s := o) (fun x y H =>
    Prod.ext (Prod.ext (Prod.ext (H.1.1.1 rfl) (H.1.1.2 rfl))
      (Prod.ext (H.1.2.1 rfl) (H.1.2.2 rfl))) (Prod.ext (H.2.1 rfl) (H.2.2 rfl))) T
  apply hs.mono
  simp only [bits_word,o]
  rw [vertical (by linarith : 0 ≤ b/2),dist_comm (pt 0 (-b/2)), vertical (by linarith : -b/2 ≤ 0)]
  have ha := corner (w := w) (x := -w/2) (1/2) (by ring) rfl
  have hd := corner (w := w) (x := w/2) (1/2) rfl rfl
  have he := corner (w := w) (x := -w/2) (-1/2) (by ring) (by norm_num)
  have hf := corner (w := w) (x := w/2) (-1/2) rfl (by norm_num)
  have hm := Nat.cast_nonneg (α := ℝ) m
  linarith [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hd hm,
    mul_le_mul_of_nonneg_right he hm,mul_le_mul_of_nonneg_right hf hm]

lemma ideal_price {m q : ℕ} {w b : ℝ} (hb : 2 ≤ b) :
    TP (tile m q w b) (ideal m q) (2*m+b*q+(m:ℝ)*w^2) :=
  central_price hb _

lemma width_center {n : ℕ} {A : Set Plane} (c : Plane) (f : Fin (n+1) → Plane)
    {r : ℝ} (he : A ⊆ Set.range f) (hr : ∀ i, dist (f i) c ≤ r) :
    Width A (((n:ℝ)+1)*r) := by
  apply ((width_polygon f).subset he).mono
  have ht (i j) : dist (f i) (f j) ≤ 2*r := by
    linarith [dist_triangle_right (f i) (f j) c, hr i, hr j]
  have hs := sum_le_sum (s := univ) (fun i : Fin n => fun _ => ht i.castSucc i.succ)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold semiPerim
  linarith [ht (Fin.last n) 0]

lemma tile_width {m q : ℕ} {w b : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hb : 2 ≤ b) :
    Width (tile m q w b).supp (10*b) := by
  let f : Fin 6 → Plane := ![pt (-w/2) (1/2), pt (w/2) (1/2),pt (-w/2) (-1/2),
    pt (w/2) (-1/2),pt 0 (b/2),pt 0 (-b/2)]
  have he : (tile m q w b).supp ⊆ Set.range f := by
    rintro s ⟨x,y,h⟩
    by_contra hn
    have H (i) : s ≠ f i := fun e => hn ⟨i,e.symm⟩
    exact h ⟨⟨⟨fun e => (H 0 e).elim,fun e => (H 1 e).elim⟩,
      ⟨fun e => (H 2 e).elim,fun e => (H 3 e).elim⟩⟩,
      ⟨fun e => (H 4 e).elim,fun e => (H 5 e).elim⟩⟩
  have hr (i : Fin 6) : dist (f i) (pt 0 0) ≤ b := by
    have hx : 1/2+w^2/4 ≤ b := by nlinarith
    fin_cases i
    · exact (corner _ (by ring) rfl).trans hx
    · exact (corner _ rfl rfl).trans hx
    · exact (corner _ (by ring) (by norm_num [f])).trans hx
    · exact (corner _ rfl (by norm_num [f])).trans hx
    · change dist (pt 0 (b/2)) _ ≤ b
      rw [vertical (by linarith : 0 ≤ b/2)]
      linarith
    · change dist (pt 0 (-b/2)) _ ≤ b
      rw [dist_comm,vertical (by linarith : -b/2 ≤ 0)]
      linarith
  apply (width_center (n := 5) (pt 0 0) f he hr).mono
  norm_num
  linarith

end
end QuantumCDS.Geometry
