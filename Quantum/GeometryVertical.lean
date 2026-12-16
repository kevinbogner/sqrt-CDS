import Quantum.GeometryWire

/-! # Price of matrices with small rank in every cell

Each pair of corners sends its labels to a point on the center line.
The short central wire carries the two labels and a rank index.
This direct construction avoids moving the ends of the long wire
or interpolating prices between two different rectangles.
-/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Real Finset
noncomputable section

lemma slope {x y u w : ℝ} (hx : x^2 = (w/2)^2) (hy : (y-u)^2 = (1/4:ℝ)^2) :
    dist (pt x y) (pt 0 u) ≤ 1/4+w^2/2 := by
  rw [dist_pt,sub_zero,hx,hy,sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_nonneg (w^2)]⟩

lemma vertical_price {m q t : ℕ} {I : Type} [Fintype I] {w b : ℝ}
    (ht : 1 ≤ t) (hw : (m:ℝ)*w^2 ≤ t) (hb : 2 ≤ b)
    (hd : Fintype.card I < 2^(q+1))
    (e : Word q → I) (J : MatrixTable m I)
    (hr : ∀ x y, 2^(10*t)*(J x y).rank ≤ Fintype.card I) :
    TP (tile m q w b) (labelled e J) (2*m+b*q) := by
  obtain ⟨u,v,h⟩ := channel_factors e J
  cases isEmpty_or_nonempty (Channel J) with
  | inl hem =>
    have he : labelled e J = 0 := by funext z; simp [h]
    rw [he]
    exact TP.zero _ _
  | inr hne =>
    let L := tile m q w b
    let o := pt 0 (1/4)
    let p := pt 0 (-1/4)
    have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ H => H.1.1.1 rfl
    have d : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ H => H.1.1.2 rfl
    have c : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ H => H.1.2.1 rfl
    have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ H => H.1.2.2 rfl
    have i : L.At (pt 0 (b/2)) (fun x => x.2.1) := fun _ _ H => H.2.1 rfl
    have j : L.At (pt 0 (-b/2)) (fun x => x.2.2) := fun _ _ H => H.2.2 rfl
    have hR := (((relocate o a).pair (relocate o d)).pair (relocate o i)).pair
      (((relocate p c).pair (relocate p f)).pair (relocate p j))
    have hP := hR.tp (connect o p (fun z => u z.1) (fun z => v z.2)
      (fun x y H => congrArg u (Prod.ext (Prod.ext (H.1.1.1 rfl) (H.1.1.2 rfl)) (H.1.2 rfl)))
      (fun x y H => congrArg v (Prod.ext (Prod.ext (H.2.1.1 rfl) (H.2.1.2 rfl)) (H.2.2 rfl))))
    apply (hP.congr (fun z => (h z).symm)).mono
    simp only [bits_word,o,p]
    rw [vertical (by norm_num : (-1/4:ℝ) ≤ 1/4), vertical (by linarith : 1/4 ≤ b/2),
      dist_comm (pt 0 (-b/2)), vertical (by linarith : -b/2 ≤ -1/4)]
    have ha := slope (w := w) (x := -w/2) (y := 1/2) (u := 1/4) (by ring) (by norm_num)
    have hd' := slope (w := w) (x := w/2) (y := 1/2) (u := 1/4) rfl (by norm_num)
    have he := slope (w := w) (x := -w/2) (y := -1/2) (u := -1/4) (by ring) (by norm_num)
    have hf := slope (w := w) (x := w/2) (y := -1/2) (u := -1/4) rfl (by norm_num)
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hd' hm,
      mul_le_mul_of_nonneg_right he hm,mul_le_mul_of_nonneg_right hf hm,
      channel_size hd hr,show (1:ℝ) ≤ t by exact_mod_cast ht]

end
end QuantumCDS.Geometry
