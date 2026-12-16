import Quantum.GeometryWire
import Quantum.GeometrySmall

/-! # The rectangle before extending the vertical wires -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Real Matrix
noncomputable section

abbrev Core (n : ℕ) (A B : Type) :=
  ((Word n × Word n) × (Word n × Word n)) × (A × B) × (A × B)

def center (n : ℕ) (A B : Type) (w : ℝ) : Layout Plane (Core n A B) :=
  let D := (Layout.atom (pt (-w/2) 0) A).prod (Layout.atom (pt (w/2) 0) B)
  ((Layout.wire (pt (-w/2) (1/2)) (pt (w/2) (1/2)) (Word n)).prod
    (Layout.wire (pt (-w/2) (-1/2)) (pt (w/2) (-1/2)) (Word n))).prod (D.prod D)

variable {n t : ℕ} {w : ℝ} {A B : Type}

def middle (M : Table n A B) : Core n A B → ℂ :=
  fun (((x,y),(x',y')),(i,j)) => if x = x' ∧ y = y' then M x y i j else 0

lemma center_width (n : ℕ) (A B : Type) (hw : 0 < w) (hw1 : w ≤ 1) :
    Width (center n A B w).supp 6 := by
  let f : Fin 6 → Plane := ![pt (-w/2) (1/2), pt (w/2) (1/2),pt (-w/2) (-1/2),
    pt (w/2) (-1/2),pt (-w/2) 0,pt (w/2) 0]
  have he : (center n A B w).supp ⊆ Set.range f := by
    rintro s ⟨x,y,h⟩
    by_contra hn
    have H (i) : s ≠ f i := fun e => hn ⟨i,e.symm⟩
    exact h ⟨⟨⟨fun e => (H 0 e).elim,fun e => (H 1 e).elim⟩,
      ⟨fun e => (H 2 e).elim,fun e => (H 3 e).elim⟩⟩,
      ⟨⟨fun e => (H 4 e).elim,fun e => (H 5 e).elim⟩,
        ⟨fun e => (H 4 e).elim,fun e => (H 5 e).elim⟩⟩⟩
  have hr (i : Fin 6) : dist (f i) (pt 0 0) ≤ 1 := by
    fin_cases i <;> norm_num [f,dist_pt,sqrt_le_iff,abs_le] <;> (try constructor) <;> nlinarith
  simpa only [mul_one,Nat.cast_ofNat,show (5:ℝ)+1=6 by norm_num] using width_center (n := 5) (pt 0 0) f he hr

lemma horizontal {r : ℕ} [Fintype A] [Fintype B] {M : Table n A B}
    (h : HasRank M r) (hw : 0 < w) :
    TP (center n A B w) (middle M) (2*n+w*logb 2 (1+(r:ℝ))) := by
  let l := pt (-w/2) 0
  let d := pt (w/2) 0
  let L := center n A B w
  have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ H => H.1.1.1 rfl
  have b : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ H => H.1.1.2 rfl
  have c : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ H => H.1.2.1 rfl
  have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ H => H.1.2.2 rfl
  have j := (((relocate l a).pair (relocate d b)).pair
    ((relocate l c).pair (relocate d f))).pair (relay_local
      (show L.Local _ Prod.snd from Layout.local_snd _ _))
  obtain ⟨u,v,hh⟩ := h
  let U (z : Core n A B) (k : Fin r) :=
    if z.1.1.1 = z.1.2.1 then u z.1.1.1 z.2.1.1 z.2.2.1 k else 0
  let V (z : Core n A B) (k : Fin r) :=
    if z.1.1.2 = z.1.2.2 then v z.1.1.2 z.2.1.2 z.2.2.2 k else 0
  have hp := j.tp (connect l d U V
    (fun x y H => by
      unfold U
      rw [H.1.1.1 rfl,H.1.2.1 rfl,H.2.1.1 rfl,H.2.2.1 rfl])
    (fun x y H => by
      unfold V
      rw [H.1.1.2 rfl,H.1.2.2 rfl,H.2.1.2 rfl,H.2.2.2 rfl]))
  apply TP.mono (hp.congr (T' := middle M) ?_)
  · have hl : bits (Fin r) ≤ logb 2 (1+(r:ℝ)) := by
      rw [bits_eq, Fintype.card_fin]
      by_cases hr : r = 0
      · simp [hr]
      exact logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hd : dist l d = w := by
      rw [show l = pt (-w/2) 0 from rfl,show d = pt (w/2) 0 from rfl,dist_pt]
      convert sqrt_sq hw.le using 2
      ring
    rw [hd]
    norm_num [l,d,bits_word,dist_pt,Real.sqrt_div]
    linarith [mul_le_mul_of_nonneg_left hl hw.le]
  · rintro ⟨⟨⟨x,y⟩,⟨x',y'⟩⟩,⟨i,k⟩,j',s⟩
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [middle,hx,hy,U,V,hh]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def target (n : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : Table n A B :=
  fun x y => (walsh x y : ℂ) • 1

lemma middle_target (n : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (w : ℝ) : TP (center n A B w) (middle (target n A B)) (2*n+(n:ℝ)*w^2) := by
  let L := center n A B w
  let dummy : Word 0 := fun _ => false
  let f (z : Core n A B) : Tile n 0 := (z.1,dummy,dummy)
  have he : L.Local (tile n 0 w 2) f := fun _ _ _ h => ⟨h.1,fun _ => rfl,fun _ => rfl⟩
  have ha : L.At (pt (-w/2) 0) (fun z => if z.2.1.1 = z.2.2.1 then (1:ℂ) else 0) :=
    fun _ _ H => by dsimp only; rw [H.2.1.1 rfl,H.2.2.1 rfl]
  have hb : L.At (pt (w/2) 0) (fun z => if z.2.1.2 = z.2.2.2 then (1:ℂ) else 0) :=
    fun _ _ H => by dsimp only; rw [H.2.1.2 rfl,H.2.2.2 rfl]
  have h := ((ideal_price (le_refl 2)).pull he).mul (ha.tp.mul hb.tp)
  simp only [Nat.cast_zero,mul_zero,add_zero] at h
  apply h.congr
  rintro ⟨⟨⟨x,y⟩,⟨a,b⟩⟩,⟨i,k⟩,j,l⟩
  simp only [middle,target,f,ideal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma middle_sub (L R : Table n A B) : middle (L-R) = middle L - middle R := by
  funext z
  simp only [middle,Pi.sub_apply,Matrix.sub_apply]
  split <;> simp

lemma middle_error {M : Table n A B} (hw : 0 < w) (hw1 : w ≤ 1) (hn : (n:ℝ)*w^2 = 1)
    (h : TP (center n A B w) (middle M) (2*n+1/1000)) :
    TP (center n A B w) (middle (target n A B-M)) (2*n+7) := by
  rw [middle_sub]
  apply ((middle_target n A B w).sub h (center_width _ _ _ hw hw1)).mono
  rw [hn]
  rw [max_eq_left (by linarith : 2*(n:ℝ)+1/1000 ≤ 2*n+1)]
  linarith

end
end QuantumCDS.Geometry
