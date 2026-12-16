import Lower.Laws

/-! Public random unions of communication rectangles. No restriction is
placed on the amount of public randomness or the local computation. -/
namespace ExplicitCDS
open Finset
open scoped Classical
noncomputable section

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_true : flag True = 1 := by simp [flag]
@[simp] theorem flag_false : flag False = 0 := by simp [flag]

theorem flag_mem (P : Prop) : flag P ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : P <;> simp [flag, h]

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [h]

theorem flag_or (P Q : Prop) : flag (P ∨ Q) = flag P + flag Q - flag P * flag Q := by
  by_cases h : P <;> simp [h]

theorem flag_not (P : Prop) : flag (¬ P) = 1 - flag P := by
  by_cases h : P <;> simp [flag,h]

variable {X Y I J : Type} {m n : ℕ}

def Cover (m : ℕ) (f : X → Y → Prop) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (U : T → X → Prop) (V : T → Y → Prop),
    Fintype.card T ≤ m ∧ ∀ x y, f x y ↔ ∃ i, U i x ∧ V i y

namespace Cover

variable {f g : X → Y → Prop}

theorem mono (hf : Cover m f) (h : m ≤ n) : Cover n f := by
  obtain ⟨T,_,U,V,hc,he⟩ := hf
  exact ⟨T, inferInstance, U, V, hc.trans h, he⟩

theorem congr (hf : Cover m f) (h : ∀ x y, f x y ↔ g x y) : Cover m g :=
  (show f = g by funext x y; exact propext (h x y)) ▸ hf

theorem empty : Cover 0 (fun _ : X => fun _ : Y => False) :=
  ⟨Empty,inferInstance,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

theorem single (U : X → Prop) (V : Y → Prop) :
    Cover 1 (fun x y => U x ∧ V y) :=
  ⟨Unit,inferInstance,fun _ => U,fun _ => V,by simp,by simp⟩

theorem full : Cover 1 (fun _ : X => fun _ : Y => True) :=
  (single (fun _ => True) (fun _ => True)).congr (by simp)

theorem union (hf : Cover m f) (hg : Cover n g) :
    Cover (m+n) (fun x y => f x y ∨ g x y) := by
  obtain ⟨T,_,U,V,hc,he⟩ := hf
  obtain ⟨S,_,U',V',hc',he'⟩ := hg
  refine ⟨T ⊕ S, inferInstance, Sum.elim U U', Sum.elim V V', ?_, fun x y => ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hc hc'
  · simp [he, he', Sum.exists]

theorem inter (hf : Cover m f) (hg : Cover n g) :
    Cover (m*n) (fun x y => f x y ∧ g x y) := by
  obtain ⟨T,_,U,V,hc,he⟩ := hf
  obtain ⟨S,_,U',V',hc',he'⟩ := hg
  refine ⟨T × S, inferInstance, fun ij x => U ij.1 x ∧ U' ij.2 x,
    fun ij y => V ij.1 y ∧ V' ij.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hc'
  · simp only [he, he']
    constructor
    · rintro ⟨⟨i,hi,hj⟩,⟨j,hk,hl⟩⟩
      exact ⟨(i,j),⟨hi,hk⟩,hj,hl⟩
    · rintro ⟨⟨i,j⟩,⟨hi,hk⟩,hj,hl⟩
      exact ⟨⟨i,hi,hj⟩,j,hk,hl⟩

theorem localMap (hf : Cover m f) (a : I → X) (b : J → Y) :
    Cover m (fun i j => f (a i) (b j)) := by
  obtain ⟨T,_,U,V,hc,he⟩ := hf
  exact ⟨T,inferInstance,fun t i => U t (a i),fun t j => V t (b j),hc,fun i j => he _ _⟩

end Cover

def Draw (m : ℕ) (p : X → Y → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (μ : Law T) (f : T → X → Y → Prop),
    (∀ i, Cover m (f i)) ∧ ∀ x y, μ.avg (fun i => flag (f i x y)) = p x y

namespace Draw
variable {p q : X → Y → ℝ}

theorem mono (hp : Draw m p) (h : m ≤ n) : Draw n p := by
  obtain ⟨T,_,μ,f,hf,he⟩ := hp
  exact ⟨T,inferInstance,μ,f,fun i => (hf i).mono h,he⟩

theorem congr (hp : Draw m p) (h : ∀ x y, p x y = q x y) : Draw m q :=
  (show p = q by funext x y; exact h x y) ▸ hp

theorem mem (hp : Draw m p) (x : X) (y : Y) : p x y ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨T,_,μ,f,_,he⟩ := hp
  rw [← he]
  exact ⟨(μ.avg_const 0).symm.trans_le (μ.avg_mono fun i => (flag_mem _).1),
    (μ.avg_mono fun i => (flag_mem _).2).trans_eq (μ.avg_const 1)⟩

theorem zero : Draw 0 (fun _ : X => fun _ : Y => 0) :=
  ⟨Unit,inferInstance,Law.point,fun _ _ _ => False,fun _ => Cover.empty, by simp⟩

theorem mul (hp : Draw m p) (hq : Draw n q) : Draw (m*n) (fun x y => p x y * q x y) := by
  obtain ⟨T,_,μ,f,hf,he⟩ := hp
  obtain ⟨S,_,ν,g,hg,he'⟩ := hq
  refine ⟨T × S,inferInstance,μ.prod ν,fun ij x y => f ij.1 x y ∧ g ij.2 x y,
    fun ij => (hf _).inter (hg _), fun x y => ?_⟩
  rw [Law.prod_avg]
  simp only [flag_and, Law.mul_avg, he', Law.avg_mul, he]

theorem union (hp : Draw m p) (hq : Draw n q) :
    Draw (m+n) (fun x y => p x y + q x y - p x y * q x y) := by
  obtain ⟨T,_,μ,f,hf,he⟩ := hp
  obtain ⟨S,_,ν,g,hg,he'⟩ := hq
  refine ⟨T × S,inferInstance,μ.prod ν,fun ij x y => f ij.1 x y ∨ g ij.2 x y,
    fun ij => (hf _).union (hg _), fun x y => ?_⟩
  rw [Law.prod_avg]
  simp only [flag_or, Law.avg_sub, Law.avg_add, Law.avg_const, Law.mul_avg, he',
    Law.avg_mul, he]

theorem mix [Fintype I] (μ : Law I) {a : I → X → Y → ℝ} (h : ∀ i, Draw m (a i)) :
    Draw m (fun x y => μ.avg fun i => a i x y) := by
  unfold Draw at h
  choose T hT ν f hf he using h
  let : ∀ i, Fintype (T i) := hT
  refine ⟨Sigma T,inferInstance,μ.bind ν,fun z => f z.1 z.2,fun z => hf _ _,fun x y => ?_⟩
  rw [Law.bind_avg]
  exact μ.avg_congr fun i => he i x y

theorem retain (hp : Draw m p) {α : ℝ} (h : α ∈ Set.Icc (0:ℝ) 1) :
    Draw m (fun x y => α * p x y) := by
  let a := fun b : Bool => if b then p else fun _ _ => (0:ℝ)
  have ha (b) : Draw m (a b) := by
    cases b
    · exact zero.mono (Nat.zero_le _)
    · exact hp
  refine (mix (Law.coin α h) ha).congr fun x y => ?_
  simp [Law.coin, Law.avg, a]

theorem localMap (hp : Draw m p) (a : I → X) (b : J → Y) :
    Draw m (fun i j => p (a i) (b j)) := by
  obtain ⟨T,_,μ,f,hf,he⟩ := hp
  exact ⟨T,inferInstance,μ,fun t i j => f t (a i) (b j),fun t => (hf t).localMap a b,
    fun i j => he _ _⟩

variable [Fintype X] [Fintype Y]

/-- The probability of a rectangle test can be a product of local biases. -/
theorem rankOne {u : X → ℝ} {v : Y → ℝ} (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1) :
    Draw 1 (fun x y => u x * v y) := by
  let μ := fun x => Law.coin (u x) (hu x)
  let ν := fun y => Law.coin (v y) (hv y)
  have he {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
      (z : I) :
      (Law.table (fun i => Law.coin _ (hw i))).avg (fun a => flag (a z = true)) = w z := by
    refine (Law.table_avg _ z (fun b => flag (b = true))).trans ?_
    simp [Law.avg, Law.coin, flag]
  refine ⟨(X → Bool) × (Y → Bool),inferInstance,(Law.table μ).prod (Law.table ν),
    fun ab x y => ab.1 x = true ∧ ab.2 y = true,fun ab => Cover.single _ _,fun x y => ?_⟩
  rw [Law.prod_avg]
  simp only [flag_and, Law.mul_avg, Law.avg_mul]
  rw [he u hu x, he v hv y]

/-- Public coins can generate proposals for all x and y before Merlin
selects a certificate. No proposal label is included in the certificate. -/
theorem proposals [Fintype I] [Fintype J] (μ : X → Law I) (ν : Y → Law J)
    {f : (X × I) → (Y × J) → ℝ} (hf : Draw m f) :
    Draw m (fun x y => (μ x).avg fun i => (ν y).avg fun j => f (x,i) (y,j)) := by
  have ha (a : X → I) (b : Y → J) :=
    hf.localMap (fun x : X => (x,a x)) (fun y : Y => (y,b y))
  refine (mix (Law.table μ) (fun a => mix (Law.table ν) (ha a))).congr fun x y => ?_
  refine Eq.trans ((Law.table μ).avg_congr fun a =>
    Law.table_avg ν y (fun j => f (x,a x) (y,j))) ?_
  exact Law.table_avg μ x (fun i => (ν y).avg fun j => f (x,i) (y,j))


end Draw
end
end ExplicitCDS
