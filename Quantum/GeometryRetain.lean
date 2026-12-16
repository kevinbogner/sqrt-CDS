import Quantum.GeometryCore

/-! # Charging the retained expansion at the middle sites -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Real Matrix Finset
noncomputable section

variable {n t : ℕ} {A B : Type} {w : ℝ}

abbrev ArrayIndex (t : ℕ) (A B : Type) := Fin t → A × B
abbrev ArrayCore (n t : ℕ) (A B : Type) := Core (t*n) (Fin t → A) (Fin t → B)

def row (x : Word (t*n)) (s : Fin t) : Word n := sectionWord x s

def part (i : Fin t) (z : ArrayCore n t A B) : Core n A B :=
  (((row z.1.1.1 i,row z.1.1.2 i),(row z.1.2.1 i,row z.1.2.2 i)),
    ((z.2.1.1 i,z.2.1.2 i),(z.2.2.1 i,z.2.2.2 i)))

lemma part_local (i : Fin t) :
    (center (t*n) (Fin t → A) (Fin t → B) w).Local (center n A B w) (part i) := by
  intro s x y h
  exact ⟨⟨⟨fun e => congrArg (fun z => row z i) (h.1.1.1 e),
      fun e => congrArg (fun z => row z i) (h.1.1.2 e)⟩,
    ⟨fun e => congrArg (fun z => row z i) (h.1.2.1 e),
      fun e => congrArg (fun z => row z i) (h.1.2.2 e)⟩⟩,
    ⟨⟨fun e => congrFun (h.2.1.1 e) i,fun e => congrFun (h.2.1.2 e) i⟩,
      ⟨fun e => congrFun (h.2.2.1 e) i,fun e => congrFun (h.2.2.2 e) i⟩⟩⟩

def pack (z : (Fin t → A) × (Fin t → B)) : ArrayIndex t A B := fun i => (z.1 i,z.2 i)

def factors (M : Table n A B) (x y : Word (t*n)) (s : Fin t) :=
  M (row x s) (row y s)

def bundle (M : MatrixTable (t*n) (ArrayIndex t A B)) (z : ArrayCore n t A B) : ℂ :=
  if z.1.1.1 = z.1.2.1 ∧ z.1.1.2 = z.1.2.2 then
    M z.1.1.1 z.1.1.2 (pack z.2.1) (pack z.2.2) else 0

def factor (M R : Table n A B) (S : Finset (Fin t)) (i : Fin t) :=
  if i ∈ S then R else M

lemma row_ext {x y : Word (t*n)} (h : ∀ i : Fin t, row x i = row y i) : x = y := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact congrFun (h i) j

lemma bundle_term (M R : Table n A B) (S : Finset (Fin t)) (z : ArrayCore n t A B) :
    bundle (n := n) (fun x y => term (factors M x y) (factors R x y) S) z =
    ∏ i, middle (factor M R S i) (part i z) := by
  unfold bundle
  split
  · next h =>
      dsimp only [term,tensor]
      apply prod_congr rfl
      intro i _
      simp only [factors,pack,part,middle,h.1,h.2, and_self,↓reduceIte]
      by_cases hi : i ∈ S <;> simp [factor,hi]
  · next h =>
      have hn : ∃ i : Fin t, ¬ (row z.1.1.1 i = row z.1.2.1 i ∧
          row z.1.1.2 i = row z.1.2.2 i) := by
        by_contra! he
        exact h ⟨row_ext fun i => (he i).1,row_ext fun i => (he i).2⟩
      obtain ⟨i,hi⟩ := hn
      exact (prod_eq_zero (mem_univ i) (by simp [middle,part,hi])).symm

def mainPart (M R : Table n A B) (t : ℕ) : MatrixTable (t*n) (ArrayIndex t A B) :=
  fun x y => truncated (factors M x y) (factors R x y)

lemma bundle_sum (M R : Table n A B) (z : ArrayCore n t A B) :
    bundle (n := n) (mainPart M R t) z =
      ∑ S ∈ keep t, ∏ i, middle (factor M R S i) (part i z) := by
  simp_rw [← bundle_term M R _ z]
  simp only [bundle,mainPart,truncated,Matrix.sum_apply]
  split <;> simp

variable [Fintype A] [Fintype B]

lemma retained {M R : Table n A B} (t : ℕ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hl : TP (center n A B w) (middle M) (2*n+1/1000))
    (hr : TP (center n A B w) (middle R) (2*n+7)) :
    TP (center (t*n) (Fin t → A) (Fin t → B) w) (bundle (n := n) (mainPart M R t))
      (2*((t:ℝ)*n)+t/100) := by
  let L := center (t*n) (Fin t → A) (Fin t → B) w
  let W (S : Finset (Fin t)) (z : ArrayCore n t A B) :=
    ∏ i, middle (factor M R S i) (part i z)
  have he (S) (hs : S ∈ keep t) : TP L (W S) (2*((t:ℝ)*n)+t/200) := by
    let a (i : Fin t) : ℝ := 2*n+1/1000 + if i ∈ S then 7 else 0
    have h (i : Fin t) : TP L (fun z => middle (factor M R S i) (part i z)) (a i) := by
      by_cases hi : i ∈ S
      · simp only [factor,hi,↓reduceIte,a]
        exact (hr.pull (part_local i)).mono (by linarith)
      · simp only [factor,hi,↓reduceIte,a,add_zero]
        exact hl.pull (part_local i)
    apply (TP.prod (s := univ) (fun i _ => h i)).mono
    have hg : (S.card:ℝ)*65536 ≤ t := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).mp (mem_filter.mp hs).2
    simp only [a,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_mem,
      univ_inter]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  apply ((TP.sum_finset (center_width _ _ _ hw hw1) he).congr
    (fun z => (bundle_sum M R z).symm)).mono
  linarith [cost_keep t,Nat.cast_nonneg (α := ℝ) t]

end
end QuantumCDS.Geometry
