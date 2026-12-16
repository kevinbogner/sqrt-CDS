import Quantum.Operator

/-! # Rules for the rank across the input split -/
namespace QuantumCDS
noncomputable section
open Finset

variable {n r s : ℕ} {A B : Type} {M N : Table n A B}

lemma HasRank.of_factors {I : Type} [Fintype I] (hr : Fintype.card I = r)
    (u : Word n → A → A → I → ℂ) (v : Word n → B → B → I → ℂ)
    (h : ∀ x y i j k l, M x y (i,k) (j,l) = ∑ t, u x i j t * v y k l t) :
    HasRank M r := by
  let e := (Fintype.equivFinOfCardEq hr).symm
  exact ⟨fun x i j t => u x i j (e t), fun y k l t => v y k l (e t),
    fun x y i j k l => (h x y i j k l).trans (e.sum_comp fun t => u x i j t * v y k l t).symm⟩

lemma HasRank.add (h : HasRank M r) (g : HasRank N s) : HasRank (M + N) (r+s) := by
  obtain ⟨u,v,H⟩ := h
  obtain ⟨u',v',G⟩ := g
  apply HasRank.of_factors (I := Fin r ⊕ Fin s) (by simp)
    (fun x i j => Sum.elim (u x i j) (u' x i j))
    (fun y k l => Sum.elim (v y k l) (v' y k l))
  intro x y i j k l
  simp only [Pi.add_apply, Matrix.add_apply, H, G, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma HasRank.localize (h : HasRank M r) (a b : Word n → ℂ) (f g : Word n → Word n) :
    HasRank (fun x y => (a x * b y) • M (f x) (g y)) r := by
  obtain ⟨u,v,H⟩ := h
  refine ⟨fun x i j t => a x * u (f x) i j t, fun y k l t => b y * v (g y) k l t, ?_⟩
  intro x y i j k l
  simp only [Matrix.smul_apply, smul_eq_mul, H, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma HasRank.scale (h : HasRank M r) (a : ℂ) : HasRank (fun x y => a • M x y) r := by
  simpa using h.localize (fun _ => a) (fun _ => 1) id id

lemma HasRank.one [DecidableEq A] [DecidableEq B] :
    HasRank (fun _ _ => 1 : Table n A B) 1 := by
  refine ⟨fun _ i j _ => if i = j then 1 else 0,
    fun _ k l _ => if k = l then 1 else 0, ?_⟩
  intro x y i j k l
  by_cases h : i = j <;> by_cases g : k = l <;> simp [Matrix.one_apply,h,g]

lemma HasRank.choose (h : HasRank M r) (g : HasRank N s) (p q : Word n → Bool)
    (f f' : Word n → Word n) :
    HasRank (fun x y => if p x = q y then M (f x) (f' y) else N (f x) (f' y))
      (r+r+(s+s)) := by
  let a (b : Bool) (x : Word n) : ℂ := if p x = b then 1 else 0
  let d (b : Bool) (y : Word n) : ℂ := if q y = b then 1 else 0
  have H := ((h.localize (a false) (d false) f f').add
    (h.localize (a true) (d true) f f')).add
      ((g.localize (a true) (d false) f f').add (g.localize (a false) (d true) f f'))
  convert H using 1
  funext x y
  cases e : p x <;> cases j : q y <;> simp [e,j,a,d]

end
end QuantumCDS
