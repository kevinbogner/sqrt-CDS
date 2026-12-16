import Quantum.GeometryWalsh
import Quantum.GeometrySites

/-!
# Three layers of controlled addition transmit two crossing wires

The middle layer is reflected. Thus it adds from the opposite side.
This exchanges the input labels, while all three vertical operator
wires remain independent. We scale the full arrangement by one third.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry.Swap
open Finset
open scoped Classical
noncomputable section

abbrev Layers (m q : ℕ) := Fin 3 → Tile m q

variable {m q : ℕ}

def spin (j : Fin 3) (z : Plane) :=
  pt ((if j = 1 then -z 0 else z 0)/3) ((z 1 + (1-j.val : ℝ))/3)

lemma spin_dist (j : Fin 3) (x y : Plane) :
    dist (spin j x) (spin j y) = (3:ℝ)⁻¹ * dist x y := by
  have he (z : Plane) : z = pt (z 0) (z 1) := by ext i; fin_cases i <;> rfl
  have hd : dist x y = Real.sqrt ((x 0-y 0)^2+(x 1-y 1)^2) := by
    conv_lhs => rw [he x, he y]
    exact dist_pt ..
  rw [spin, spin, hd, dist_pt, ← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3⁻¹),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  split <;> ring

def wireLabel (n : ℕ) (u v : Plane) : Label where
  A := Word n
  x := u
  y := v
  z := v

def wires (m q : ℕ) (w b : ℝ) : Book where
  I := Bool ⊕ Fin 3
  lab
    | .inl false => wireLabel m (spin 0 (pt (-w/2) (1/2))) (spin 2 (pt (w/2) (-1/2)))
    | .inl true => wireLabel m (spin 0 (pt (w/2) (1/2))) (spin 2 (pt (-w/2) (-1/2)))
    | .inr j => wireLabel q (spin j (pt 0 (b/2))) (spin j (pt 0 (-b/2)))

def join (x : Layers m q) :=
  (x 0).1.2.swap = (x 1).1.1 ∧ (x 1).1.2.swap = (x 2).1.1

def pack (w b : ℝ) (x : Layers m q) : (wires m q w b).Index
  | .inl false => ((x 0).1.1.1,(x 2).1.2.2,(x 2).1.2.2)
  | .inl true => ((x 0).1.1.2,(x 2).1.2.1,(x 2).1.2.1)
  | .inr j => ((x j).2.1,(x j).2.2,(x j).2.2)

private def step (a b : Word m) (i : Word q) : Tile m q := (((a,b),(a,a+b)),(i,i))

private def program (a b : Word m) (i : Fin 3 → Word q) : Layers m q :=
  ![step a b (i 0), step (a+b) a (i 1), step b (a+b) (i 2)]

private lemma cancel (a b : Word m) : a+b+a = b := by
  rw [add_right_comm, twice, zero_add]

private lemma cancel' (a b : Word m) : b+(a+b) = a := by
  rw [add_left_comm, twice, add_zero]

private lemma program_join (a b : Word m) (i : Fin 3 → Word q) : join (program a b i) :=
  ⟨rfl, Prod.ext (cancel a b) rfl⟩

private lemma program_gate (a b : Word m) (i : Fin 3 → Word q) (j : Fin 3) :
    program a b i j ∈ gate m q := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

private lemma step_unique (x : Tile m q) (hx : x ∈ gate m q) :
    x = step x.1.1.1 x.1.1.2 x.2.1 := by
  rw [mem_gate] at hx
  exact Prod.ext (Prod.ext rfl (Prod.ext hx.1.symm hx.2.1.symm)) (Prod.ext rfl hx.2.2.symm)

private lemma determined (x : Layers m q) (h : join x) (hg : ∀ j, x j ∈ gate m q) :
    x = program (x 0).1.1.1 (x 0).1.1.2 (fun j => (x j).2.1) := by
  have h₁ : (x 1).1.1 = ((x 0).1.1.1 + (x 0).1.1.2, (x 0).1.1.1) :=
    h.1.symm.trans (Prod.ext ((mem_gate _).mp (hg 0)).2.1.symm ((mem_gate _).mp (hg 0)).1.symm)
  have h₂ : (x 2).1.1 = ((x 0).1.1.2, (x 0).1.1.1 + (x 0).1.1.2) := by
    rw [← h.2, step_unique _ (hg 1)]
    simp [step, h₁, cancel]
  funext j
  fin_cases j
  · exact step_unique _ (hg 0)
  · exact (step_unique _ (hg 1)).trans (by rw [h₁]; rfl)
  · exact (step_unique _ (hg 2)).trans (by rw [h₂]; rfl)

private lemma label_good (t : Label) (x : t.Index) :
    t.tensor x ≠ 0 ↔ x.1 = x.2.1 ∧ x.1 = x.2.2 := by simp [Label.tensor, triple]

variable {w b : ℝ}

lemma good (x : Layers m q) (h : join x) (hg : ∀ j, x j ∈ gate m q) :
    (wires m q w b).tensor (pack w b x) ≠ 0 := by
  rw [determined x h hg, Book.tensor_ne_zero]
  intro j
  rw [label_good]
  rcases j with (_|_) | i
  · exact ⟨(cancel' _ _).symm, (cancel' _ _).symm⟩
  · exact ⟨rfl,rfl⟩
  · fin_cases i <;> exact ⟨rfl,rfl⟩

lemma cover (y : (wires m q w b).Index) (hy : (wires m q w b).tensor y ≠ 0) :
    ∃ x : Layers m q, (∀ j, x j ∈ gate m q) ∧ join x ∧ pack w b x = y := by
  let a : Word m := (y (.inl false)).1
  let c : Word m := (y (.inl true)).1
  let v : Fin 3 → Word q := fun i => (y (.inr i)).1
  refine ⟨program a c v, program_gate a c v, program_join .., ?_⟩
  funext i
  have hh := (label_good _ _).mp (((wires m q w b).tensor_ne_zero y).mp hy i)
  rcases i with (_|_) | j
  · exact Prod.ext rfl (Prod.ext ((cancel' a c).trans hh.1) ((cancel' a c).trans hh.2))
  · exact Prod.ext rfl (Prod.ext hh.1 hh.2)
  · fin_cases j <;> exact Prod.ext rfl (Prod.ext hh.1 hh.2)

private lemma join_sub (x y : Layers m q) (hx : join x) (hy : join y) : join (x-y) :=
  ⟨congrArg₂ (·-·) hx.1 hy.1, congrArg₂ (·-·) hx.2 hy.2⟩

lemma similar (x y : Layers m q) (hx : join x) (hy : join y)
    (h : ∀ j, x j - y j ∈ gate m q) :
    (wires m q w b).Similar (pack w b x) (pack w b y) := by
  have he : pack w b x - pack w b y = pack w b (x-y) := by
    funext j
    rcases j with (_|_) | i <;> rfl
  rw [Book.Similar, he, Book.mem_diag]
  exact good _ (join_sub x y hx hy) h

lemma unique (x y : Layers m q) (hx : join x) (hy : join y)
    (h : ∀ j, x j - y j ∈ gate m q) (e : pack w b x = pack w b y) : x = y := by
  have h₁ : (x 0).1.1.1 = (y 0).1.1.1 := congrArg (fun z : Word m × Word m × Word m => z.1) (congrFun e (.inl false))
  have h₂ : (x 0).1.1.2 = (y 0).1.1.2 := congrArg Prod.fst (congrFun e (.inl true))
  have h₃ (j : Fin 3) : (x j).2.1 = (y j).2.1 := congrArg (fun z : Word q × Word q × Word q => z.1) (congrFun e (.inr j))
  apply sub_eq_zero.mp
  rw [determined _ (join_sub x y hx hy) h]
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, h₁,h₂,h₃, sub_self]
  funext i
  fin_cases i <;> simp [program,step]

end
end QuantumCDS.Geometry.Swap
