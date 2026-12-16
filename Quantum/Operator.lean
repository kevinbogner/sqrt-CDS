import Quantum.Interfaces

/-!
# Finite matrix tables for the analytic part of the proof

An entry of a table is an operator on a bipartite Hilbert space.
The horizontal rank separates the two inputs and the two local
matrix spaces. The trace error within one entry uses ordinary
singular values. Its normalization matters when local dimensions grow.
-/
namespace QuantumCDS
open scoped ComplexOrder
noncomputable section

variable {n : ℕ} {I A B : Type}
variable [Fintype I] [DecidableEq I]
def deficit (M : Matrix I I ℂ) : ℝ := Real.logb 2 (Fintype.card I) - entropy M

def density (M : Matrix I I ℂ) : Prop := M.PosSemidef ∧ M.trace = 1

def boundedSpectrum (M : Matrix I I ℂ) (b : ℝ) : Prop :=
  ((↑((2:ℝ)^b) : ℂ) • (1 : Matrix I I ℂ) - (Fintype.card I : ℂ) • M).PosSemidef

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def ApproxRank (M : Table n A B) (c b : ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 2 →
    ∃ (M' : Table n A B) (r : ℕ), HasRank M' r ∧
      Real.logb 2 (1 + (r : ℝ)) ≤ c * (b + Real.logb 2 (1/ξ)) ∧
      ∀ x y, nuclear (M x y - M' x y) ≤ ξ

def Prepared (M : Table n A B) (c b : ℝ) : Prop :=
  (∀ x y, density (M x y) ∧ boundedSpectrum (M x y) (c*b)) ∧ ApproxRank M c b

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V]

def output (w : Source L R) (e : Encoders n L R X Y U V) : Table n (Q × U) V :=
  fun x y i j => ∑ h, (w.p h : ℂ) * ∑ t,
    e.wave (w.state h) x y i.1.1 t (i.1.2,i.2) *
      star (e.wave (w.state h) x y j.1.1 t (j.1.2,j.2))

def response (M : Matrix ((Q × U) × V) ((Q × U) × V) ℂ) (d : Decoder (U × V)) : ℝ :=
  (∑ j : d.Env, ∑ s : Q, ∑ u : U × V, ∑ t : Q, ∑ v : U × V,
    d.op.amp (s,j) u * M ((s,u.1),u.2) ((t,v.1),v.2) * star (d.op.amp (t,j) v)).re / 2

def best (M : Matrix ((Q × U) × V) ((Q × U) × V) ℂ) : ℝ :=
  sSup (Set.range (response M))

def width (L R : Type) [Fintype L] [Fintype R] : ℝ :=
  min (Real.logb 2 (Fintype.card L)) (Real.logb 2 (Fintype.card R))

def budget (n : ℕ) (cost : ℝ) : ℝ := 1 + cost + Real.logb 2 ((n:ℝ)+2)

def Preparation (cost : ∀ (L R U V : Type) [Fintype L] [Fintype R] [Fintype U]
    [Fintype V], ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 → ∃ c : ℝ, 1 ≤ c ∧
  ∀ (n : ℕ) (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
    (w : Source L R) (e : Encoders n L R X Y U V),
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (M : Table n (Q × A) B),
    Prepared M c (budget n (cost L R U V)) ∧
    ∀ x y, |best (M x y) - optimal w e x y| ≤ η

def PriorPreparation := Preparation (fun L R _ _ => width L R)
def MessagePreparation := Preparation (fun _ _ U V => communication U V)

end
end QuantumCDS
