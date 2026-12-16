import Quantum.Analytic
import Lower.Rectangles

/-! The two nested averages in clipped classical distinguishing distance. -/
namespace ExplicitCDS.Direct
noncomputable section
open Real Finset
open scoped BigOperators

variable {n : ℕ} {Ω T : Type} [Fintype Ω] [Fintype T]

def Split (f : Word n → Word n → ℝ) : Prop :=
  ∃ a b : Word n → ℝ, ∀ x y, f x y = a x * b y

abbrev Weights (n : ℕ) (Ω T : Type) := Bool → Ω → T → Word n → Word n → ℝ

def Good (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T) (t : ℝ) : Prop :=
  (∀ s i j, Split (W s i j)) ∧
  (∀ s i j x y, W s i j x y ∈ Set.Icc (0:ℝ) (2^t)) ∧
  ∀ s x y, μ.avg (fun i => ρ.avg fun j => W s i j x y) ≤ 1

def signal (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T) (x y : Word n) : ℝ :=
  μ.avg fun i => |ρ.avg (fun j => W false i j x y) - ρ.avg (fun j => W true i j x y)|

variable {m l : ℕ}

def cell (W : Weights n (Fin m) (Fin l)) (s : Bool) (i : Fin m) (x y : Word n) : ℝ :=
  𝔼 j, W s i j x y

def empirical (W : Weights n (Fin m) (Fin l)) (x y : Word n) : ℝ :=
  𝔼 i, |cell W false i x y - cell W true i x y|

def Admissible (W : Weights n (Fin m) (Fin l)) : Prop :=
  (∀ s i j, Split (W s i j)) ∧ (∀ s i j x y, 0 ≤ W s i j x y) ∧
  ∀ x y, (𝔼 i, (cell W false i x y + cell W true i x y)) ≤ 4

def Sampling : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T),
    Good μ ρ W t →
    ∃ (m l : ℕ) (_ : NeZero m) (_ : NeZero l) (P : Weights n (Fin m) (Fin l)),
      Admissible P ∧ logb 2 (1 + (m:ℝ)*l) ≤ C * (1+t+logb 2 ((n:ℝ)+2)) ∧
      ∀ x y, |empirical P x y - signal μ ρ W x y| ≤ η

def HardList : Prop :=
  ∀ h : ℝ, 0 < h → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (m l : ℕ) [NeZero m] [NeZero l] (P : Weights n (Fin m) (Fin l)),
      Admissible P → h ≤ |QuantumCDS.bias (empirical P)| →
      c * sqrt n ≤ logb 2 (1 + (m:ℝ)*l) + logb 2 ((n:ℝ)+2)

def HardSignal : Prop :=
  ∀ h : ℝ, 0 < h → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ t : ℝ, 0 ≤ t →
    ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T),
    Good μ ρ W t → h ≤ |QuantumCDS.bias (signal μ ρ W)| → c * sqrt n ≤ t

end
end ExplicitCDS.Direct
