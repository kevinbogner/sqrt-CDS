import Quantum.Operator
import OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final

/-! # Six sites for a matrix with two input labels -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
noncomputable section

abbrev Tile (m q : ℕ) := ((Word m × Word m) × (Word m × Word m)) × (Word q × Word q)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

def tile (m q : ℕ) (w b : ℝ) : Layout Plane (Tile m q) :=
  ((Layout.wire (pt (-w/2) (1/2)) (pt (w/2) (1/2)) (Word m)).prod
    (Layout.wire (pt (-w/2) (-1/2)) (pt (w/2) (-1/2)) (Word m))).prod
    (Layout.wire (pt 0 (b/2)) (pt 0 (-b/2)) (Word q))

def ideal (m q : ℕ) : Tile m q → ℂ :=
  fun (((x,y),(x',y')),(i,j)) => if x = x' ∧ y = y' ∧ i = j then (walsh x y : ℂ) else 0

def TileObstruction : Prop :=
  ∀ {m q : ℕ} {w b : ℝ}, 0 < w → w ≤ 1 → 2 ≤ b → 10000*b ≤ (m : ℝ)*w^2 →
    ∀ {Z : Tile m q → ℂ}, TP (tile m q w b) Z (2*m+b*q+(m:ℝ)*w^2/20) →
      Robust.energy (ideal m q - Z) ≤ (((2:ℝ)^32)⁻¹)^2 * Robust.energy (ideal m q) → False

end
end QuantumCDS.Geometry
