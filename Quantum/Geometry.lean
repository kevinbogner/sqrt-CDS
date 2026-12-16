import Quantum.GeometryLift

/-!
# Robust lower bound for the six-site Walsh tensor

The two right legs become a controlled-addition gate after the local
Fourier transform. Three layers transmit two crossing wires at full
precision. Combining this amplifier with the ordinary complex error
obstruction rules out the simultaneous discount in price and small
relative Frobenius error.
-/

open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry

theorem impossible [BlockObstruction] : TileObstruction := by
  intro m q w b hw hw1 hb hm Z ht he
  apply Power.no_discount (gate m q) (binary_tile m q w b) (target_transform m q)
    (tile_width hw hw1 hb) (transform_price (ideal_price hb)) (transform_price ht)
    (by linarith) (by linarith) _ (Swap.cost m q hw hw1 hb)
  · rw [target_transform]
    exact Swap.expands m q w b
  · rw [← transform_sub, transform_energy, transform_energy]
    exact he

end QuantumCDS.Geometry
