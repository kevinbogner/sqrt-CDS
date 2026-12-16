import Quantum.Interfaces

/-! # The ensemble of a pure state -/
namespace QuantumCDS
noncomputable section
variable {L R : Type} [Fintype L] [Fintype R]

def Source.pure (v : Pure L R) : Source L R where
  count := 1
  p := fun _ => 1
  nonneg := fun _ => by norm_num
  total := by simp
  state := fun _ => v

lemma left_pure (v : Pure L R) : left (Source.pure v) = pureLeft v := by
  ext i j
  apply Finset.sum_congr rfl
  intro r _
  change (∑ _ : Fin 1, (↑(1:ℝ):ℂ) * v.amp i r * star (v.amp j r)) = _
  rw [Fintype.sum_unique,Complex.ofReal_one,one_mul]

end
end QuantumCDS
