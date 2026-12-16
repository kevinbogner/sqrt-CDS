import Quantum.ChoiGradient

/-!
# Projected gradient iterations

The projection inequality pays for one step by the drop in squared
distance to the comparison operator. Summing with monotonicity of the
objective gives the last-iterate bound.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K]
variable {c : ℝ} {Z W U : Op K}

def step (c : ℝ) (Z W : Op K) : Op K := clip (W + (4*c)⁻¹ • grad c Z W)

theorem step_input (c : ℝ) (hz : Z.IsHermitian) (hw : Box W) :
    (W + (4*c)⁻¹ • grad c Z W).IsHermitian :=
  hw.1.posSemidef.isHermitian.add ((grad_hermitian c hz W).smul (by simp [IsSelfAdjoint]))

theorem step_box (c : ℝ) (hz : Z.IsHermitian) (hw : Box W) : Box (step c Z W) :=
  clip_box (step_input c hz hw)

private theorem projected (hc : 0 < c) (hz : Z.IsHermitian) (hw : Box W) (hu : Box U) :
    pair (grad c Z W) (U-step c Z W) ≤ 4*c * pair (step c Z W-W) (U-step c Z W) := by
  let Y := step c Z W
  have hh : pair (W + (4*c)⁻¹ • grad c Z W - Y) (U-Y) ≤ 0 :=
    clip_ineq (step_input c hz hw) hu
  rw [pair_sub, pair_add, pair_smul] at hh
  have h : (4*c)⁻¹ * pair (grad c Z W) (U-Y) ≤ pair (Y-W) (U-Y) := by
    rw [pair_sub]
    linarith
  exact (inv_mul_le_iff₀ (by positivity : 0 < 4*c)).mp h

theorem progress (hc : 0 < c) (hz : Z.IsHermitian) (hw : Box W) (hu : Box U) :
    objective c Z U - objective c Z (step c Z W) ≤
      2*c * (square (U-W) - square (U-step c Z W)) := by
  let Y := step c Z W
  have h1 := objective_upper hc.le Z hw.1.posSemidef.isHermitian hu.1.posSemidef.isHermitian
  have h2 := objective_lower hc.le Z hw.1.posSemidef.isHermitian
    (step_box c hz hw).1.posSemidef.isHermitian
  have h3 := projected hc hz hw hu
  have he : square (U-W) - square (U-Y) = 2*pair (Y-W) (U-Y) + square (Y-W) := by
    simp only [square,pair_sub',pair_comm]
    ring
  unfold Y at he
  rw [he]
  rw [pair_sub'] at h1 h2 h3
  linarith

theorem progress_mono (hc : 0 < c) (hz : Z.IsHermitian) (hw : Box W) :
    objective c Z W ≤ objective c Z (step c Z W) := by
  have h := progress hc hz hw hw
  have hsq := square_nonneg
    (hw.1.posSemidef.isHermitian.sub (step_box c hz hw).1.posSemidef.isHermitian)
  have he : square (W-W) = 0 := by simp [square, pair]
  rw [he] at h
  linarith [mul_nonneg hc.le hsq]

def iterate (c : ℝ) (Z : Op K) : ℕ → Op K
  | 0 => 0
  | m+1 => step c Z (iterate c Z m)

theorem iterate_box (c : ℝ) (hz : Z.IsHermitian) (m : ℕ) : Box (iterate c Z m) := by
  induction m with
  | zero => exact ⟨le_rfl, feasible_zero.le_two⟩
  | succ m ih => exact step_box c hz ih

theorem iterate_bound (hc : 0 < c) (hz : Z.IsHermitian) (hu : Box U) (m : ℕ) :
    m * (objective c Z U - objective c Z (iterate c Z m)) +
        2*c*square (U-iterate c Z m) ≤ 2*c*square U := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    have hw := iterate_box c hz m
    have h := progress hc hz hw hu
    have hm := mul_le_mul_of_nonneg_left (progress_mono hc hz hw) (Nat.cast_nonneg (α := ℝ) m)
    rw [iterate, Nat.cast_succ]
    linarith

theorem compare (hc : 0 < c) (hz : Z.IsHermitian) (hu : Feasible U)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 2*c ≤ (m:ℝ)*t) :
    eval Z U - t*(Uᴴ*U).trace.re ≤ objective c Z (iterate c Z m) := by
  have h := iterate_bound hc hz ⟨hu.1,hu.le_two⟩ m
  rw [objective_feasible c Z hu] at h
  have hp := square_nonneg (hu.1.posSemidef.isHermitian.sub
    (iterate_box c hz m).1.posSemidef.isHermitian)
  rw [hu.1.posSemidef.isHermitian.eq]
  change eval Z U - t*square U ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  linarith [mul_nonneg hc.le hp, mul_le_mul_of_nonneg_right ht
    (square_nonneg hu.1.posSemidef.isHermitian)]

end
end QuantumCDS.Choi
