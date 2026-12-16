import Quantum.ChoiGradient

/-!
# Repairing the marginal constraint

Sandwich the iterate by the lifted scalar shrink function. A positive
square controls the score lost in this sandwich, using only the penalty
and the trace of the input.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {Z W : Op K}

def repair (W : Op K) : Op K :=
  let J := lift (shrink (marginal W))
  J * W * J

omit [DecidableEq K] in
private theorem sandwich {X : Op K} (hx : X.IsHermitian) (hw : 0 ≤ W) : 0 ≤ X * W * X := by
  have hh := hw.posSemidef.mul_mul_conjTranspose_same X
  rw [hx.eq] at hh
  exact hh.nonneg

theorem repair_feasible (hw : 0 ≤ W) : Feasible (repair W) := by
  refine ⟨sandwich (lift_hermitian (shrink_hermitian _)) hw, ?_⟩
  unfold repair
  rw [marginal_mul_lift, marginal_lift_mul]
  exact shrink_feasible (marginal_hermitian hw.posSemidef.isHermitian)

private theorem shrink_square {A : Matrix K K ℂ} (ha : A.IsHermitian) :
    square (1 - lift (shrink A)) ≤ 2*square (excess A) := by
  have he : 1 - lift (shrink A) = lift (1-shrink A) := by rw [lift_sub, lift_one]
  rw [he,square_lift]
  have h := pair_mono (PosSemidef.one (n := K) (R := ℂ)).nonneg (shrink_error ha)
  simp only [pair, one_mul] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem sandwich_cost {X : Op K} (hz : Box Z) (hw : Box W) (hx : X.IsHermitian) :
    pair Z (X * W * X) ≤ 4*square X := by
  have h1 := pair_trace_bound (sandwich hx hw.1) hz.2
  have hxx : 0 ≤ X * X := by
    have h := posSemidef_conjTranspose_mul_self X
    rw [hx.eq] at h
    exact h.nonneg
  have h2 := pair_trace_bound hxx hw.2
  rw [trace_mul_cycle, trace_mul_comm (X*X)] at h1
  unfold square pair at *
  linarith

private theorem sandwich_loss {J : Op K} (hj : J.IsHermitian) (hz : Box Z) (hw : Box W)
    {r : ℝ} (hr : 0 < r) :
    r*(eval Z W - eval Z (J*W*J)) ≤ r^2*Z.trace.re + 2*square (1-J) := by
  let X := 1-J
  have hx : X.IsHermitian := PosSemidef.one.isHermitian.sub hj
  have hh := pair_nonneg hz.1 (sandwich
    ((PosSemidef.one.isHermitian.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint r)).sub hx) hw.1)
  have he : J*W*J = W - X*W - W*X + X*W*X := by
    unfold X
    noncomm_ring
  rw [he]
  have h0 := mul_nonneg hr.le (pair_nonneg hz.1 (sandwich hx hw.1))
  have h1 := mul_le_mul_of_nonneg_left (pair_trace_bound hz.1 hw.2) (sq_nonneg r)
  rw [pair_comm W] at h1
  have h2 := sandwich_cost hz hw hx
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    pair_sub',pair_smul'] at hh
  change r*(pair Z W/2 - pair Z _/2) ≤ _ + 2*square X
  rw [pair_add', pair_sub',pair_sub']
  linarith

theorem repair_cost {r : ℝ} (hr : 0 < r) (hz : Box Z) (hw : Box W) :
    objective (4/r) Z W - r*Z.trace.re ≤ eval Z (repair W) := by
  have h1 := sandwich_loss (lift_hermitian (shrink_hermitian (marginal W))) hz hw hr
  have h2 := shrink_square (marginal_hermitian hw.1.posSemidef.isHermitian)
  apply le_of_mul_le_mul_left _ hr
  rw [objective, mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
  unfold repair
  linarith

end
end QuantumCDS.Choi
