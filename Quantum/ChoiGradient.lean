import Quantum.ChoiClip

/-!
# Quadratic bounds for the penalized objective

The excess over one is the maximizing positive matrix in the variational
formula for its squared norm. Comparing two maximizers gives both bounds
for a gradient step, without differentiating matrix functions.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K]
variable {A B V : Matrix K K ℂ}

theorem excess_hermitian (A : Matrix K K ℂ) : (excess A).IsHermitian :=
  (excess_nonneg A).posSemidef.isHermitian

theorem excess_le {V : Matrix K K ℂ} (ha : A.IsHermitian) (hv : 0 ≤ V) :
    pair (A-1) V ≤ pair (excess A) V := by
  rw [pair_comm, pair_comm (excess A)]
  exact pair_mono hv (excess_ge ha)

theorem excess_support (ha : A.IsHermitian) (hb : B.IsHermitian) :
    square (excess A) + 2 * pair (excess A) (B-A) ≤ square (excess B) := by
  have h := square_nonneg ((excess_hermitian A).sub (excess_hermitian B))
  have he := pair_excess ha
  have hle := excess_le hb (excess_nonneg A)
  simp only [square,pair_sub,pair_sub',pair_comm] at *
  linarith

theorem excess_growth (ha : A.IsHermitian) (hb : B.IsHermitian) :
    square (excess B) ≤ square (excess A) + 2 * pair (excess A) (B-A) + square (B-A) := by
  have h := square_nonneg (((excess_hermitian B).sub (excess_hermitian A)).sub (hb.sub ha))
  have he := pair_excess hb
  have hle := excess_le ha (excess_nonneg B)
  simp only [square,pair_sub,pair_sub',pair_comm] at *
  linarith

theorem excess_vanishes (ha : A.IsHermitian) (h : A ≤ 1) : square (excess A) = 0 := by
  refine le_antisymm ?_ (square_nonneg (excess_hermitian A))
  rw [← pair_excess ha, pair_sub, pair_comm A, pair_comm (1 : Matrix K K ℂ)]
  exact sub_nonpos.mpr (pair_mono (excess_nonneg A) h)

def objective (c : ℝ) (Z W : Op K) : ℝ :=
  eval Z W - c * square (excess (marginal W))

def grad (c : ℝ) (Z W : Op K) : Op K :=
  (1/2:ℝ) • Z - (2*c) • lift (excess (marginal W))

variable {c : ℝ} {Z W Y : Op K}

theorem grad_hermitian (c : ℝ) (hz : Z.IsHermitian) (W : Op K) :
    (grad c Z W).IsHermitian :=
  (hz.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (1/2:ℝ))).sub
    ((lift_hermitian (excess_hermitian _)).smul (by simp [IsSelfAdjoint]))

theorem objective_feasible (c : ℝ) (Z : Op K) (hw : Feasible W) :
    objective c Z W = eval Z W := by
  have he := excess_vanishes (marginal_hermitian hw.1.posSemidef.isHermitian) hw.2
  rw [objective, he, mul_zero, sub_zero]

theorem pair_grad (c : ℝ) (Z W Y : Op K) :
    pair (grad c Z W) (Y-W) = eval Z Y - eval Z W -
      2*c * pair (excess (marginal W)) (marginal Y-marginal W) := by
  rw [grad, pair_sub, pair_smul, pair_smul, pair_lift, marginal_sub, pair_sub' Z]
  change 1/2 * (pair Z Y - pair Z W) - _ = pair Z Y / 2 - pair Z W / 2 - _
  ring

theorem objective_upper (hc : 0 ≤ c) (Z : Op K) (hw : W.IsHermitian) (hy : Y.IsHermitian) :
    objective c Z Y ≤ objective c Z W + pair (grad c Z W) (Y-W) := by
  have h := mul_le_mul_of_nonneg_left
    (excess_support (marginal_hermitian hw) (marginal_hermitian hy)) hc
  rw [pair_grad, objective, objective]
  linarith

theorem objective_lower (hc : 0 ≤ c) (Z : Op K) (hw : W.IsHermitian) (hy : Y.IsHermitian) :
    objective c Z W + pair (grad c Z W) (Y-W) - 2*c*square (Y-W) ≤ objective c Z Y := by
  have h := mul_le_mul_of_nonneg_left
    (excess_growth (marginal_hermitian hw) (marginal_hermitian hy)) hc
  have h' := mul_le_mul_of_nonneg_left (square_marginal (hy.sub hw)) hc
  rw [marginal_sub] at h'
  rw [pair_grad, objective, objective]
  linarith

end
end QuantumCDS.Choi
