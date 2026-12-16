import Quantum.ChoiLift

/-!
# Real trace pairing

For Hermitian matrices the quadratic form is the squared Hilbert–Schmidt
norm. We only need linearity, positivity and a bound on the marginal.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K]

def pair (X Y : Matrix K K ℂ) : ℝ := (X*Y).trace.re

def square (X : Matrix K K ℂ) : ℝ := pair X X

theorem pair_comm (X Y : Matrix K K ℂ) : pair X Y = pair Y X :=
  congrArg Complex.re (trace_mul_comm X Y)

theorem pair_add (X Y Z : Matrix K K ℂ) : pair (X+Y) Z = pair X Z + pair Y Z := by
  rw [pair, add_mul, trace_add, Complex.add_re]; rfl

theorem pair_add' (X Y Z : Matrix K K ℂ) : pair X (Y+Z) = pair X Y + pair X Z := by
  rw [pair, mul_add, trace_add, Complex.add_re]; rfl

theorem pair_sub (X Y Z : Matrix K K ℂ) : pair (X-Y) Z = pair X Z - pair Y Z := by
  rw [pair, sub_mul, trace_sub, Complex.sub_re]; rfl

theorem pair_sub' (X Y Z : Matrix K K ℂ) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair, mul_sub, trace_sub, Complex.sub_re]; rfl

theorem pair_smul (r : ℝ) (X Y : Matrix K K ℂ) : pair (r • X) Y = r * pair X Y := by
  simp [pair, Matrix.smul_mul, trace_smul]

theorem pair_smul' (r : ℝ) (X Y : Matrix K K ℂ) : pair X (r • Y) = r * pair X Y := by
  rw [pair_comm, pair_smul, pair_comm]

theorem pair_lift (A : Matrix K K ℂ) (X : Op K) : pair (lift A) X = pair A (marginal X) :=
  congrArg Complex.re (trace_lift_mul A X)

theorem square_lift (A : Matrix K K ℂ) : square (lift A) = 2*square A := by
  rw [square, pair_lift, marginal_lift, pair_add', two_mul, square]

theorem pair_nonneg {X Y : Matrix K K ℂ} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ pair X Y :=
  trace_nonneg hx hy

theorem pair_mono {X Y Z : Matrix K K ℂ} (hx : 0 ≤ X) (h : Y ≤ Z) :
    pair X Y ≤ pair X Z := by
  have hh := pair_nonneg hx (sub_nonneg.mpr h)
  rwa [pair_sub',sub_nonneg] at hh

theorem square_nonneg {X : Matrix K K ℂ} (h : X.IsHermitian) : 0 ≤ square X := by
  have hh := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [h.eq] at hh
  exact (Complex.le_def.mp hh).1

omit [Fintype K] in
theorem marginal_hermitian {X : Op K} (h : X.IsHermitian) : (marginal X).IsHermitian := by
  rw [Matrix.IsHermitian, ← marginal_star, h.eq]

omit [Fintype K] in
theorem lift_hermitian {A : Matrix K K ℂ} (h : A.IsHermitian) : (lift A).IsHermitian := by
  rw [Matrix.IsHermitian, ← lift_star, h.eq]

theorem square_marginal {X : Op K} (h : X.IsHermitian) :
    square (marginal X) ≤ 2*square X := by
  have hh := square_nonneg ((h.add h).sub (lift_hermitian (marginal_hermitian h)))
  simp only [square, pair_sub, pair_sub', pair_add, pair_add',
    pair_comm X (lift _), pair_lift, marginal_lift] at hh
  unfold square
  linarith

variable [DecidableEq K]

theorem pair_one (X : Matrix K K ℂ) : pair X 1 = X.trace.re := by simp [pair]

theorem pair_two (X : Matrix K K ℂ) : pair X 2 = 2*X.trace.re := by
  rw [pair, mul_two, trace_add, Complex.add_re,two_mul]

theorem pair_trace_bound {X Y : Matrix K K ℂ} (hy : 0 ≤ Y) (hx : X ≤ 2) :
    pair X Y ≤ 2*Y.trace.re := by
  rw [pair_comm, ← pair_two]
  exact pair_mono hy hx

end
end QuantumCDS.Choi
