import Quantum.Operator

/-!
# Feasible recovery operators

Partial trace over a qubit is the sum of the diagonal blocks. Pinching
the qubit bounds any positive operator by twice the identity on the
qubit tensored with that partial trace. A feasible Choi matrix therefore
lies between zero and twice the identity.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix Finset
open scoped ComplexOrder MatrixOrder

abbrev Op (K : Type) := Matrix (Q × K) (Q × K) ℂ

variable {K : Type}

def block (Z : Op K) (s t : Q) : Matrix K K ℂ := Z.submatrix (s, ·) (t, ·)

def marginal (Z : Op K) : Matrix K K ℂ := block Z 0 0 + block Z 1 1

def includeAt (s : Q) (Z : Matrix K K ℂ) : Op K :=
  fun i j => if i.1 = s ∧ j.1 = s then Z i.2 j.2 else 0

def lift (Z : Matrix K K ℂ) : Op K := includeAt 0 Z + includeAt 1 Z

theorem marginal_apply (Z : Op K) (i j : K) :
    marginal Z i j = ∑ s, Z (s,i) (s,j) := by
  rw [Fin.sum_univ_two]
  rfl

theorem marginal_add (Z Y : Op K) : marginal (Z + Y) = marginal Z + marginal Y := by
  ext i j
  simp only [marginal_apply, Matrix.add_apply, sum_add_distrib]

theorem marginal_includeAt (s : Q) (Z : Matrix K K ℂ) : marginal (includeAt s Z) = Z := by
  ext i j
  simp [marginal_apply, includeAt]

theorem marginal_nonneg {Z : Op K} (h : 0 ≤ Z) : 0 ≤ marginal Z :=
  add_nonneg (h.posSemidef.submatrix (0, ·)).nonneg (h.posSemidef.submatrix (1, ·)).nonneg

theorem lift_apply (Z : Matrix K K ℂ) (i j : Q × K) :
    lift Z i j = if i.1 = j.1 then Z i.2 j.2 else 0 := by
  obtain ⟨s,u⟩ := i
  obtain ⟨t,v⟩ := j
  fin_cases s <;> fin_cases t <;> simp [lift, includeAt]

theorem lift_sub (Z Y : Matrix K K ℂ) : lift (Z-Y) = lift Z - lift Y := by
  ext i j
  simp only [lift_apply, Matrix.sub_apply]
  split <;> simp

variable [Fintype K]

theorem factor {Z : Matrix K K ℂ} (h : 0 ≤ Z) : ∃ T : Matrix K K ℂ, Tᴴ * T = Z := by
  classical
  refine ⟨CFC.sqrt Z, ?_⟩
  rw [(CFC.sqrt_nonneg Z).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Z h]

theorem trace_nonneg {Z Y : Matrix K K ℂ} (hz : 0 ≤ Z) (hy : 0 ≤ Y) :
    0 ≤ (Z * Y).trace.re := by
  obtain ⟨T, rfl⟩ := factor hz
  rw [trace_mul_cycle, trace_mul_cycle]
  exact (Complex.le_def.mp (hy.posSemidef.mul_mul_conjTranspose_same T).trace_nonneg).1

theorem includeAt_nonneg (s : Q) {Z : Matrix K K ℂ} (hz : 0 ≤ Z) :
    0 ≤ includeAt s Z := by
  classical
  let T : Matrix (Q × K) K ℂ := of fun i j => if i.1 = s ∧ i.2 = j then 1 else 0
  have he : includeAt s Z = T * Z * Tᴴ := by
    ext i j
    by_cases hi : i.1 = s <;> by_cases hj : j.1 = s <;>
      simp [includeAt, Matrix.mul_apply, T, Matrix.conjTranspose_apply, hi, hj]
  rw [he]
  exact (hz.posSemidef.mul_mul_conjTranspose_same T).nonneg

theorem lift_nonneg {Z : Matrix K K ℂ} (hz : 0 ≤ Z) : 0 ≤ lift Z :=
  add_nonneg (includeAt_nonneg _ hz) (includeAt_nonneg _ hz)

theorem lift_mono {Z Y : Matrix K K ℂ} (h : Z ≤ Y) : lift Z ≤ lift Y := by
  rw [← sub_nonneg, ← lift_sub]
  exact lift_nonneg (sub_nonneg.mpr h)

variable [DecidableEq K]

omit [Fintype K] in
theorem lift_one : lift (1 : Matrix K K ℂ) = 1 := by
  ext i j
  simp only [lift_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> grind

/-- Pinching in the reference basis. The first term below flips the
off-diagonal signs. The last two insert the opposite diagonal blocks. -/
theorem pinch {Z : Op K} (h : 0 ≤ Z) : Z ≤ 2 * lift (marginal Z) := by
  let S : Op K := diagonal fun i => if i.1 = 0 then 1 else -1
  have he : 2 * lift (marginal Z) - Z =
      S * Z * Sᴴ + 2 * (includeAt 0 (block Z 1 1) + includeAt 1 (block Z 0 0)) := by
    ext ⟨s,u⟩ ⟨t,v⟩
    fin_cases s <;> fin_cases t <;>
      simp [two_mul, S, Matrix.diagonal_mul, Matrix.mul_diagonal, marginal, block, lift,
        includeAt] <;> ring
  rw [← sub_nonneg, he, two_mul]
  have h1 := (h.posSemidef.mul_mul_conjTranspose_same S).nonneg
  have h2 := add_nonneg (includeAt_nonneg 0 (h.posSemidef.submatrix (1, ·)).nonneg)
    (includeAt_nonneg 1 (h.posSemidef.submatrix (0, ·)).nonneg)
  exact add_nonneg h1 (add_nonneg h2 h2)

def Feasible (W : Op K) : Prop := 0 ≤ W ∧ marginal W ≤ 1

omit [Fintype K] in
theorem feasible_zero : Feasible (0 : Op K) := by
  have h : marginal (0 : Op K) = 0 := by ext; simp [marginal_apply]
  exact ⟨le_rfl, h.trans_le PosSemidef.one.nonneg⟩

theorem Feasible.le_two {W : Op K} (hw : Feasible W) : W ≤ 2 := by
  have h := lift_mono hw.2
  rw [lift_one] at h
  exact (pinch hw.1).trans (by simpa only [two_mul, one_add_one_eq_two] using add_le_add h h)

def eval (Z W : Op K) : ℝ := (Z * W).trace.re / 2

def opt (Z : Op K) : ℝ := sSup (eval Z '' {W | Feasible W})

omit [DecidableEq K] in
theorem eval_mono {Z W Y : Op K} (hz : 0 ≤ Z) (h : W ≤ Y) : eval Z W ≤ eval Z Y := by
  have hh := trace_nonneg hz (sub_nonneg.mpr h)
  rw [mul_sub, trace_sub, Complex.sub_re] at hh
  unfold eval
  linarith

end
end QuantumCDS.Choi
