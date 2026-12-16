import Quantum.CycleDefs

/-!
# Positivity on a single edge

Each off-diagonal qubit block sits between two diagonal blocks whose
sum is the marginal. A congruence puts those blocks at the endpoints
of an edge and multiplies the off-diagonal block by a phase.
-/
namespace QuantumCDS.Uniform.Edge
noncomputable section
open Matrix Choi Filter Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]

def leg [DecidableEq J] [DecidableEq K] (i : J) : Matrix (J × K) K ℂ :=
  fun x k => if x.1 = i ∧ x.2 = k then 1 else 0

def put [DecidableEq J] (i j : J) (P : Mat K) : Mat (J × K) :=
  fun x y => if x.1 = i then if y.1 = j then P x.2 y.2 else 0 else 0

omit [Fintype J] in
lemma put_eq [DecidableEq J] [DecidableEq K] (i j : J) (P : Mat K) :
    put i j P = leg (K := K) i * P * (leg (K := K) j)ᴴ := by
  ext x y
  by_cases hx : x.1 = i <;> by_cases hy : y.1 = j <;>
    simp [put, leg, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hy]

lemma put_nonneg [DecidableEq J] (i : J) {P : Mat K} (hp : 0 ≤ P) : 0 ≤ put i i P := by
  classical
  rw [put_eq]
  exact (hp.posSemidef.mul_mul_conjTranspose_same _).nonneg

lemma extract [DecidableEq J] [DecidableEq K] (a b : J) (P : Mat (J × K)) (x y : K) :
    ((leg (K := K) a)ᴴ * P * leg (K := K) b) x y = P (a,x) (b,y) := by
  simp [leg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, ite_and, apply_ite (starRingEnd ℂ)]

lemma gram [DecidableEq J] (i j : J) (z : ℂ) (hz : ‖z‖ = 1)
    {P : Mat K} {T : Mat I} (ht : 0 ≤ T) (G H : Matrix K I ℂ)
    (hg : G * T * Gᴴ ≤ P) (hh : H * T * Hᴴ ≤ P) :
    0 ≤ put i i P + put j j P + (z • put i j (G*T*Hᴴ) + star z • put j i (H*T*Gᴴ)) := by
  classical
  let A : Matrix (J × K) I ℂ := leg (K := K) i * G
  let B : Matrix (J × K) I ℂ := leg (K := K) j * H
  have hc : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he : (z • A + B) * T * (z • A + B)ᴴ =
      put i i (G*T*Gᴴ) + put j j (H*T*Hᴴ) +
        (z • put i j (G*T*Hᴴ) + star z • put j i (H*T*Gᴴ)) := by
    simp only [A, B, put_eq, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, show star z * z = 1 by rw [mul_comm, hc],
      one_smul, Matrix.mul_assoc]
    abel
  have ha := (ht.posSemidef.mul_mul_conjTranspose_same (z • A + B)).nonneg
  rw [he] at ha
  have hm (r : J) (L : Matrix K I ℂ) (h : L*T*Lᴴ ≤ P) : put r r (L*T*Lᴴ) ≤ put r r P := by
    rw [← sub_nonneg, put_eq, put_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same _).nonneg
  exact ha.trans (add_le_add_left (add_le_add (hm i G hg) (hm j H hh)) _)

omit [Fintype K] in
lemma block_le {Z : Op K} (hz : 0 ≤ Z) (a : Q) : block Z a a ≤ marginal Z := by
  fin_cases a
  · exact le_add_of_nonneg_right (hz.posSemidef.submatrix (1, ·)).nonneg
  · exact le_add_of_nonneg_left (hz.posSemidef.submatrix (0, ·)).nonneg

lemma single [DecidableEq J] (i j : J) (z : ℂ) (hz : ‖z‖ = 1)
    {Z : Op K} (hZ : 0 ≤ Z) (s : Symbol) :
    0 ≤ put i i (marginal Z) + put j j (marginal Z) +
      (z • put i j (piece Z s) + star z • put j i (piece Z (flip s))) := by
  classical
  rcases s with _ | ⟨a,b⟩
  · simpa [piece, flip] using gram i j z hz (marginal_nonneg hZ) 1 1
      (P := marginal Z) (by simp) (by simp)
  have he (r t : Q) : (leg (K := K) r)ᴴ * Z * ((leg (K := K) t)ᴴ)ᴴ = block Z r t := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.ext (extract r t Z)
  simpa only [he, piece, flip, Option.map, Prod.swap] using
    gram i j z hz hZ (leg (K := K) a)ᴴ (leg (K := K) b)ᴴ (P := marginal Z)
      (by rw [he]; exact block_le hZ a) (by rw [he]; exact block_le hZ b)

end
end QuantumCDS.Uniform.Edge
