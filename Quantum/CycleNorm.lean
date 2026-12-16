import Quantum.CycleEdges
import Quantum.EstimateBounds

/-!
# Amplification on a qubit

The sum of the absolute values of the matrix coefficients of a local
map bounds its amplification in trace norm on every ancillary space.
-/
namespace QuantumCDS.Uniform.Edge
noncomputable section
open Matrix Choi Filter Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
variable [DecidableEq K] [DecidableEq I] [DecidableEq J]

lemma leg_norm (i : J) : ‖leg (K := K) i‖ ≤ 1 := by
  have he : (leg (K := K) i)ᴴ * leg (K := K) i = 1 := by
    ext x y
    simpa [Matrix.one_apply] using extract i i (1 : Mat (J × K)) x y
  have ha : ‖(leg (K := K) i)ᴴ * leg (K := K) i‖ ≤ 1 := by
    rw [he]
    simpa [Loss.D] using (Loss.D_norm (s := fun _ : K => 1) (by simp))
  rw [l2_opNorm_conjTranspose_mul_self] at ha
  nlinarith

lemma contract {A B : Matrix J I ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (Z : Mat I) :
    nuclear (A * Z * Bᴴ) ≤ nuclear Z := by
  rw [← Loss.polar_nuclear, ← Matrix.mul_assoc, trace_mul_comm _ Bᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply re_trace_mul_le_nuclear
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ha)
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Loss.polar_norm _))
  rwa [l2_opNorm_conjTranspose]

lemma block_nuclear (i j : J) (a b : Q) (Z : Op K) :
    nuclear (put i j (block Z a b)) ≤ nuclear Z := by
  have he : (leg (K := K) a)ᴴ * Z * ((leg (K := K) b)ᴴ)ᴴ = block Z a b := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.ext (extract a b Z)
  rw [put_eq, ← he]
  exact (contract (leg_norm _) (leg_norm _) _).trans (contract
    (by rw [l2_opNorm_conjTranspose]; exact leg_norm _)
    (by rw [l2_opNorm_conjTranspose]; exact leg_norm _) _)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def weight (p : QubitPair) (s : Bool) : ℝ :=
  ∑ r : p.J × p.J × Q × Q, ‖p.coeff s r.1 r.2.1 r.2.2.1 r.2.2.2‖

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
lemma apply_eq (p : QubitPair) (s : Bool) (Z : Mat ((Q × A) × B)) :
    reindex (Equiv.prodAssoc p.J A B) (Equiv.prodAssoc p.J A B) (p.apply s Z) =
      ∑ r : p.J × p.J × Q × Q, p.coeff s r.1 r.2.1 r.2.2.1 r.2.2.2 •
        put r.1 r.2.1 (block (blocks Z) r.2.2.1 r.2.2.2) := by
  ext ⟨i,x,y⟩ ⟨j,u,v⟩
  simp [Matrix.sum_apply, Fintype.sum_prod_type, put, block, blocks,
    QubitPair.apply, reindex_apply]

lemma amplification (p : QubitPair) (s : Bool) (Z : Mat ((Q × A) × B)) :
    nuclear (p.apply s Z) ≤ weight p s * nuclear Z := by
  rw [← nuclear_reindex (Equiv.prodAssoc p.J A B), apply_eq, weight, sum_mul]
  refine (Estimate.nuclear_sum_le ..).trans (sum_le_sum fun r _ => ?_)
  rw [nuclear_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (block_nuclear ..).trans_eq (nuclear_reindex (Equiv.prodAssoc Q A B) Z)

end
end QuantumCDS.Uniform.Edge
