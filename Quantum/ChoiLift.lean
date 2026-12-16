import Quantum.ChoiBasic

/-!
# Partial trace and its adjoint

Tensoring by the qubit identity is a unital star homomorphism, so it
commutes with real continuous functional calculus. Its adjoint in the
trace pairing is the marginal.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {K : Type}

theorem marginal_sub (X Y : Op K) : marginal (X-Y) = marginal X - marginal Y := by
  ext i j
  simp only [marginal_apply, Matrix.sub_apply, sum_sub_distrib]

theorem marginal_sum {I : Type} [Fintype I] (X : I → Op K) :
    marginal (∑ i, X i) = ∑ i, marginal (X i) := by
  ext i j
  simp only [marginal_apply, Matrix.sum_apply]
  rw [sum_comm]

theorem marginal_lift (A : Matrix K K ℂ) : marginal (lift A) = A+A := by
  rw [lift, marginal_add, marginal_includeAt, marginal_includeAt]

theorem marginal_star (X : Op K) : marginal Xᴴ = (marginal X)ᴴ := by
  ext i j
  simp only [marginal_apply, conjTranspose_apply, star_sum]

theorem lift_star (A : Matrix K K ℂ) : lift Aᴴ = (lift A)ᴴ := by
  ext i j
  simp only [lift_apply, conjTranspose_apply]
  by_cases h : i.1 = j.1 <;> simp [h,eq_comm]

variable [Fintype K]

theorem trace_marginal (X : Op K) : (marginal X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, marginal_apply]
  rw [sum_comm]

theorem trace_lift (A : Matrix K K ℂ) : (lift A).trace = A.trace + A.trace := by
  rw [← trace_marginal, marginal_lift, trace_add]

theorem lift_mul_apply (A : Matrix K K ℂ) (X : Op K) (s t : Q) (i j : K) :
    (lift A * X) (s,i) (t,j) = ∑ k, A i k * X (s,k) (t,j) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lift_apply]

theorem mul_lift_apply (X : Op K) (A : Matrix K K ℂ) (s t : Q) (i j : K) :
    (X * lift A) (s,i) (t,j) = ∑ k, X (s,i) (t,k) * A k j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lift_apply]

theorem lift_mul (A B : Matrix K K ℂ) : lift (A*B) = lift A * lift B := by
  ext ⟨s,i⟩ ⟨t,j⟩
  rw [lift_mul_apply, lift_apply, Matrix.mul_apply]
  by_cases h : s = t <;> simp [lift_apply,h]

theorem marginal_lift_mul (A : Matrix K K ℂ) (X : Op K) :
    marginal (lift A * X) = A * marginal X := by
  ext i j
  rw [marginal_apply, Matrix.mul_apply]
  simp only [lift_mul_apply, marginal_apply, Finset.mul_sum]
  rw [sum_comm]

theorem marginal_mul_lift (X : Op K) (A : Matrix K K ℂ) :
    marginal (X * lift A) = marginal X * A := by
  ext i j
  rw [marginal_apply, Matrix.mul_apply]
  simp only [mul_lift_apply, marginal_apply, Finset.sum_mul]
  rw [sum_comm]

theorem trace_lift_mul (A : Matrix K K ℂ) (X : Op K) :
    (lift A * X).trace = (A * marginal X).trace := by
  rw [← trace_marginal, marginal_lift_mul]

variable [DecidableEq K]

def liftHom : Matrix K K ℂ →⋆ₐ[ℝ] Op K where
  toFun := lift
  map_zero' := by ext i j; simp [lift_apply]
  map_one' := lift_one
  map_mul' := lift_mul
  map_add' A B := by
    ext i j
    simp only [lift_apply, Matrix.add_apply]
    split <;> simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change lift (r • (1 : Matrix K K ℂ)) = _
    conv_rhs => rw [← lift_one]
    ext i j
    simp only [lift_apply, Matrix.smul_apply]
    split <;> simp
  map_star' := lift_star

theorem lift_cfc {f : ℝ → ℝ} (hf : Continuous f) {A : Matrix K K ℂ}
    (ha : IsSelfAdjoint A) : lift (cfc f A) = cfc f (lift A) := by
  have hc : Continuous (lift (K := K)) := by
    apply continuous_matrix
    intro i j
    simp only [lift_apply]
    split <;> fun_prop
  exact liftHom.map_cfc f A hf.continuousOn hc ha (ha.map _)

end
end QuantumCDS.Choi
