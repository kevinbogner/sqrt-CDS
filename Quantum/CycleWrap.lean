import Quantum.CycleTrace
import Quantum.CycleFourier
import Quantum.PowerApprox

/-!
# Resolvents on a cycle

Since the unperturbed base has identical diagonal blocks, its
normalizing operator acts on each edge by the same two factors.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


variable {n : ℕ}

def repeatOp (n : ℕ) (X : Mat K) : Mat (Fin n × K) :=
  fun i j => if i.1 = j.1 then X i.2 j.2 else 0

theorem repeat_left (X : Mat K) (Y : Mat (Fin n × K)) (i j : Fin n) (a b : K) :
    (repeatOp n X * Y) (i,a) (j,b) = ∑ t, X a t * Y (i,t) (j,b) := by
  simp [repeatOp, Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

theorem repeat_right (X : Mat K) (Y : Mat (Fin n × K)) (i j : Fin n) (a b : K) :
    (Y * repeatOp n X) (i,a) (j,b) = ∑ t, Y (i,a) (j,t) * X t b := by
  simp [repeatOp, Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]

variable [DecidableEq K]

def repeatHom (n : ℕ) : Mat K →⋆ₐ[ℝ] Mat (Fin n × K) where
  toFun := repeatOp n
  map_zero' := by ext i j; simp [repeatOp]
  map_one' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j <;> simp [repeatOp, Matrix.one_apply,h]
  map_mul' X Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [repeat_left]
    by_cases h : i = j <;> simp [repeatOp, Matrix.mul_apply,h]
  map_add' X Y := by
    ext i j
    simp only [repeatOp,Matrix.add_apply]
    split <;> simp
  commutes' r := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one,repeatOp, Matrix.one_apply,h]
  map_star' X := by
    ext i j
    by_cases h : i.1 = j.1 <;> simp [repeatOp,h,Ne.symm]

theorem base_rad (n : ℕ) {Z : Op K} (hz : 0 ≤ Z) {u : ℝ} (hu : 0 < u) :
    rad (base n Z) u = repeatOp n (rad (marginal Z) u) := by
  have hc : Continuous (repeatOp n (K := K)) := by
    apply continuous_matrix
    intro i j
    simp only [repeatOp]
    split <;> fun_prop
  have hh := (marginal_nonneg hz).posSemidef.isHermitian.isSelfAdjoint
  exact ((repeatHom n).map_cfc _ _ (rfun_cont hu).continuousOn hc hh (hh.map _)).symm

variable [NeZero n]

omit [DecidableEq K] [Fintype K] in
theorem backward_eq (w : Fin n → Symbol) {Z : Op K} (hz : 0 ≤ Z) :
    backward w Z = (forward w Z)ᴴ := by
  ext i j
  simp only [backward,forward,conjTranspose_apply,piece_star hz.posSemidef.isHermitian]
  split <;> simp

theorem forward_rad (w : Fin n → Symbol) {Z : Op K} (hz : 0 ≤ Z)
    {u : ℝ} (hu : 0 < u) :
    wrap (base n Z) (forward w Z) u = hop (fun i => chunk Z u (w i)) := by
  rw [wrap,base_rad _ hz hu]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [repeat_right]
  simp only [repeat_left]
  by_cases h : i+1 = j <;> simp [forward,hop,h,chunk,wrap,Matrix.mul_apply]

theorem direction_rad (w : Fin n → Symbol) (z : ℂ) {Z : Op K} (hz : 0 ≤ Z)
    {u : ℝ} (hu : 0 < u) :
    wrap (base n Z) (direction w z Z) u =
      (1/2:ℝ) • sym z (hop (fun i => chunk Z u (w i))) (hop (fun i => chunk Z u (w i)))ᴴ := by
  have hr : (rad (base n Z) u)ᴴ = rad (base n Z) u := by
    rw [base_rad _ hz hu]
    exact (map_star (repeatHom n) _).symm.trans
      (congrArg (repeatHom n (K := K)) (rad_star (marginal_nonneg hz).posSemidef.isHermitian u))
  rw [← forward_rad w hz hu]
  simp only [direction, wrap, sym, backward_eq w hz, conjTranspose_mul,hr,
    Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_add, Matrix.add_mul,Matrix.mul_assoc]

theorem phase_extract (w : Fin n → Symbol) {Z : Op K} (hz : 0 ≤ Z)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*n)) {u : ℝ} (hu : 0 < u) :
    (∑ j ∈ range (2*n), ((ζ^j)^n).re *
      trMoment (base n Z) (direction w (ζ^j) Z) n u) =
      ((1/2:ℝ)^n * (4*n) * n) * (product Z u (List.ofFn w)).trace.re := by
  simp only [trMoment, direction_rad w _ hz hu]
  rw [fourier_trace hζ (NeZero.pos n),hop_trace]
  simp only [product,List.map_ofFn,Function.comp_def, Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,mul_assoc]

end
end QuantumCDS.Uniform
