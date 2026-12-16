import Quantum.Walsh
import Quantum.LossTensor
import Quantum.EstimateBounds

/-! # Tensor products of independent input blocks -/
namespace QuantumCDS.Geometry
open Matrix Finset Real
open scoped Kronecker
noncomputable section

variable {n t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def sectionWord (x : Word (t*n)) (s : Fin t) : Word n :=
  fun i => x (finProdFinEquiv (s,i))

lemma walsh_split (x y : Word (t*n)) :
    walsh x y = ∏ s : Fin t, walsh (sectionWord x s) (sectionWord y s) := by
  simp only [walsh_product]
  rw [← Fintype.prod_prod_type' (fun s i =>
    if sectionWord x s i && sectionWord y s i then (-1:ℝ) else 1)]
  exact (finProdFinEquiv.prod_comp (fun i => if x i && y i then (-1:ℝ) else 1)).symm

def tensor (L : Fin t → Matrix I I ℂ) : Matrix (Fin t → I) (Fin t → I) ℂ :=
  fun x y => ∏ i, L i (x i) (y i)

lemma tensor_loss (L : Fin t → Matrix I I ℂ) :
    loss (tensor L) = ∏ s, loss (L s) := by
  induction t with
  | zero =>
    have he : tensor L = 1 := by
      ext i j
      simp [tensor,Matrix.one_apply,Subsingleton.elim i j]
    rw [he,loss_one]
    simp
  | succ t ih =>
    let e : I × (Fin t → I) ≃ (Fin (t+1) → I) := Fin.consEquiv (fun _ => I)
    have he : tensor L =
        reindex e e (L 0 ⊗ₖ tensor (fun i => L i.succ)) := by
      ext i j
      rw [tensor]
      change (∏ k : Fin (t+1), L k (i k) (j k)) = _
      rw [Fin.prod_univ_succ]
      rfl
    rw [he, loss_reindex,loss_kronecker,ih, Fin.prod_univ_succ]

omit [Fintype I] in
lemma tensor_one (f : Fin t → ℂ) :
    tensor (fun i => f i • (1 : Matrix I I ℂ)) = (∏ i, f i) • 1 := by
  ext i j
  simp only [tensor,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]
  apply congrArg ((∏ k, f k) * ·)
  by_cases h : i = j
  · subst j; rw [Matrix.one_apply_eq]; exact prod_eq_one fun k _ => Matrix.one_apply_eq _
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact prod_eq_zero (mem_univ k) (Matrix.one_apply_ne hk)

def term (L R : Fin t → Matrix I I ℂ) (S : Finset (Fin t)) :=
  tensor fun i => if i ∈ S then R i else L i

omit [Fintype I] [DecidableEq I] in
lemma tensor_expand (L R : Fin t → Matrix I I ℂ) :
    tensor (fun i => R i + L i) = ∑ S ∈ univ.powerset, term L R S := by
  ext i j
  simp only [Matrix.sum_apply, term,tensor,Matrix.add_apply]
  rw [Finset.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_sdiff (subset_univ S),mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [ite_eq_right (mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk => by rw [ite_eq_left hk]

end
end QuantumCDS.Geometry
