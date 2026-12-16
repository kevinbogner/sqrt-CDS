import Quantum.EstimateBounds
import Quantum.Blocks

/-! # The horizontal rank of a realization of the entropy estimator -/
namespace QuantumCDS
open Real Matrix Finset
open scoped Kronecker
noncomputable section

variable {A B K : Type} {n m r : ℕ}

lemma HasRank.sum {M : K → Table n A B} [Fintype K] {s : K → ℕ}
    (h : ∀ k, HasRank (M k) (s k)) :
    HasRank (fun x y => ∑ k, M k x y) (∑ k, s k) := by
  choose u v huv using h
  apply HasRank.of_factors (I := Σ k, Fin (s k)) (by simp)
    (fun x i j a => u a.1 x i j a.2) (fun y k l a => v a.1 y k l a.2)
  intro x y i j k l
  simp only [Matrix.sum_apply,huv,Fintype.sum_sigma]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
lemma HasRank.conj {M : Table n A B} (hr : HasRank M r) (C : Matrix A A ℂ) (D : Matrix B B ℂ) :
    HasRank (fun x y => (C ⊗ₖ D) * M x y * (C ⊗ₖ D)ᴴ) r := by
  obtain ⟨u,v,h⟩ := hr
  let L (x : Word n) (t : Fin r) : Matrix A A ℂ := fun i j => u x i j t
  let R (y : Word n) (t : Fin r) : Matrix B B ℂ := fun k l => v y k l t
  have he (x y) : M x y = ∑ t, L x t ⊗ₖ R y t := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Matrix.sum_apply]
    exact h x y i j k l
  refine ⟨fun x i j t => (C * L x t * Cᴴ) i j,fun y k l t => (D * R y t * Dᴴ) k l,?_⟩
  intro x y i j k l
  dsimp only
  rw [he,Finset.mul_sum,Finset.sum_mul,conjTranspose_kronecker, Matrix.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  rfl

namespace Estimate

def cost (m r : ℕ) := 1 + ∑ j : Fin m, 2^j.val * r

lemma rank_Z {M : Table n A B} (hr : HasRank M r) (W : Family A B m) :
    HasRank (fun x y => Z W (scale (M x y))) (cost m r) := by
  have h := hr.scale (Fintype.card (A × B) : ℂ)
  have hj (j : Fin m) : HasRank (fun x y => mix W j (scale (M x y))) (2^j.val * r) := by
    have hs := HasRank.sum (fun k => h.conj (W.a j k) (W.b j k))
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
    exact hs.scale _
  have hs := (HasRank.one.scale (m:ℂ)).add ((HasRank.sum hj).scale (-1))
  unfold cost
  convert hs using 1
  funext x y
  simp only [Pi.add_apply,neg_one_smul,sub_eq_add_neg,Z,mix]

lemma log_cost (m r : ℕ) :
    logb 2 (1+(cost m r : ℝ)) ≤ 1 + m + logb 2 (1+(r:ℝ)) := by
  have hg : (∑ j : Fin m, (2:ℝ)^j.val) + 1 = 2^m := by
    rw [Fin.sum_univ_eq_sum_range]
    have := geom_sum_mul (2:ℝ) m
    linarith
  have hx : logb 2 (2 * 2^m * (1+(r:ℝ))) = 1 + m + logb 2 (1+(r:ℝ)) := by
    rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_pow,logb_self_eq_one (by norm_num),mul_one]
  rw [← hx]
  apply logb_le_logb_of_le (by norm_num) (by positivity)
  unfold cost
  push_cast
  rw [← sum_mul]
  nlinarith [show 1 ≤ (2:ℝ)^m from one_le_pow₀ (by norm_num),
    Nat.cast_nonneg (α := ℝ) r, mul_nonneg (show (0:ℝ) ≤ 2^m by positivity)
      (Nat.cast_nonneg (α := ℝ) r)]

end Estimate
end
end QuantumCDS
