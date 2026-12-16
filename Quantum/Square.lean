import Quantum.Products

/-! # Squaring a table and regrouping the tensor factors by party -/
namespace QuantumCDS
open Matrix Real Finset
open scoped Kronecker
noncomputable section

variable {n r : ℕ} {A B : Type}

def squared (M : Table n A B) : Table n (A × A) (B × B) :=
  fun x y => reindex (Equiv.prodProdProdComm A B A B) (Equiv.prodProdProdComm A B A B)
    (M x y ⊗ₖ M x y)

lemma HasRank.square {M : Table n A B} (hr : HasRank M r) :
    HasRank (squared M) (r^2) := by
  obtain ⟨u,v,h⟩ := hr
  apply HasRank.of_factors (I := Fin r × Fin r) (by simp [pow_two])
    (fun x i j a => u x i.1 j.1 a.1 * u x i.2 j.2 a.2)
    (fun y k l a => v y k.1 l.1 a.1 * v y k.2 l.2 a.2)
  intro x y i j k l
  change M x y (i.1,k.1) (j.1,l.1) * M x y (i.2,k.2) (j.2,l.2) = _
  rw [h,h,Fintype.sum_prod_type,sum_mul]
  exact sum_congr rfl fun a _ => by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {c b : ℝ} {M : Table n A B}

lemma squared_deficit (hm : Prepared M c b) (x y : Word n) :
    deficit (squared M x y) = 2*deficit (M x y) := by
  rw [squared, (hm.1 x y).1.frame.square.density.deficit_relabel, (hm.1 x y).1.deficit_square]

lemma prepared_squared (hc : 1 ≤ c) (hb : 1 ≤ b) (hm : Prepared M c b) :
    Prepared (squared M) (6*c) b := by
  constructor
  · intro x y
    obtain ⟨hd,hs⟩ := hm.1 x y
    have hg := hd.frame.square.density
    have hcb : 0 ≤ c*b := mul_nonneg (by linarith) (by linarith)
    exact ⟨hg.relabel _,((hs.square hd).mono hg (by linarith : 2*(c*b) ≤ 6*c*b)).relabel hg _⟩
  intro ξ hξ hξ'
  obtain ⟨R,r,hr,hl,he⟩ := hm.2 (ξ/4) (by positivity) (by linarith)
  refine ⟨squared R,r^2,hr.square,?_,?_⟩
  · have H : logb 2 (1/(ξ/4)) = 2 + logb 2 (1/ξ) := by
      rw [show 1/(ξ/4) = 2^2 * (1/ξ) by ring,logb_mul (by positivity) (by positivity),
        logb_pow,logb_self_eq_one (by norm_num)]
      norm_num
    rw [H] at hl
    have hg := logb_nonneg (by norm_num : (1:ℝ) < 2)
      ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
    calc
      _ ≤ logb 2 ((1+(r:ℝ))^2) := logb_le_logb_of_le (by norm_num) (by positivity)
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r])
      _ ≤ _ := by
        rw [logb_pow]
        push_cast
        linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ c),
          mul_nonneg (by linarith : 0 ≤ c) hg]
  · intro x y
    change nuclear (reindex (Equiv.prodProdProdComm A B A B) (Equiv.prodProdProdComm A B A B)
      (M x y ⊗ₖ M x y - R x y ⊗ₖ R x y)) ≤ ξ
    rw [nuclear_reindex]
    exact (hm.1 x y).1.square_error hξ' (he x y)

end
end QuantumCDS
