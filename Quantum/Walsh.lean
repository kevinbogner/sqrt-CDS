import Quantum.Operator

/-! # The translation action on pairs of inputs -/
namespace QuantumCDS
noncomputable section
open Finset
open scoped BigOperators

abbrev Cells (n : ℕ) := Word n × Word n
variable {n : ℕ}

def shift (x y : Word n) : Word n := fun i => x i ^^ y i

lemma shift_shift (x y : Word n) : shift x (shift x y) = y := by
  funext i
  simp [shift]

lemma walsh_product (x y : Word n) :
    walsh x y = ∏ i, if x i && y i then (-1 : ℝ) else 1 := by
  rw [← prod_filter, prod_const]
  unfold walsh ip
  generalize (univ.filter fun i => x i && y i).card = k
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [Nat.odd_iff.mp h]

lemma walsh_shift (x y u v : Word n) :
    walsh (shift x u) (shift y v) =
      walsh x y * (walsh x v * walsh u y * walsh u v) := by
  simp only [walsh_product, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    simp only [shift]
    by_cases hx : x i <;> by_cases hu : u i <;> by_cases hy : y i <;> by_cases hv : v i <;> simp_all

def localSign (u v y : Word n) := ip u y ^^ ip u v

lemma walsh_sign (x y u v : Word n) :
    (if ip x v = localSign u v y then (1:ℝ) else -1) =
    walsh x y * walsh (shift x u) (shift y v) := by
  rw [walsh_shift]
  unfold walsh localSign
  cases ip x v <;> cases ip u y <;> cases ip u v <;> cases ip x y <;> norm_num

lemma cells_card (n : ℕ) : Fintype.card (Cells n) = 4^n := by
  simp [Cells,Word,← mul_pow]

lemma mean_expect (f : Word n → Word n → ℝ) :
    mean f = 𝔼 s : Cells n, f s.1 s.2 := by
  rw [Fintype.expect_eq_sum_div_card, cells_card, Fintype.sum_prod_type, mean]
  norm_num

lemma shift_mean (x y : Word n) (f : Word n → Word n → ℝ) :
    (𝔼 u : Cells n, f (shift x u.1) (shift y u.2)) = mean f := by
  let e : Cells n ≃ Cells n :=
    ⟨fun z => (shift x z.1,shift y z.2), fun z => (shift x z.1,shift y z.2),
      fun z => by simp [shift_shift], fun z => by simp [shift_shift]⟩
  rw [mean_expect, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact congrArg (· / (Fintype.card (Cells n) : ℝ)) (e.sum_comp fun s => f s.1 s.2)

def test (f : Word n → Word n → ℝ) (z u : Cells n) : ℝ :=
  if ip z.1 u.2 = localSign u.1 u.2 z.2 then f (shift z.1 u.1) (shift z.2 u.2) else 0

lemma test_mean (f : Word n → Word n → ℝ) (x y : Word n) :
    (𝔼 u, test f (x,y) u) = mean f / 2 + bias f / 2 * walsh x y := by
  have he (u : Cells n) : test f (x,y) u = (1/2) * f (shift x u.1) (shift y u.2) +
      (walsh x y/2) * (walsh (shift x u.1) (shift y u.2) * f (shift x u.1) (shift y u.2)) := by
    rw [show ∀ a b t : ℝ, a/2 * (b*t) = (a*b)/2*t by intros; ring,
      ← walsh_sign]
    unfold test
    dsimp
    split <;> ring
  have h : bias f = mean fun x y => walsh x y * f x y := by
    unfold bias
    congr 1
    funext a b
    unfold walsh
    split <;> ring
  simp_rw [he]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, shift_mean,
    shift_mean x y (fun a b => walsh a b * f a b), ← h]
  ring

end
end QuantumCDS
