import Lower.Laws

/-! The two conditional input distributions. Every nonzero row or
column has as many ones as zeros. -/
namespace ExplicitCDS
open Finset
noncomputable section

variable {n : ℕ}

def total (b : Bool) (f : Word n → Word n → ℝ) :=
  ∑ x, ∑ y, if ip x y = b then f x y else 0

def size (n : ℕ) (b : Bool) := total b (fun (_ _ : Word n) => 1)

def side (n : ℕ) : ℝ := 2^n

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_sq (n : ℕ) : side n ^ 2 = 4^n := by
  rw [side, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem total_add (f : Word n → Word n → ℝ) :
    total false f + total true f = ∑ x, ∑ y, f x y := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by cases ip x y <;> simp

theorem ip_swap (x y : Word n) : ip x y = ip y x := by simp [ip, Bool.and_comm]

theorem total_swap (b) (f : Word n → Word n → ℝ) :
    total b (fun x y => f y x) = total b f := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ip_swap]

private def flipAt (i : Fin n) (y : Word n) : Word n :=
  fun j => if i = j then !(y j) else y j

private theorem flip_twice (i : Fin n) (y : Word n) : flipAt i (flipAt i y) = y := by
  funext j
  by_cases h : i = j <;> simp [flipAt,h]

private theorem flip_false (x y : Word n) (i : Fin n) (hx : x i = true) (hy : y i = false) :
    ip x (flipAt i y) = !(ip x y) := by
  have he : (univ.filter fun j => x j && flipAt i y j) =
      insert i (univ.filter fun j => x j && y j) := by
    ext j
    by_cases h : i = j
    · subst j; simp [flipAt,hx,hy]
    · simp [flipAt,h,Ne.symm h]
  have hi : i ∉ (univ.filter fun j => x j && y j) := by simp [hy]
  unfold ip
  rw [he, card_insert_of_notMem hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem flip_ip (x y : Word n) (i : Fin n) (hx : x i = true) :
    ip x (flipAt i y) = !(ip x y) := by
  cases h : y i with
  | false => exact flip_false x y i hx h
  | true =>
    have he := flip_false x (flipAt i y) i hx (by simp [flipAt,h])
    rw [flip_twice] at he
    rw [he, Bool.not_not]

private theorem row_total (x : Word n) (c : ℝ) :
    (∑ y, if ip x y = false then c else 0) - (∑ y, if ip x y = true then c else 0) =
      if x = (fun _ => false) then side n * c else 0 := by
  by_cases h : x = (fun _ => false)
  · subst x
    simp [ip, side, Word]
  simp only [h, ↓reduceIte, sub_eq_zero]
  obtain ⟨i,hi⟩ : ∃ i, x i = true := by
    by_contra! h'
    exact h (funext fun i => Bool.eq_false_iff.mpr (h' i))
  let σ : Equiv.Perm (Word n) := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
  rw [← Equiv.sum_comp σ (fun y => if ip x y = false then c else 0)]
  refine sum_congr rfl fun y _ => ?_
  change (if ip x (flipAt i y) = false then c else 0) = _
  rw [flip_ip _ _ _ hi]
  simp

theorem total_left (f : Word n → ℝ) :
    total false (fun x _ => f x) - total true (fun x _ => f x) =
      side n * f (fun _ => false) := by
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [row_total]
  simp

theorem size_gap (n : ℕ) : size n false - size n true = side n := by
  simpa [size] using total_left (fun _ : Word n => (1:ℝ))

theorem size_sum (n : ℕ) : size n false + size n true = 4^n := by
  unfold size
  rw [total_add, ← side_sq]
  simp [side, Word, sq]

theorem size_pos (hn : 1 ≤ n) (b : Bool) : 0 < size n b := by
  have hl : 1 < side n := one_lt_pow₀ (by norm_num) (by omega)
  have he := size_sum n
  rw [← side_sq] at he
  cases b <;> nlinarith [size_gap n]

theorem mean_eq (b) (f : Word n → Word n → ℝ) : classMean b f = total b f / size n b := by
  have he : ((univ.filter fun z : Word n × Word n => ip z.1 z.2 = b).card : ℝ) =
      size n b := by
    rw [← sum_boole, Fintype.sum_prod_type]
    rfl
  dsimp only [classMean]
  rw [he, sum_filter, Fintype.sum_prod_type]
  rfl

theorem size_mean (hn : 1 ≤ n) (b) (f : Word n → Word n → ℝ) :
    size n b * classMean b f = total b f := by
  rw [mean_eq, mul_div_cancel₀ _ (size_pos hn b).ne']

end
end ExplicitCDS
