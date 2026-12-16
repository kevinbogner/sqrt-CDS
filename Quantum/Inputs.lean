import Quantum.Interfaces

/-!
The two input classes have a size difference of exactly 2^n. The row
calculation follows the classical CDS proof in Lower/Cells.lean. We keep
this correction in both the disclosure and the routing estimates.
-/
namespace QuantumCDS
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

theorem classMean_eq (b) (f : Word n → Word n → ℝ) : classMean b f = total b f / size n b := by
  have he : ((univ.filter fun z : Word n × Word n => ip z.1 z.2 = b).card : ℝ) =
      size n b := by
    rw [← sum_boole, Fintype.sum_prod_type]
    rfl
  dsimp only [classMean]
  rw [he, sum_filter, Fintype.sum_prod_type]
  rfl

theorem size_classMean (hn : 1 ≤ n) (b) (f : Word n → Word n → ℝ) :
    size n b * classMean b f = total b f := by
  rw [classMean_eq, mul_div_cancel₀ _ (size_pos hn b).ne']

theorem size_false (n : ℕ) : size n false = (side n ^ 2 + side n) / 2 := by
  linarith [size_gap n, size_sum n, side_sq n]

theorem size_true (n : ℕ) : size n true = (side n ^ 2 - side n) / 2 := by
  linarith [size_gap n, size_sum n, side_sq n]

theorem bias_eq (f : Word n → Word n → ℝ) :
    bias f = (total false f - total true f) / 4^n := by
  unfold bias mean total
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by cases hxy : ip x y <;> simp [hxy]

/-- On uniform inputs, the all-zero row contributes a correction to
the difference of the two conditional means. -/
theorem bias_eq_classMeans (hn : 1 ≤ n) (f : Word n → Word n → ℝ) :
    bias f = (classMean false f - classMean true f) / 2 +
      (classMean false f + classMean true f) / (2 * side n) := by
  rw [bias_eq, ← size_classMean hn, ← size_classMean hn, size_false, size_true,
    ← side_sq]
  have hs := side_pos n
  field_simp
  ring

theorem bias_of_gap (hn : 1 ≤ n) {g : ℝ} (f : Word n → Word n → ℝ)
    (hf : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1)
    (hg : g ≤ classMean true f - classMean false f) :
    bias f ≤ -g/2 + 1/side n := by
  have hc (b : Bool) : classMean b f ≤ 1 := by
    rw [classMean_eq, div_le_one (size_pos hn b)]
    unfold size total
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases h : ip x y = b
    · simpa only [h, ↓reduceIte] using (hf x y).2
    · simp [h]
  rw [bias_eq_classMeans hn]
  refine add_le_add (by linarith) ?_
  have hs := side_pos n
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add (hc false) (hc true)) hs.le]

/-- On a zero input the sum of the two achievable scores is at most 3/2.
On a one input the designated score is Bob's. -/
theorem designated_le (a b : Word n → Word n → ℝ)
    (h : ∀ x y, a x y + b x y ≤ 3/2) :
    mean (fun x y => if ip x y then b x y else a x y) ≤
      3/4 * (1+1/side n) - bias b := by
  apply le_sub_iff_add_le.mpr
  unfold bias mean
  rw [← add_div, ← sum_add_distrib]
  calc
    _ ≤ (3/2 * size n false) / 4^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold size total
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun y _ => ?_
      cases hxy : ip x y <;> simp [hxy, h x y]
    _ = _ := by
      rw [size_false, ← side_sq]
      have hs := side_pos n
      field_simp
      ring

end
end QuantumCDS
