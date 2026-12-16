import Lower.Cells

/-! Uniform averages within the two input classes. -/
namespace ExplicitCDS
open Finset
noncomputable section

variable {n : ℕ} {b : Bool} {f g : Word n → Word n → ℝ}

theorem mean_mono (h : ∀ x y, ip x y = b → f x y ≤ g x y) :
    classMean b f ≤ classMean b g := by
  dsimp only [classMean]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun z hz => h z.1 z.2 (mem_filter.mp hz).2) (Nat.cast_nonneg _)

theorem mean_congr (h : ∀ x y, f x y = g x y) : classMean b f = classMean b g :=
  congrArg (classMean b) (funext fun x => funext (h x))

theorem mean_add (b) (f g : Word n → Word n → ℝ) :
    classMean b (fun x y => f x y + g x y) = classMean b f + classMean b g := by
  simp only [classMean, sum_add_distrib, add_div]

theorem mean_sub (b) (f g : Word n → Word n → ℝ) :
    classMean b (fun x y => f x y - g x y) = classMean b f - classMean b g := by
  simp only [classMean, sum_sub_distrib, sub_div]

theorem mean_mul (b) (c : ℝ) (f : Word n → Word n → ℝ) :
    classMean b (fun x y => c * f x y) = c * classMean b f := by
  simp only [classMean, ← mul_sum, mul_div_assoc]

theorem mean_const (hn : 1 ≤ n) (b) (c : ℝ) :
    classMean b (fun (_ _ : Word n) => c) = c := by
  have he : c * size n b = total b (fun _ _ : Word n => c) := by
    simp only [size, total, mul_sum, mul_ite, mul_zero, mul_one]
  rw [mean_eq, ← he, mul_div_cancel_right₀ _ (size_pos hn b).ne']

theorem mean_nonneg (b) (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ classMean b f := by
  dsimp only [classMean]
  exact div_nonneg (sum_nonneg (fun z _ => hf _ _)) (Nat.cast_nonneg _)

theorem mean_lower (hn : 1 ≤ n) {c : ℝ} (hf : ∀ x y, ip x y = b → c ≤ f x y) :
    c ≤ classMean b f := (mean_const hn b c).symm.trans_le (mean_mono hf)

theorem mean_upper (hn : 1 ≤ n) {c : ℝ} (hf : ∀ x y, ip x y = b → f x y ≤ c) :
    classMean b f ≤ c := (mean_mono hf).trans_eq (mean_const hn b c)

theorem mean_swap (b) (f : Word n → Word n → ℝ) :
    classMean b (fun x y => f y x) = classMean b f := by
  rw [mean_eq, total_swap, mean_eq]

/-- Passing from either class to the zero class costs only the possible
contribution of the all-zero word. -/
theorem move_left (hn : 1 ≤ n) (b : Bool) (d : Word n → ℝ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) :
    classMean false (fun x _ => d x) ≤ classMean b (fun x _ => d x) + 2/side n := by
  have hs := side_pos n
  cases b with
  | false => exact le_add_of_nonneg_right (by positivity)
  | true =>
    have hsum := size_sum n
    rw [← side_sq] at hsum
    have hw := size_gap n
    have h1 : side n ≤ size n false * (2/side n) := by
      rw [← mul_div_assoc, le_div_iff₀ hs]
      nlinarith
    have hf := mean_nonneg true (f:=fun x _ => d x) (fun x _ => (hd x).1)
    have h2 := mul_nonneg (sub_nonneg.mpr (show size n true ≤ size n false by linarith)) hf
    have h3 := total_left d
    rw [← size_mean hn, ← size_mean hn] at h3
    apply le_of_mul_le_mul_left _ (size_pos hn false)
    linarith [mul_le_of_le_one_right hs.le (hd (fun _ => false)).2]

theorem move_right (hn : 1 ≤ n) (b : Bool) (d : Word n → ℝ)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    classMean false (fun _ y => d y) ≤ classMean b (fun _ y => d y) + 2/side n := by
  have h (c : Bool) : classMean c (fun _ y => d y) = classMean c (fun x _ => d x) :=
    mean_swap c (fun x _ => d x)
  rw [h, h b]
  exact move_left hn b d hd

end
end ExplicitCDS
