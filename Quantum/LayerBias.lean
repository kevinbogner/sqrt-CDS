import Quantum.Tests
import Quantum.Dimension

/-!
# A single threshold with large bias

The bias of an integral is the integral of the biases. We discard a short
interval next to one, where the weight can be small. Every remaining
threshold has weight at least the length of the discarded interval.
-/

namespace QuantumCDS.Tests
open MeasureTheory Set

variable {n : ℕ}

private theorem bias_mul (f : Word n → Word n → ℝ) (c : ℝ) :
    bias (fun x y => f x y * c) = bias f * c := by
  have h (x y : Word n) : (if ip x y then -(f x y * c) else f x y * c) =
      (if ip x y then -f x y else f x y) * c := by
    split <;> simp
  simp only [bias, mean, h, div_mul_eq_mul_div, Finset.sum_mul]

private theorem bias_integral (f : Word n → Word n → ℝ → ℝ)
    (hf : ∀ x y, IntegrableOn (f x y) (Ioo 0 1)) :
    IntegrableOn (fun t => bias fun x y => f x y t) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, bias fun x y => f x y t) =
      bias (fun x y => ∫ t in Ioo (0 : ℝ) 1, f x y t) := by
  let a := fun x y t => if ip x y then -f x y t else f x y t
  have ha (x y : Word n) : IntegrableOn (a x y) (Ioo 0 1) := by
    by_cases h : ip x y = true
    · simp only [a, h, ↓reduceIte]
      exact (hf x y).neg
    · simpa [a, h] using hf x y
  have hr (x : Word n) : IntegrableOn (fun t => ∑ y, a x y t) (Ioo 0 1) :=
    integrable_finsetSum _ fun y _ => ha x y
  refine ⟨(integrable_finsetSum _ fun x _ => hr x).div_const _, ?_⟩
  unfold bias mean
  rw [integral_div, integral_finsetSum _ (fun x _ => hr x)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => ha x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ip x y = true <;> simp [a, h, integral_neg]

private theorem small_integral {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (b : ℝ → ℝ) (hi : IntegrableOn b (Ioo 0 1))
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |b t| ≤ 1)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, |b t * (1 - t^2)| < δ^2) :
    |∫ t in Ioo (0 : ℝ) 1, b t| ≤ 2 * δ := by
  have h₀ : 0 ≤ 1 - δ := by linarith
  have h₁ : 1 - δ < 1 := by linarith
  have left (t : ℝ) (ht : t ∈ Ioc 0 (1 - δ)) : ‖b t‖ ≤ δ := by
    have ht' := Ioc_subset_Ioo_right h₁ ht
    have hw : δ ≤ 1 - t^2 := by nlinarith [ht.1, ht.2, ht'.2]
    have h := hs t ht'
    rw [abs_mul, abs_of_pos (hd.trans_le hw), sq δ] at h
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans h.le) hd
  have right (t : ℝ) (ht : t ∈ Ioo (1 - δ) 1) : ‖b t‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact hb t (Ioo_subset_Ioo_left h₀ ht)
  have hl := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top left
  have hr := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top right
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le h₀] at hl
  rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le h₁.le] at hr
  have dis : Disjoint (Ioc 0 (1 - δ)) (Ioo (1 - δ) 1) :=
    Set.disjoint_left.mpr fun _ l r => (not_lt.mpr l.2) r.1
  rw [← Ioc_union_Ioo_eq_Ioo h₀ h₁, setIntegral_union dis measurableSet_Ioo
    (hi.mono_set (Ioc_subset_Ioo_right h₁)) (hi.mono_set (Ioo_subset_Ioo_left h₀))]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hl, hr, sq_nonneg δ]

/-- A fixed bias in bits gives a fixed bias at one weighted threshold. -/
theorem extract (g : ℝ) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (I : Word n → Word n → ℝ) (f : Word n → Word n → ℝ → ℝ),
      (∀ x y, IntegrableOn (f x y) (Ioo 0 1)) →
      (∀ x y, ∀ t ∈ Ioo (0 : ℝ) 1, |f x y t| ≤ 1) →
      (∀ x y, Real.log 2 * I x y = ∫ t in Ioo (0 : ℝ) 1, f x y t) →
      g ≤ |bias I| →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ε ≤ |bias (fun x y => f x y t * (1 - t^2))| := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := min (1 / 2) (g * Real.log 2 / 4)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ^2, by positivity, ?_⟩
  intro n I f hi hb hI hgap
  obtain ⟨hint, heq⟩ := bias_integral f hi
  have hunit (t : ℝ) (ht : t ∈ Ioo 0 1) : |bias fun x y => f x y t| ≤ 1 := by
    have h := bias_lipschitz (f := fun x y => f x y t) (g := fun _ _ => 0) (t := 1)
      (fun x y => by simpa using hb x y t ht)
    have hz : bias (n := n) (fun _ _ => 0) = 0 := by simp [bias, mean]
    rwa [hz, sub_zero] at h
  by_contra! hsmall
  have h := small_integral hd (min_le_left _ _) _ hint hunit (fun t ht => by
    rw [← bias_mul]
    exact hsmall t ht.1 ht.2)
  have hmul (x y : Word n) : (∫ t in Ioo (0 : ℝ) 1, f x y t) = I x y * Real.log 2 := by
    rw [← hI, mul_comm]
  simp only [heq, hmul, bias_mul, abs_mul, abs_of_pos hlog] at h
  have hd' : δ ≤ g * Real.log 2 / 4 := min_le_right _ _
  linarith only [h, hd, hd', mul_le_mul_of_nonneg_right hgap hlog.le]

end QuantumCDS.Tests
