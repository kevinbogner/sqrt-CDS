import Lower.Interfaces

/-! Elementary operations on finite probability laws. -/
namespace ExplicitCDS.Law
open Finset
noncomputable section

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

def avg (μ : Law I) (f : I → ℝ) : ℝ := ∑ i, μ.mass i * f i

@[simp] theorem avg_const (μ : Law I) (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_mono (μ : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)

theorem avg_congr (μ : Law I) {f g : I → ℝ} (h : ∀ i, f i = g i) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext h)

theorem avg_add (μ : Law I) (f g : I → ℝ) :
    μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (μ : Law I) (f g : I → ℝ) :
    μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (μ : Law I) (f : I → ℝ) (c : ℝ) :
    μ.avg (fun i => f i * c) = μ.avg f * c := by
  simp only [avg, ← mul_assoc, sum_mul]

theorem mul_avg (μ : Law I) (f : I → ℝ) (c : ℝ) :
    μ.avg (fun i => c * f i) = c * μ.avg f := by
  simp_rw [mul_comm c, avg_mul]

theorem avg_sum (μ : Law I) (f : I → J → ℝ) :
    μ.avg (fun i => ∑ j, f i j) = ∑ j, μ.avg fun i => f i j := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_comm (μ : Law I) (ν : Law J) (f : I → J → ℝ) :
    μ.avg (fun i => ν.avg (f i)) = ν.avg (fun j => μ.avg fun i => f i j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem exists_le (μ : Law I) (f : I → ℝ) : ∃ i, μ.avg f ≤ f i := by
  have hn : (univ : Finset I).Nonempty := by
    by_contra h
    have := μ.total
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at this
    norm_num at this
  obtain ⟨i, _, hi⟩ := exists_max_image univ f hn
  exact ⟨i, (μ.avg_mono (g:=fun _ => f i) fun j => hi j (mem_univ _)).trans_eq (avg_const _ _)⟩

theorem nonempty (μ : Law I) : Nonempty I :=
  let ⟨i, _⟩ := μ.exists_le fun _ => 0
  ⟨i⟩

theorem mass_le_one (μ : Law I) (i : I) : μ.mass i ≤ 1 :=
  (single_le_sum (f:=μ.mass) (fun j _ => μ.nonneg j) (mem_univ i)).trans_eq μ.total

def point : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

def coin (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by cases b; exact sub_nonneg.mpr h.2; exact h.1
  total := by simp

def prod (μ : Law I) (ν : Law J) : Law (I × J) where
  mass ij := μ.mass ij.1 * ν.mass ij.2
  nonneg ij := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, ν.total, mul_one, μ.total]

theorem prod_avg (μ : Law I) (ν : Law J) (f : I × J → ℝ) :
    (μ.prod ν).avg f = μ.avg fun i => ν.avg fun j => f (i,j) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

def bind {T : I → Type} [∀ i, Fintype (T i)] (μ : Law I) (ν : ∀ i, Law (T i)) :
    Law (Sigma T) where
  mass z := μ.mass z.1 * (ν z.1).mass z.2
  nonneg z := mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) μ.total
    change (∑ j, μ.mass i * (ν i).mass j) = μ.mass i
    rw [← mul_sum, (ν i).total, mul_one]

theorem bind_avg {T : I → Type} [∀ i, Fintype (T i)] (μ : Law I) (ν : ∀ i, Law (T i))
    (f : Sigma T → ℝ) :
    (μ.bind ν).avg f = μ.avg fun i => (ν i).avg fun j => f ⟨i,j⟩ := by
  simp only [avg, bind, Fintype.sum_sigma, mul_sum, mul_assoc]

variable [DecidableEq X]

/-- Independent samples from a local law at every possible local input. -/
def table (μ : X → Law I) : Law (X → I) where
  mass a := ∏ x, (μ x).mass (a x)
  nonneg a := prod_nonneg fun x _ => (μ x).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun x i => (μ x).mass i)]
    simp [total]

theorem table_avg (μ : X → Law I) (x : X) (f : I → ℝ) :
    (table μ).avg (fun a => f (a x)) = (μ x).avg f := by
  let g (y : X) (i : I) := (μ y).mass i * if x = y then f i else 1
  have he (a : X → I) : (table μ).mass a * f (a x) = ∏ y, g y (a y) := by
    unfold g
    rw [prod_mul_distrib, Fintype.prod_ite_eq x (fun y => f (a y))]
    rfl
  have hs (y : X) : (∑ i, g y i) = if x = y then (μ y).avg f else 1 := by
    by_cases h : x = y
    · simp [g, h, avg]
    · simp [g, h, total]
  change ∑ a, (table μ).mass a * f (a x) = _
  simp_rw [he]
  rw [← Fintype.prod_sum g]
  simp_rw [hs]
  exact Fintype.prod_ite_eq x (fun y => (μ y).avg f)

end
end ExplicitCDS.Law
