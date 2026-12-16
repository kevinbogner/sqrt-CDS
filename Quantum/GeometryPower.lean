import Quantum.GeometryObstruction

/-!
# Compressing an expansion in the numerical error to two rows

In the first row retain words with at most one error factor in nineteen.
The cost of summing them is proportional to the width of the layout.
The complementary row has exponentially small relative squared norm.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry
open Finset Filter
open scoped BigOperators Classical
noncomputable section

namespace Power

variable {X J : Type} [Fintype X]

private lemma energy_close {Y Z : X → ℂ}
    (h : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y) :
    energy Z ≤ 2 * energy Y := by
  have he : energy Z ≤ 3/2 * energy Y + 3 * energy (Y-Z) := by
    simp only [energy, mul_sum, ← sum_add_distrib, Pi.sub_apply]
    apply sum_le_sum
    intro x _
    have ht : ‖Z x‖ ≤ ‖Y x‖ + ‖Y x - Z x‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (Y x) (Y x - Z x)
    nlinarith [sq_nonneg (‖Y x‖ - 2*‖Y x - Z x‖), norm_nonneg (Z x)]
  linarith only [he, h, energy_nonneg Y]

private lemma energy_sum (s : Finset J) (T : J → X → ℂ)
    {v : ℝ} (h : ∀ i ∈ s, energy (T i) ≤ v) :
    energy (fun x => ∑ i ∈ s, T i x) ≤ (s.card : ℝ)^2 * v := by
  calc
    _ ≤ ∑ x, (s.card:ℝ) * ∑ i ∈ s, ‖T i x‖^2 := by
      apply sum_le_sum
      intro x _
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖T i x‖)
    _ = s.card * ∑ i ∈ s, energy (T i) := by rw [← mul_sum, sum_comm]; rfl
    _ ≤ _ := by
      rw [sq, mul_assoc]
      have hh := sum_le_card_nsmul s (fun i => energy (T i)) v h
      rw [nsmul_eq_mul] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)

variable {n : ℕ}

private def mark (i : Bool) : ℝ := if i then 1 else 0
private def count (f : Fin n → Bool) := ∑ j, mark (f j)
private def keep (n : ℕ) := univ.filter (fun f : Fin n → Bool => 19 * count f ≤ n)
private def part (Y Z : X → ℂ) (i : Bool) := if i then Y-Z else Z
private def word (Y Z : X → ℂ) (f : Fin n → Bool) := tpi fun j => part Y Z (f j)
private def first (Y Z : X → ℂ) (n : ℕ) (x : Fin n → X) := ∑ f ∈ keep n, word Y Z f x

omit [Fintype X] in
private lemma residue (Y Z : X → ℂ) (n : ℕ) :
    tpow Y n - first Y Z n = fun x => ∑ f ∈ (keep n)ᶜ, word Y Z f x := by
  funext x
  rw [Pi.sub_apply, sub_eq_iff_eq_add, first, sum_compl_add_sum]
  have h := Fintype.prod_sum (fun j : Fin n => fun i : Bool => part Y Z i (x j))
  simp only [Fintype.sum_bool, part, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply,
    sub_add_cancel] at h
  exact h

private lemma word_energy {Y Z : X → ℂ} (h : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y)
    (f : Fin n → Bool) :
    energy (word Y Z f) ≤ (2:ℝ)^((n:ℝ)-65*count f) * energy (tpow Y n) := by
  have hp (i : Bool) : energy (part Y Z i) ≤ (2:ℝ)^(1-65*mark i) * energy Y := by
    cases i
    · simpa [part, mark] using energy_close h
    · norm_num [part, mark] at h ⊢
      exact h
  have he : ∑ j, (1-65*mark (f j)) = (n:ℝ)-65*count f := by
    simp [count, sum_sub_distrib, ← mul_sum]
  rw [word, energy_pi]
  apply (prod_le_prod₀ (fun _ _ => energy_nonneg _) (fun j _ => hp (f j))).trans_eq
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), he, energy_pow]

private lemma small {Y Z : X → ℂ} (h : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y)
    (n : ℕ) :
    energy (tpow Y n - first Y Z n) ≤ ((2:ℝ)^(-((n:ℝ)/6)))^2 * energy (tpow Y n) := by
  have hh (f : Fin n → Bool) (hf : f ∈ (keep n)ᶜ) :
      energy (word Y Z f) ≤ (2:ℝ)^(-7/3*(n:ℝ)) * energy (tpow Y n) := by
    refine (word_energy h f).trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ht : (n:ℝ) < 19 * count f := by simpa [keep] using hf
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [residue]
  apply (energy_sum _ _ hh).trans
  have hc : ((keep n)ᶜ.card : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    simpa [Fintype.card_fun] using Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (keep n)ᶜ)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    (by positivity)).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  norm_num
  ring

variable {L : Layout Plane X} {Y Z : X → ℂ} {s b k : ℝ}

private lemma price (hY : TP L Y (b+k)) (hZ : TP L Z (b+k/20))
    (hw : Width L.supp s) (hk : 0 ≤ k) (hs : s ≤ k/1000) (n : ℕ) :
    TP (L.pow n) (first Y Z n) ((b+102/1000*k)*n) := by
  have hp (i : Bool) :
      TP L (part Y Z i) (b+k/20+(19/20*k+s)*mark i) := by
    cases i
    · simpa [part, mark] using hZ
    · simp only [part, mark, ↓reduceIte, mul_one]
      exact (hY.sub hZ hw).mono (by rw [max_eq_left (by linarith : b+k/20 ≤ b+k)]; linarith)
  have ht (f : Fin n → Bool) (hf : f ∈ keep n) :
      TP (L.pow n) (word Y Z f) ((b+101/1000*k)*n) := by
    refine (TP.tpi (fun j => hp (f j))).mono ?_
    have hcnt : 19 * count f ≤ n := (mem_filter.mp hf).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    change _ + _ * count f ≤ _
    have hnn : 0 ≤ 19/20*k + s := by linarith [hw.nonneg]
    linarith only [mul_le_mul_of_nonneg_left hcnt hnn,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n),
      mul_nonneg hk (Nat.cast_nonneg (α := ℝ) n)]
  have hw' : Width (L.pow n).supp s := hw.subset (L.supp_pow n)
  refine (TP.sum_finset hw' ht).mono ?_
  have hcard : Real.logb 2 (keep n).card ≤ n := by
    by_cases h : (keep n).card = 0
    · simp [h]
    have hc : ((keep n).card : ℝ) ≤ (2:ℝ)^n := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (keep n))
    apply (Real.logb_le_logb_of_le (by norm_num) (by positivity) hc).trans
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith only [mul_le_mul_of_nonneg_left hcard hw.nonneg,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

theorem no_discount [BlockObstruction] [AddCommGroup X] (H : AddSubgroup X)
    (hb : Binary L) (hy : Y = fun x => ind (x ∈ H)) (hw : Width L.supp s)
    (hY : TP L Y (b+k)) (hZ : TP L Z (b+k/20)) (hk : 0 < k) (hs : s ≤ k/1000)
    (he : energy (Y-Z) ≤ (((2:ℝ)^32)⁻¹)^2 * energy Y)
    {w : ℝ} (hp : b+105/1000*k ≤ w) (ha : Expands L Y H w) : False := by
  apply obstruction hb hy ha (δ := k/3000) (α := 10*k) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 10000] with n hn
  have hn' : 10000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnk : 10000*k ≤ (n:ℝ)*k := mul_le_mul_of_nonneg_right hn' hk.le
  let F := first Y Z n
  let G := tpow Y n - F
  have htp : TP (L.pow n) F ((b+102/1000*k)*n) := price hY hZ hw hk.le hs n
  have hey := energy_ind (many H (Fin n))
  rw [← ind_pow H n hy] at hey
  have hnG : energy G ≤ ((2:ℝ)^(-((n:ℝ)/6)))^2 * energy (tpow Y n) := small he n
  refine ⟨{
    z := fun i => if i then G else F
    a := fun i => if i then (n:ℝ)/6 else -1
    price := ?_
    total := ?_ }, ?_⟩
  · intro i
    cases i
    · apply htp.mono
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith only [hnk, hk, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)]
    · refine ((hY.tpow n).sub htp (hw.subset (L.supp_pow n))).mono ?_
      simp only [↓reduceIte]
      rw [max_eq_left (by nlinarith : (b+102/1000*k)*n ≤ (n:ℝ)*(b+k))]
      linarith only [hs, hk, hnk, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)]
  · intro x
    simp [G]
  · intro i
    cases i
    · have hG : energy G ≤ energy (tpow Y n) := by
        refine hnG.trans (mul_le_of_le_one_left (energy_nonneg _) ?_)
        apply pow_le_one₀ (by positivity)
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; positivity)
      have hF := energy_sub (tpow Y n) G
      rw [show tpow Y n - G = F from sub_sub_cancel _ _] at hF
      simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, Real.rpow_one, ← hey]
      linarith
    · exact hnG.trans_eq (by rw [hey]; rfl)

end Power

end
end QuantumCDS.Geometry
