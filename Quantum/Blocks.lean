import Quantum.Mixture
import Quantum.Horizontal
import Quantum.Analytic

/-! # Putting the sample label on the second side of the rank cut -/
namespace QuantumCDS
noncomputable section
open Real Matrix Finset
open scoped BigOperators

variable {n : ℕ} {A B K : Type} [Fintype K] [DecidableEq K]

def stack (M : K → Table n A B) : Table n A (B × K) :=
  fun x y => reindex (Equiv.prodAssoc A B K) (Equiv.prodAssoc A B K)
    (blockDiagonal fun k => M k x y)

lemma rank_stack {M : K → Table n A B} {r : K → ℕ} (h : ∀ k, HasRank (M k) (r k)) :
    HasRank (stack M) (∑ k, r k) := by
  choose u v huv using h
  apply HasRank.of_factors (I := Σ k, Fin (r k)) (by simp)
    (fun x i j a => u a.1 x i j a.2)
    (fun y k l a => if k.2 = a.1 ∧ k.2 = l.2 then v a.1 y k.1 l.1 a.2 else 0)
  rintro x y i j ⟨k,s⟩ ⟨l,t⟩
  change blockDiagonal (fun a => M a x y) ((i,k),s) ((j,l),t) = _
  rw [blockDiagonal_apply',Fintype.sum_sigma]
  by_cases hs : s = t
  · subst t
    rw [ite_eq_left rfl, huv, sum_eq_single s]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · simp [hs]

def stackMix (M : K → Table n A B) : Table n A (B × K) :=
  fun x y => (Fintype.card K : ℂ)⁻¹ • stack M x y

lemma stackMix_eq (M : K → Table n A B) (x y : Word n) :
    stackMix M x y = reindex (Equiv.prodAssoc A B K) (Equiv.prodAssoc A B K)
      (mix fun k => M k x y) := rfl

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty K]

lemma stackMix_deficit {M : K → Table n A B} (x y : Word n)
    (h : ∀ k, density (M k x y)) : deficit (stackMix M x y) = 𝔼 k, deficit (M k x y) := by
  rw [stackMix_eq, (mix_density h).deficit_relabel, mix_deficit h]

lemma boundedSpectrum.mono {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}
    {b d : ℝ} (hs : boundedSpectrum P b) (hd : density P) (h : b ≤ d) :
    boundedSpectrum P d :=
  hd.frame.bounded fun i => (hs.eigen hd.1 i).trans
    (rpow_le_rpow_of_exponent_le (by norm_num) h)

omit [DecidableEq K] in
lemma rank_log_sum {r : K → ℕ} {a : ℝ} (hr : ∀ k, logb 2 (1+(r k:ℝ)) ≤ a) :
    logb 2 (1+(↑(∑ k, r k) : ℝ)) ≤ logb 2 (1+(Fintype.card K:ℝ)) + a := by
  have ht : (1:ℝ) < 2 := by norm_num
  have h : (∑ k, (1+(r k:ℝ))) ≤ (Fintype.card K : ℝ) * 2^a := by
    simpa using sum_le_sum (s := univ) (fun k _ =>
      (logb_le_iff_le_rpow ht (by positivity)).mp (hr k))
  simp only [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have hK : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  rw [← logb_rpow (b := 2) (x := a) (by norm_num) (by norm_num),← logb_mul (by positivity) (by positivity)]
  apply logb_le_logb_of_le ht (by positivity)
  rw [Nat.cast_sum]
  linarith [show (0:ℝ) ≤ 2^a by positivity]

lemma prepared_stackMix {c C b : ℝ} (hC : 1 ≤ C) (hb : 1 ≤ b)
    {M : K → Table n A B} (h : ∀ k, Prepared (M k) c b)
    (hs : logb 2 (1 + (Fintype.card K : ℝ)) ≤ C*b) :
    Prepared (stackMix M) (c+C) b := by
  constructor
  · intro x y
    have hd := mix_density (fun k => ((h k).1 x y).1)
    rw [stackMix_eq]
    refine ⟨hd.relabel _, ?_⟩
    exact ((mix_bound (fun k => ((h k).1 x y).1)
      (fun k => ((h k).1 x y).2)).mono hd (by nlinarith : c*b ≤ (c+C)*b)).relabel hd _
  intro ξ hξ hξ'
  choose R r hr hl he using fun k => (h k).2 ξ hξ hξ'
  refine ⟨stackMix R,_,(rank_stack hr).scale _,?_,?_⟩
  · have hg := logb_nonneg (by norm_num : (1:ℝ)<2)
      ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
    linarith [rank_log_sum hl, mul_nonneg (zero_le_one.trans hC) hg]
  · intro x y
    rw [stackMix_eq,stackMix_eq]
    change nuclear (reindex (Equiv.prodAssoc A B K) (Equiv.prodAssoc A B K)
      (mix (fun k => M k x y) - mix (fun k => R k x y))) ≤ ξ
    rw [nuclear_reindex,mix_nuclear]
    exact (expect_le_expect (g := fun _ => ξ) (fun k _ => he k x y)).trans_eq (Fintype.expect_const _)

end
end QuantumCDS
