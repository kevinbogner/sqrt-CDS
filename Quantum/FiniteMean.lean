import Quantum.Analytic
import Quantum.Walsh
import Quantum.ProjectionSample
import Quantum.MessageBudget

/-! # Simultaneous two-sided control with a short list of samples -/
namespace QuantumCDS
noncomputable section
open Real Finset
open scoped BigOperators

lemma logb_linear (x : ℝ) (hx : 0 < x) : logb 2 x ≤ x / log 2 := by
  exact div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos hx])
    (log_pos (by norm_num : (1:ℝ) < 2)).le

variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private lemma sample_size {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      log (2 + (Fintype.card (Cells n × Bool) : ℝ)) ≤ m * (9*t^2) ∧
      logb 2 (1+(m:ℝ)) ≤ 64*(logb 2 ((n:ℝ)+2) + logb 2 (1/t)) := by
  let L := log (2 + (Fintype.card (Cells n × Bool) : ℝ))
  have hL : 0 < L := log_pos (by linarith [show (0:ℝ) ≤ Fintype.card (Cells n × Bool) by positivity])
  refine ⟨⌈L / (9*t^2)⌉₊, Nat.ceil_pos.mpr (by positivity),
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _), ?_⟩
  have H : L ≤ log (2 + 4*((2:ℝ)^n * 1)^2) := by
    unfold L
    rw [Fintype.card_prod, cells_card, Fintype.card_bool]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_one,← pow_mul,
      mul_comm n 2, pow_mul]
    apply log_le_log (by positivity)
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    linarith [show (0:ℝ) ≤ 4^n by positivity]
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / (9*t^2))
  have H' : (⌈L/(9*t^2)⌉₊:ℝ) ≤ 1 + 256 * log (2 + 4*((2:ℝ)^n * 1)^2) / (t/1^2)^2 := by
    rw [one_pow, div_one]
    apply he.le.trans
    rw [add_comm]
    apply add_le_add_right
    field_simp
    rw [mul_one] at H
    linarith
  simpa using Message.log_rank n (le_refl 1) ht ht' (by positivity) H'

lemma finite_means {c η : ℝ} (hc : 1 ≤ c) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ, Scale n b →
      ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (f : Cells n → Ω → ℝ),
      (∀ j s, f j s ∈ Set.Icc (0:ℝ) (c*b)) →
      ∃ (m : ℕ) (_ : NeZero m) (p : Fin m → Ω),
        logb 2 (1+(m:ℝ)) ≤ C*b ∧
        ∀ j, |(𝔼 i, f j (p i)) - 𝔼 s, f j s| ≤ η := by
  have hc' : 0 < c := by linarith
  let a := min (η / (12*c)) (1/4)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/4 := min_le_right _ _
  have hw : 0 < log 2 := log_pos (by norm_num)
  refine ⟨64 * (1 + 1/(a*log 2)), by linarith [show 0 < 1/(a*log 2) by positivity], ?_⟩
  intro n b hb Ω _ _ f hf
  have hb' : 0 < b := zero_lt_one.trans_le hb.1
  let t := a/b
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1/2 := (div_lt_iff₀ hb').mpr (by linarith [hb.1])
  obtain ⟨m, hm, hsize, hlog⟩ := sample_size ht ht' n
  let d (j : Cells n) (s : Ω) := (f j s - 𝔼 u, f j u)/(c*b)
  let z (j : Cells n × Bool) (s : Ω) := if j.2 then d j.1 s else -d j.1 s
  have hd (j : Cells n) (s : Ω) : |d j s| ≤ 1 := by
    have h₀ : 0 ≤ 𝔼 u, f j u := expect_nonneg fun u _ => (hf j u).1
    have h₁ : (𝔼 u, f j u) ≤ c*b := (expect_le_expect (g := fun _ => c*b)
      (fun u _ => (hf j u).2)).trans_eq (Fintype.expect_const _)
    unfold d; rw [abs_div, abs_of_pos (by positivity : 0 < c*b), div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [(hf j s).1,(hf j s).2]
  have hz (j : Cells n × Bool) (s : Ω) : |z j s| ≤ 1 := by
    unfold z
    split <;> simp [hd]
  have he (j : Cells n × Bool) : 𝔼 s, z j s = 0 := by
    rcases j with ⟨j,b'⟩
    cases b' <;> simp [z,d,← expect_div,expect_sub_distrib]
  have hv (j : Cells n × Bool) : (𝔼 s, z j s ^ 2) ≤ 3 := by
    apply le_trans _ (Fintype.expect_const (ι := Ω) (3:ℝ)).le
    exact expect_le_expect fun s _ => by nlinarith [sq_abs (z j s), hz j s,abs_nonneg (z j s)]
  obtain ⟨p,hp⟩ := Projection.finite_sample z he hv ht (fun j s => by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [hz j s]) hm hsize
  refine ⟨m,⟨hm.ne'⟩,p,hlog.trans ?_,?_⟩
  · have H := logb_linear (1/t) (by positivity)
    have h' : (1/t)/log 2 = 1/(a*log 2)*b := by unfold t; field_simp
    rw [h'] at H
    linarith [hb.2]
  intro j
  have : NeZero m := ⟨hm.ne'⟩
  have hl := hp (j,false)
  have hu := hp (j,true)
  simp only [z,Bool.false_eq_true,↓reduceIte,expect_neg_distrib] at hl hu
  have H : |𝔼 i, d j (p i)| ≤ 12*t := abs_le.mpr ⟨by linarith,hu⟩
  unfold d at H
  rw [← expect_div,expect_sub_distrib,Fintype.expect_const, abs_div,
    abs_of_pos (by positivity : 0 < c*b), div_le_iff₀ (by positivity)] at H
  refine H.trans ?_
  unfold t
  have := (le_div_iff₀ (by positivity : 0 < 12*c)).mp (show a ≤ η/(12*c) from min_le_left _ _)
  field_simp
  linarith

end
end QuantumCDS
