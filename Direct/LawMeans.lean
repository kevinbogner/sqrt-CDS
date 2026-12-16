import Direct.LawSample
import Quantum.MessageBudget

/-! A single sample size suffices for every probability law. Both stages below
use two tests per input pair and both signs of every test. -/
namespace ExplicitCDS.Direct
noncomputable section
open Real Finset
open scoped BigOperators

abbrev Tests (n : ℕ) := (Word n × Word n) × Bool

def Sampled (m n : ℕ) (D δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (f : Tests n → Ω → ℝ),
    (∀ j s, f j s ∈ Set.Icc (0:ℝ) D) →
    ∃ p : Fin m → Ω, ∀ j, |(𝔼 i, f j (p i)) - μ.avg (f j)| ≤ δ

private lemma sample_size {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      log (2 + (Fintype.card (Tests n × Bool) : ℝ)) ≤ m * (9*t^2) ∧
      logb 2 (1+(m:ℝ)) ≤ 64*(logb 2 ((n:ℝ)+2) + logb 2 (1/t)) := by
  let L := log (2 + (Fintype.card (Tests n × Bool) : ℝ))
  have hL : 0 < L := log_pos (by linarith [show (0:ℝ) ≤ Fintype.card (Tests n × Bool) by positivity])
  refine ⟨⌈L / (9*t^2)⌉₊, Nat.ceil_pos.mpr (by positivity),
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _), ?_⟩
  have H : L = log (2 + 4*((2:ℝ)^n * 1)^2) := by
    unfold L Tests Word
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring_nf
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / (9*t^2))
  have H' : (⌈L/(9*t^2)⌉₊:ℝ) ≤ 1 + 256 * log (2 + 4*((2:ℝ)^n * 1)^2) / (t/1^2)^2 := by
    rw [one_pow, div_one, ← H]
    apply he.le.trans
    rw [add_comm]
    apply add_le_add_right
    field_simp
    linarith
  simpa using QuantumCDS.Message.log_rank n (le_refl 1) ht ht' (by positivity) H'

private lemma sampled {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/2)
    {m n : ℕ} (hm : 0 < m)
    (hsize : log (2 + (Fintype.card (Tests n × Bool) : ℝ)) ≤ m * (9*t^2)) :
    Sampled m n D (12*t*D) := by
  intro Ω _ μ f hf
  let d (j : Tests n) (s : Ω) := (f j s - μ.avg (f j))/D
  let z (j : Tests n × Bool) (s : Ω) := if j.2 then d j.1 s else -d j.1 s
  have hd (j : Tests n) (s : Ω) : |d j s| ≤ 1 := by
    have h₀ : 0 ≤ μ.avg (f j) := (μ.avg_const 0).symm.le.trans (μ.avg_mono fun u => (hf j u).1)
    have h₁ : μ.avg (f j) ≤ D := (μ.avg_mono (g := fun _ => D)
      (fun u => (hf j u).2)).trans_eq (μ.avg_const _)
    unfold d
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    constructor <;> linarith [(hf j s).1,(hf j s).2]
  have hz (j : Tests n × Bool) (s : Ω) : |z j s| ≤ 1 := by
    unfold z
    split <;> simp [hd]
  have he (j : Tests n × Bool) : μ.avg (z j) = 0 := by
    rcases j with ⟨j,b⟩
    have hd0 : μ.avg (d j) = 0 := by
      simp only [d,div_eq_mul_inv, μ.avg_mul, μ.avg_sub, μ.avg_const, sub_self, zero_mul]
    cases b
    · change μ.avg (fun s => - d j s) = 0
      simp_rw [← neg_one_mul (d j _)]
      rw [μ.mul_avg, hd0, mul_zero]
    · exact hd0
  have hv (j : Tests n × Bool) : (μ.avg fun s => z j s ^ 2) ≤ 3 := by
    apply le_trans _ (μ.avg_const 3).le
    exact μ.avg_mono fun s => by nlinarith [sq_abs (z j s), hz j s,abs_nonneg (z j s)]
  obtain ⟨p,hp⟩ := finite_sample μ z he hv ht (fun j s => by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [hz j s]) hm hsize
  refine ⟨p,fun j => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hl := hp (j,false)
  have hu := hp (j,true)
  simp only [z,Bool.false_eq_true,↓reduceIte,expect_neg_distrib] at hl hu
  have H : |𝔼 i, d j (p i)| ≤ 12*t := abs_le.mpr ⟨by linarith,hu⟩
  unfold d at H
  rw [← expect_div,expect_sub_distrib,Fintype.expect_const, abs_div,
    abs_of_pos hD, div_le_iff₀ hD] at H
  exact H

theorem law_means {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    ∃ (m : ℕ) (_ : NeZero m), Sampled m n (2 * 2^t) δ ∧
      logb 2 (1 + (m:ℝ)*m) ≤ C * (1+t+logb 2 ((n:ℝ)+2)) := by
  have hc : 0 ≤ logb 2 (24/δ) :=
    logb_nonneg (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  refine ⟨128*(1+logb 2 (24/δ)), by linarith, ?_⟩
  intro n t ht
  let D := 2 * (2:ℝ)^t
  have hD : 1 ≤ D := by unfold D; linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ht]
  have hD' : 0 < D := by linarith
  let a := δ/(12*D)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1/2 := (div_lt_iff₀ (by positivity : 0 < 12*D)).mpr (by linarith)
  obtain ⟨m, hm, hsize, hlog⟩ := sample_size ha ha' n
  refine ⟨m,⟨hm.ne'⟩, ?_, ?_⟩
  · have hs := sampled hD' ha ha' hm hsize
    rwa [show 12*a*D = δ by unfold a; field_simp] at hs
  have he : logb 2 (1/a) = logb 2 (24/δ) + t := by
    rw [show 1/a = (24/δ)*2^t by unfold a D; field_simp; ring,
      logb_mul (by positivity) (by positivity), logb_rpow (by norm_num) (by norm_num)]
  rw [he] at hlog
  have hn : 0 ≤ logb 2 ((n:ℝ)+2) := logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have hsq : 1 + (m:ℝ)*m ≤ (1+m:ℝ)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) m)]
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hsq).trans
  rw [logb_pow]
  norm_num
  linarith [mul_nonneg hc (add_nonneg ht hn)]

end
end ExplicitCDS.Direct
