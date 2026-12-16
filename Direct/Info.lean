import Direct.Clip
import Lower.Retention
import Quantum.Reduction

/-!
# Each class separately pays for the shared information

The marginal distribution of either input changes little between the
classes. Thus a small information cost on one class bounds the two local
clipping losses on both. The resulting bounded product weights retain a
fixed fraction of the distinguishing gap.
-/
namespace ExplicitCDS.Direct
open Finset Real
noncomputable section

variable {n : ℕ}

private theorem move (hn : 1 ≤ n) (b c : Bool) (d : Word n → ℝ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) :
    classMean c (fun x _ => d x) ≤ classMean b (fun x _ => d x) + 2/side n := by
  cases c
  · exact move_left hn b d hd
  cases b
  · let f := fun (x _ : Word n) => d x
    have hu : classMean true f ≤ 1 := mean_upper hn fun x _ _ => (hd x).2
    have he := total_left d
    rw [← size_mean hn, ← size_mean hn] at he
    have hside := side_pos n
    have hs := size_sum n
    rw [← side_sq] at hs
    have h₀ := size_gap n
    have h₁ : side n ≤ size n false * (2/side n) := by
      rw [← mul_div_assoc,le_div_iff₀ hside]
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hu hside.le
    rw [← h₀, sub_mul, mul_one] at hh
    apply le_of_mul_le_mul_left _ (size_pos hn false)
    unfold f at hh
    linarith [mul_nonneg hside.le (hd (fun _ => false)).1]
  · exact le_add_of_nonneg_right (div_nonneg (by norm_num) (side_pos n).le)

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B)
    {g : ℝ} {K : ℕ}

private theorem losses (hn : 1 ≤ n) (b c : Bool) (hs : 64 ≤ g * side n)
    (hpos : 0 < K) (hl : 0 < logb 2 K) (hk : 64 * (p.classInfo b + 4) ≤ g * logb 2 K) :
    classMean c (fun x y => p.loseA K x + p.loseB K y) ≤ 6*g/64 := by
  have bound (d : Word n → Word n → ℝ)
      (hm : classMean c d ≤ classMean b d + 2/side n)
      (hc : ∀ x y, logb 2 K * d x y ≤ p.spend x y + 4) :
      classMean c d ≤ 3*g/64 := by
    have ha := mean_mono (b:=b) (f:=fun x y => logb 2 K * d x y)
      (g:=fun x y => p.spend x y + 4) (fun x y _ => hc x y)
    rw [mean_mul, mean_add, mean_const hn] at ha
    change logb 2 K * classMean b d ≤ p.classInfo b + 4 at ha
    have h₀ : classMean b d ≤ g/64 := by
      apply le_of_mul_le_mul_left _ hl
      linarith
    have h₁ : 2/side n ≤ 2*g/64 := by
      rw [div_le_iff₀ (side_pos n)]
      linarith
    linarith
  have a := bound (fun x _ => p.loseA K x)
    (move hn b c _ (fun x => p.prior.drop_mem (p.alice x) K)) (p.spend_left hpos)
  have he (z : Bool) : classMean z (fun _ y => p.loseB K y) =
      classMean z (fun x _ => p.loseB K x) := mean_swap z _
  have j := bound (fun _ y => p.loseB K y)
    (by rw [he c,he b]; exact move hn b c _ (fun y => p.prior.drop_mem (p.bob y) K))
    (p.spend_right hpos)
  rw [mean_add]
  linarith

private theorem clipped_bias (hn : 1 ≤ n) (b : Bool) (hs : 64 ≤ g * side n)
    (hpos : 0 < K) (hl : 0 < logb 2 K) (hk : 64 * (p.classInfo b + 4) ≤ g * logb 2 K)
    (hgap : g ≤ classMean true p.distance - classMean false p.distance)
    (f : Word n → Word n → ℝ) (he : ∀ x y, |f x y - p.distance x y| ≤
      p.loseA K x + p.loseB K y) : g/4 ≤ |QuantumCDS.bias f| := by
  have h (c : Bool) : |classMean c f - classMean c p.distance| ≤ 6*g/64 := by
    refine abs_sub_le_iff.mpr ⟨?_,?_⟩
    · rw [← mean_sub]
      exact (mean_mono (fun x y _ => (abs_sub_le_iff.mp (he x y)).1)).trans
        (losses p hn b c hs hpos hl hk)
    · rw [← mean_sub]
      exact (mean_mono (fun x y _ => (abs_sub_le_iff.mp (he x y)).2)).trans
        (losses p hn b c hs hpos hl hk)
  have hf (c : Bool) : classMean c f ≤ 3 := by
    apply mean_upper hn
    intro x y _
    have hd : p.distance x y ≤ 1 := by
      have hh : 0 ≤ p.common x y := sum_nonneg fun z _ =>
        le_min (p.transcript_nonneg _ _ _ z) (p.transcript_nonneg _ _ _ z)
      rw [p.common_eq] at hh
      linarith
    have ha : p.loseA K x ≤ 1 := (p.prior.drop_mem (p.alice x) K).2
    have hb : p.loseB K y ≤ 1 := (p.prior.drop_mem (p.bob y) K).2
    linarith [(abs_sub_le_iff.mp (he x y)).1]
  have hw : (classMean false f + classMean true f)/(2*side n) ≤ 3*g/64 := by
    have := side_pos n
    rw [div_le_iff₀ (by positivity)]
    linarith [hf false,hf true]
  have hb : QuantumCDS.bias f = (classMean false f - classMean true f)/2 +
      (classMean false f + classMean true f)/(2*side n) := QuantumCDS.bias_eq_classMeans hn f
  apply le_trans _ (neg_le_abs _)
  have hg : 0 ≤ g := le_of_mul_le_mul_right (by rw [zero_mul]; linarith : 0 * side n ≤ g * side n) (side_pos n)
  linarith [(abs_sub_le_iff.mp (h false)).1,(abs_sub_le_iff.mp (h true)).2]

theorem information_of_signal (main : HardSignal) : InformationBound := by
  intro g hg hu
  obtain ⟨d,hd,m,h⟩ := main (g/4) (by positivity)
  obtain ⟨k,hk⟩ := QuantumCDS.side_threshold (show 0 < g/64 by positivity)
  obtain ⟨j,hj⟩ := exists_nat_ge ((2048/(d*g))^2)
  refine ⟨d*g/256,by positivity,max (max k m) j,?_⟩
  intro n hn R A B _ _ _ p hgap
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := hk n (le_of_max_le_left ha)
  have hs : 64 ≤ g * side n := by
    change 1 / side n ≤ g / 64 at hn₂
    rw [div_le_div_iff₀ (side_pos n) (by norm_num)] at hn₂
    linarith
  have ht := le_sqrt_of_sq_le (hj.trans (Nat.cast_le.mpr hb))
  rw [div_le_iff₀ (by positivity)] at ht
  have hc (b : Bool) : d*g/256 * sqrt n ≤ p.classInfo b := by
    let l := ⌈64 * (p.classInfo b + 4) / g⌉₊
    have hu' : 64 * (p.classInfo b + 4) / g ≤ (l:ℝ) := Nat.le_ceil _
    have hi := p.classInfo_nn b
    have hl : logb 2 ((2^l:ℕ):ℝ) = l := by
      push_cast
      rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]
    obtain ⟨Ω,_,μ,W,hW,happ⟩ := clipped_signal p l
    have hz := clipped_bias p hn₁ b hs (K:=2^l) (by positivity)
      (by rw [hl]; exact lt_of_lt_of_le (by positivity) hu')
      (by rw [hl,mul_comm g]; exact (div_le_iff₀ hg).mp hu') hgap _ happ
    have hlow := h n (le_of_max_le_right ha) _ (by positivity) Ω R μ p.prior W hW hz
    have hceil : (l:ℝ) < 64 * (p.classInfo b + 4) / g + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul := (lt_div_iff₀ hg).mp (sub_lt_iff_lt_add.mpr hceil)
    linarith [mul_le_mul_of_nonneg_right hlow hg.le]
  exact ⟨hc, (hc false).trans (p.classInfo_comm hn₁ false),
    (hc false).trans (p.classInfo_entropy hn₁ false)⟩

end
end ExplicitCDS.Direct
