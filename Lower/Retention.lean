import Lower.Charges
import Lower.Means

/-! A small information cost on either class would give a small
random union of rectangles that separates the two classes. -/
namespace ExplicitCDS.Scheme
open Real
noncomputable section

variable {n K k M : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B) {g : ℝ}

theorem classInfo_nn (b : Bool) : 0 ≤ p.classInfo b :=
  mean_nonneg b p.spend_nn

theorem classInfo_entropy (hn : 1 ≤ n) (b : Bool) : p.classInfo b ≤ p.tapeEntropy :=
  mean_upper hn fun x y _ => p.spend_entropy x y

theorem classInfo_comm (hn : 1 ≤ n) (b : Bool) : p.classInfo b ≤ p.communication :=
  mean_upper hn fun x y _ => p.spend_comm x y

private theorem lost (hn : 1 ≤ n) (b : Bool)
    (hside : 64 ≤ g * side n) (hlog : 0 < logb 2 K)
    (hK : 64 * (p.classInfo b + 4) ≤ g * logb 2 K)
    (d : Word n → Word n → ℝ)
    (hm : classMean false d ≤ classMean b d + 2/side n)
    (hc : ∀ x y, logb 2 K * d x y ≤ p.spend x y + 4) :
    classMean false d ≤ 3*g/64 := by
  have ha := mean_mono (b:=b) (f:=fun x y => logb 2 K * d x y)
    (g:=fun x y => p.spend x y + 4) (fun x y _ => hc x y)
  rw [mean_mul, mean_add, mean_const hn] at ha
  change logb 2 K * classMean b d ≤ p.classInfo b + 4 at ha
  have h1 : classMean b d ≤ g/64 := by
    apply le_of_mul_le_mul_left _ hlog
    linarith
  have h2 : 2/side n ≤ 2*g/64 := by
    rw [div_le_iff₀ (side_pos n)]
    linarith
  linarith

theorem saved_separates (hn : 1 ≤ n) (b : Bool) (hg : 0 < g)
    (hgap : g ≤ classMean true p.distance - classMean false p.distance)
    (hside : 64 ≤ g * side n) (hpos : 0 < K) (hlog : 0 < logb 2 K)
    (hK : 64 * (p.classInfo b + 4) ≤ g * logb 2 K) :
    g/2 ≤ classMean false (p.saved K) - classMean true (p.saved K) := by
  have ha := p.lost hn b hside hlog hK (fun x _ => p.loseA K x)
    (move_left hn b _ (fun x => p.prior.drop_mem (p.alice x) K)) (p.spend_left hpos)
  have hb := p.lost hn b hside hlog hK (fun _ y => p.loseB K y)
    (move_right hn b _ (fun y => p.prior.drop_mem (p.bob y) K)) (p.spend_right hpos)
  have h0 := mean_mono (b:=false)
    (f:=fun x y => p.common x y - p.saved K x y)
    (g:=fun x y => 2*p.loseA K x + 2*p.loseB K y)
    (fun x y _ => p.saved_gap K x y)
  rw [mean_sub, mean_add, mean_mul, mean_mul] at h0
  have h1 : classMean true (p.saved K) ≤ classMean true p.common :=
    mean_mono fun x y _ => p.retained_le _ _ _ x y
  have ho (c) : classMean c p.common = 1 - classMean c p.distance := by
    rw [mean_congr (p.common_eq), mean_sub, mean_const hn]
  rw [ho] at h0 h1
  linarith

theorem separate (hn : 1 ≤ n) (b : Bool) (hg : 0 < g)
    (hgap : g ≤ classMean true p.distance - classMean false p.distance)
    (hside : 64 ≤ g * side n) (hpos : 0 < K) (hlog : 0 < logb 2 K)
    (hK : 64 * (p.classInfo b + 4) ≤ g * logb 2 K)
    (hp : Precision (g/32) k M) :
    ∃ u : Word n → Word n → ℝ, Draw (budget k M (K*K)) u ∧
      g^2/128 ≤ classMean false u - classMean true u := by
  have hs := p.saved_separates hn b hg hgap hside hpos hlog hK
  obtain ⟨u,hu,he⟩ := p.cover p.left p.right K hpos hp
  refine ⟨u,hu,?_⟩
  have h0 : classMean false (fun x y => g/32 * p.saved K x y - 5*(g/32)^2) ≤
      classMean false u := mean_mono fun x y _ => (he x y).1
  have h1 : classMean true u ≤ classMean true (fun x y => g/32 * p.saved K x y) :=
    mean_mono fun x y _ => (he x y).2
  rw [mean_sub, mean_mul, mean_const hn] at h0
  rw [mean_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hs hg.le]

end
end ExplicitCDS.Scheme
