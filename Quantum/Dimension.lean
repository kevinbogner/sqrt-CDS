import Quantum.Gentle
import Quantum.Reduction

/-!
# From a bound on local dimension to a bound on shared entropy

Compress both registers simultaneously, retaining spectral mass on each
side. The resource is projected once, before the inputs are known. The
decoder stability estimate is uniform over all inputs and all decoders.
The message dimensions remain unchanged.
-/
namespace QuantumCDS
open Finset Compression
open scoped ComplexOrder
noncomputable section

theorem bias_lipschitz {n : ℕ} {f g : Word n → Word n → ℝ} {t : ℝ}
    (h : ∀ x y, |f x y - g x y| ≤ t) : |bias f - bias g| ≤ t := by
  have cmp (a b : Word n → Word n → ℝ) (hab : ∀ x y, |a x y - b x y| ≤ t) :
      bias a - bias b ≤ t := by
    let d := fun x y => (if ip x y then -a x y else a x y) -
      (if ip x y then -b x y else b x y)
    have he : bias a - bias b = mean d := by
      unfold bias mean d
      rw [← sub_div, ← sum_sub_distrib]
      simp only [sum_sub_distrib]
    rw [he, ← mean_const n t]
    apply mean_mono
    intro x y
    have hh := abs_sub_le_iff.mp (hab x y)
    unfold d
    split <;> linarith only [hh.1, hh.2]
  exact abs_sub_le_iff.mpr ⟨cmp f g h, cmp g f (fun x y => by
    rw [abs_sub_comm]; exact h x y)⟩

set_option maxHeartbeats 600000 in
/-- The same common Walsh lower bound holds with the entropy of the
smaller marginal in place of its log dimension. -/
theorem local_of_dimension (hd : DimensionBound) : LocalBound := by
  intro g hg
  let t := min (g / 6) (1 / 2)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht2 : 3 * t ≤ g / 2 := by linarith only [show t ≤ g / 6 from min_le_left _ _]
  let β := t ^ 2 / 2
  have hb : 0 < β := by unfold β; positivity
  have hb1 : β < 1 := by unfold β; nlinarith
  obtain ⟨c,hc,m,H⟩ := hd (g/2) (by positivity)
  refine ⟨c * β, mul_pos hc hb, m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  let S := retained (left_psd w) β
  let T := retained (right_psd w) β
  let e' := adapt e (unitIso (left_psd w).isHermitian.eigenvectorUnitary)
    (unitIso (right_psd w).isHermitian.eigenvectorUnitary)
  have hs : S.Nonempty := retained_nonempty (left_psd w) (left_trace w) hb hb1
  have hr : T.Nonempty := retained_nonempty (right_psd w) (right_trace w) hb hb1
  have hl : Compression.loss S T (diagonalize w) ≤ t ^ 2 := by
    refine (loss_diagonalize w hb).trans ?_
    unfold β
    linarith
  obtain ⟨z,hz⟩ := cut_optimal_close S T (diagonalize w) e' hs hr ht ht1 hl
  have he : optimal (diagonalize w) e' = optimal w e := rotate_optimal w e _ _
  rw [he] at hz
  have hgap : g / 2 ≤ |bias (optimal z (cutEncoders S T e'))| := by
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (bias_lipschitz hz)
    linarith only [h,hdiff,ht2]
  obtain ⟨hdim,hcst⟩ := H n hn S T X Y U V z (cutEncoders S T e') hgap
  simp only [Fintype.card_coe] at hdim
  have hleft := (hdim.trans (min_le_left _ _)).trans
    (retained_log_card (left_psd w) (left_trace w) hb hb1)
  have hright := (hdim.trans (min_le_right _ _)).trans
    (retained_log_card (right_psd w) (right_trace w) hb hb1)
  rw [mul_right_comm c β]
  exact ⟨le_min ((le_div_iff₀ hb).mp hleft) ((le_div_iff₀ hb).mp hright),
    (mul_le_of_le_one_right (by positivity) hb1.le).trans hcst⟩

end
end QuantumCDS
