import Quantum.WeightedMass
import Quantum.WeightedSelector
import Quantum.Reduction

/-!
# Uniform Walsh bounds for weighted binary tests

The optimal Bell score is an affine function of the positive mass of
the pencil. Its constant term has Walsh coefficient of order 2⁻ⁿ.
The same shared selector and the same message sizes work for every
weight, including after interchanging the two secrets.
-/
namespace QuantumCDS.Tests
noncomputable section
open Matrix Choi Finset
open scoped MatrixOrder ComplexOrder

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ} {t : ℝ}

namespace Weighted

def reverse (e : BitEncoders n L R X Y U V) : BitEncoders n L R X Y U V where
  a x s := e.a x (if s = 0 then 1 else 0)
  b y s := e.b y (if s = 0 then 1 else 0)

variable (w : Source L R) (e : BitEncoders n L R X Y U V)

theorem reverse_message (x y : Word n) (s : Q) :
    bitMessage w (reverse e) x y s = bitMessage w e x y (if s = 0 then 1 else 0) := rfl

variable [DecidableEq U] [DecidableEq V]

theorem formula (ht : 0 < t) (ht' : t < 1) (x y : Word n) (d : Decoder (U × V)) :
    recover (Selector.source w) (enc ht ht' e) x y d =
      (1 + t/2 + pair (pencil (bitMessage w e x y 0) (bitMessage w e x y 1) t)
        (block (choi d) 0 0)) / 4 := by
  have hh : block (choi d) 1 1 = 1 - block (choi d) 0 0 :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (choi_marginal d))
  rw [recover_pair, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hh,
    pair_sub', pair_sub', pair_one, pair_one,
    (Helstrom.message_density w e x y 0).2, (Helstrom.message_density w e x y 1).2,
    Complex.one_re, pencil, diff, mid, pair_sub, pair_smul, pair_sub, pair_smul, pair_smul,
    pair_add]
  norm_num [weight]
  ring

theorem optimum (ht : 0 < t) (ht' : t < 1) (x y : Word n) :
    optimal (Selector.source w) (enc ht ht' e) x y =
      (1 + t/2 + mass (bitMessage w e x y 0) (bitMessage w e x y 1) t) / 4 := by
  have ha := Helstrom.message_density w e x y 0
  have hb := Helstrom.message_density w e x y 1
  have hmax : ∀ a ∈ Set.range (recover (Selector.source w) (enc ht ht' e) x y),
      a ≤ (1 + t/2 + mass (bitMessage w e x y 0) (bitMessage w e x y 1) t) / 4 := by
    rintro _ ⟨d,rfl⟩
    rw [formula]
    exact div_le_div_of_nonneg_right (add_le_add_right
      (upper ha hb t (Helstrom.outcome_nonneg d 0) (Helstrom.outcome_le d)) _) (by norm_num)
  obtain ⟨F,hF,hF',he⟩ := attain ha hb t
  obtain ⟨d,hd⟩ := Helstrom.decoder_of_effect F hF hF'
  refine le_antisymm (csSup_le ⟨_,d,rfl⟩ hmax)
    (le_trans ?_ (le_csSup ⟨_,hmax⟩ (Set.mem_range_self d)))
  rw [formula, hd, he]

theorem both (ht : 0 < t) (ht' : t < 1) (x y : Word n) :
    score (bitMessage w e x y 0) (bitMessage w e x y 1) t =
      4 * (optimal (Selector.source w) (enc ht ht' e) x y +
        optimal (Selector.source w) (enc ht ht' (reverse e)) x y) - (2+t) := by
  rw [score, optimum, optimum, reverse_message, reverse_message]
  norm_num
  ring

private theorem affine (f g : Word n → Word n → ℝ) (a : ℝ) :
    bias (fun x y => 4 * (f x y + g x y) - a) =
      4 * (bias f + bias g) - a / side n := by
  have hc : bias (fun _ _ : Word n => a) = a / side n := by
    rw [bias_eq, total_left (fun _ => a), ← side_sq]
    have := side_pos n
    field_simp
  have he (x y : Word n) :
      (if ip x y then -(4 * (f x y + g x y) - a) else 4 * (f x y + g x y) - a) =
        4 * ((if ip x y then -f x y else f x y) +
          (if ip x y then -g x y else g x y)) - (if ip x y then -a else a) := by
    split <;> ring
  rw [← hc]
  simp only [bias, mean, he, sum_sub_distrib, ← mul_sum, sum_add_distrib]
  ring

theorem one_large (ht : 0 < t) (ht' : t < 1) {g : ℝ} (hs : 1 / side n ≤ g/6)
    (h : g ≤ |bias (fun x y => score (bitMessage w e x y 0) (bitMessage w e x y 1) t)|) :
    ∃ e' : BitEncoders n L R X Y U V,
      g/16 ≤ |bias (optimal (Selector.source w) (enc ht ht' e'))| := by
  simp_rw [both w e ht ht'] at h
  rw [affine] at h
  have hsmall : |(2+t) / side n| ≤ g/2 := by
    rw [abs_of_pos (div_pos (by linarith) (side_pos n))]
    have hp := div_le_div_of_nonneg_right (show 2+t ≤ 3 by linarith) (side_pos n).le
    rw [show (3:ℝ) / side n = 3 * (1 / side n) by ring] at hp
    linarith
  by_contra! hbad
  have hbound := le_trans h (abs_sub _ _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at hbound
  have hu := abs_add_le (bias (optimal (Selector.source w) (enc ht ht' e)))
    (bias (optimal (Selector.source w) (enc ht ht' (reverse e))))
  linarith [hbad e, hbad (reverse e)]

end Weighted

theorem weighted_bound (main : LocalBound) : WeightedBound := by
  intro g hg
  obtain ⟨c,hc,m,H⟩ := main (g/16) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_ge ((2/c)^2)
  obtain ⟨j,hj⟩ := side_threshold (ε := g/6) (by positivity)
  refine ⟨c/2, by positivity, max j (max m k), ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e t ht ht' h
  obtain ⟨hnj,hnmk⟩ := max_le_iff.mp hn
  obtain ⟨hnm,hnk⟩ := max_le_iff.mp hnmk
  obtain ⟨e',hgap⟩ := Weighted.one_large w e ht ht' (hj n hnj).2 h
  obtain ⟨hs,hm⟩ := H n hnm (L × Q) (R × Q) (Q × Q × X) (Q × Y) U V
    (Selector.source w) (Weighted.enc ht ht' e') hgap
  rw [Selector.shared_source] at hs
  have hroot : 2/c ≤ Real.sqrt n := by
    have hsq := hk.trans (Nat.cast_le.mpr hnk)
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have htwo := (div_le_iff₀ hc).mp hroot
  constructor <;> linarith

end
end QuantumCDS.Tests
