import Quantum.Inputs
import Quantum.Optimal

/-!
# The two receiver scores and the optimal recovery problem

Fix the two senders' channels. In a routing protocol Alice's decoder
and Bob's optimal decoder act on disjoint registers. Bell monogamy
therefore bounds the designated score in terms of just one optimal
score, even though the optimizing decoder knows both classical inputs.
-/
namespace QuantumCDS
open Finset
noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem mean_mono {f g : Word n → Word n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y)
    (by positivity)

@[simp] theorem mean_const (n : ℕ) (c : ℝ) :
    mean (fun (_ _ : Word n) => c) = c := by
  unfold mean
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity), show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

theorem side_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ 1 / side n ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1/ε)
  refine ⟨max 1 m, fun n hn => ⟨le_of_max_le_left hn, ?_⟩⟩
  have hs : (n : ℝ) ≤ side n := by
    unfold side
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [div_le_iff₀ (side_pos n), mul_comm]
  exact (div_le_iff₀ he).mp (hm.trans ((Nat.cast_le.mpr (le_of_max_le_right hn)).trans hs))

theorem disclosure_of_local (main : LocalBound) : DisclosureBound := by
  intro g hg
  obtain ⟨c, hc, m, H⟩ := main (g/4) (by positivity)
  obtain ⟨k, hk⟩ := side_threshold (ε := g/4) (by positivity)
  refine ⟨c, hc, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn1, hs⟩ := hk n (le_of_max_le_left hn)
  apply H n (le_of_max_le_right hn) L R X Y U V w e
  have hh := bias_of_gap hn1 (optimal w e) (optimal_mem w e) h
  exact le_trans (by linarith : g/4 ≤ -bias (optimal w e)) (neg_le_abs _)

theorem pure_designated (v : Pure L R) (e : Encoders n L R X Y U V)
    (d : Decoders n X Y U V) :
    mean (win v e d) ≤ 3 / 4 * (1 + 1 / side n) - bias (optimal (Source.pure v) e) := by
  let a := fun x y => score (swap (e.wave v x y)) (d.a x y)
  apply le_trans _ (designated_le a (optimal (Source.pure v) e)
    (fun x y => alice_optimal_le v e x y (d.a x y)))
  apply mean_mono
  intro x y
  unfold win
  split
  · rw [← recover_pure]
    exact recover_le_optimal _ _ _ _ _
  · exact le_rfl

theorem pure_success_le (v : Pure L R) (e : Encoders n L R X Y U V)
    (d : Decoders n X Y U V) : mean (win v e d) ≤ 1 :=
  (mean_mono (win_le_one v e d)).trans_eq (mean_const n 1)

end
end QuantumCDS
