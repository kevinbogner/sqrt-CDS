import Quantum.Normalize

/-!
# Uniform recovery after restriction

The comparison holds simultaneously for every choice of decoder on
the same two messages. The compressed source does not depend on either
input or on the decoder.
-/
namespace QuantumCDS
namespace Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable (S : Finset L) (T : Finset R) (w : Source L R) (e : Encoders n L R X Y U V)

private theorem test_abs (x y : Word n) (d : Decoder (U × V)) (v u : L → R → ℂ)
    {t : ℝ} (ht : 0 < t) (hv : energy v ≤ 1) (hu : energy u ≤ 1) :
    t * |test e x y d v - test e x y d u| ≤ t ^ 2 + energy (v - u) := by
  have h₁ := test_diff e x y d v u ht
  have h₂ := test_diff e x y d u v ht
  have rev : energy (u - v) = energy (v - u) := by
    unfold energy
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      congrArg (· ^ 2) (norm_sub_rev _ _)
  rw [rev] at h₂
  rw [← abs_of_pos ht, ← abs_mul, mul_sub, abs_sub_le_iff, abs_of_pos ht]
  rw [← mul_sub, ← mul_sub]
  exact ⟨h₁.trans (add_le_add_left (mul_le_of_le_one_right (sq_nonneg t) hv) _),
    h₂.trans (add_le_add_left (mul_le_of_le_one_right (sq_nonneg t) hu) _)⟩

variable [DecidableEq L] [DecidableEq R] {t : ℝ}

private theorem projected_abs (x y : Word n) (d : Decoder (U × V))
    (ht : 0 < t) (hl : loss S T w ≤ t ^ 2) :
    |recover w e x y d - projected S T w e x y d| ≤ 2 * t := by
  let f := test e x y d
  change |(∑ i, w.p i * f (w.state i).amp) - (∑ i, w.p i * f (mask S T (w.state i).amp))| ≤ _
  rw [← sum_sub_distrib]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ t * ∑ i, |w.p i * f (w.state i).amp - w.p i * f (mask S T (w.state i).amp)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht.le
    _ ≤ ∑ i, w.p i * (t ^ 2 + energy ((w.state i).amp - mask S T (w.state i).amp)) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (w.nonneg i), mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
      have h := (split_energy S T (w.state i).amp).trans (w.state i).normalized
      exact test_abs e x y d _ _ ht (w.state i).normalized.le
        (le_trans (le_add_of_nonneg_left (energy_nonneg _)) h.le)
    _ = t ^ 2 + loss S T w := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, w.total, one_mul, loss]
    _ ≤ _ := by linarith only [hl]

omit [DecidableEq L] [DecidableEq R] in
private theorem optimal_le_add {e' : Encoders n A B X Y U V} {w' : Source A B}
    (x y : Word n)
    (h : ∀ d, recover w e x y d - recover w' e' x y d ≤ t) :
    optimal w e x y - optimal w' e' x y ≤ t := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
  rintro _ ⟨d,rfl⟩
  exact (sub_le_iff_le_add.mp (h d)).trans (add_le_add_right
    (recover_le_optimal w' e' x y d) _)

theorem cut_optimal_close (hs : S.Nonempty) (ht : T.Nonempty)
    (ht0 : 0 < t) (ht1 : t < 1) (hl : loss S T w ≤ t ^ 2) :
    ∃ z : Source S T, ∀ x y, |optimal w e x y - optimal z (cutEncoders S T e) x y| ≤
      3 * t := by
  have hlt : loss S T w ≤ t := by nlinarith
  obtain ⟨z,hz⟩ := normalized_source S T w e hs ht (hlt.trans_lt ht1)
  let e' := cutEncoders S T e
  refine ⟨z,fun x y => ?_⟩
  have h (d : Decoder (U × V)) :
      |recover w e x y d - recover z e' x y d| ≤ 3 * t := by
    have hc := projected_abs S T w e x y d ht0 hl
    have hm := recover_mem z e' x y d
    have hh := hz x y d
    have hl0 := loss_nonneg S T w
    have hx : 0 ≤ loss S T w * recover z e' x y d := mul_nonneg hl0 hm.1
    have hy : loss S T w * recover z e' x y d ≤ t :=
      (mul_le_of_le_one_right hl0 hm.2).trans hlt
    change (1 - loss S T w) * recover z e' x y d = _ at hh
    rw [abs_sub_le_iff] at hc ⊢
    constructor <;> linarith only [hc.1,hc.2,hh,hx,hy,ht0]
  exact abs_sub_le_iff.mpr ⟨optimal_le_add w e (w' := z) (e' := e') x y
    (fun d => (abs_sub_le_iff.mp (h d)).1),
    optimal_le_add z e' (w' := w) (e' := e) x y (fun d => (abs_sub_le_iff.mp (h d)).2)⟩

end
end Compression
end QuantumCDS
