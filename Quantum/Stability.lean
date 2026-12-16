import Quantum.Basis

/-!
# Decoding with unnormalized amplitudes

The change in a Bell-test score is controlled by the squared norm of
the omitted part. A free scalar parameter lets us average this estimate
over any source ensemble before taking the square root.
-/
namespace QuantumCDS
namespace Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

def energy (v : L → R → ℂ) : ℝ := ∑ l, ∑ r, ‖v l r‖ ^ 2

theorem energy_nonneg (v : L → R → ℂ) : 0 ≤ energy v := by
  unfold energy
  positivity

def raw (e : Encoders n L R X Y U V) (x y : Word n) (v : L → R → ℂ) :
    Wave (X × Y) (U × V) :=
  fun s t u => pair (e.a x) (e.b y) v (s,t.1,u.1) (t.2,u.2)

variable (e : Encoders n L R X Y U V) (x y : Word n) (d : Decoder (U × V))

theorem raw_mass (v : L → R → ℂ) : mass (raw e x y v) = energy v := by
  refine Eq.trans ?_ (pair_preserves (e.a x) (e.b y) v)
  simp only [mass, raw, Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_comm

def test (v : L → R → ℂ) : ℝ := score (raw e x y v) d

theorem test_le (v : L → R → ℂ) : test e x y d v ≤ energy v :=
  (score_le_mass _ _).trans_eq (raw_mass e x y v)

theorem test_scale (v : L → R → ℂ) (c : ℂ) :
    test e x y d (fun i j => c * v i j) = ‖c‖ ^ 2 * test e x y d v := by
  have move {T : Type} [Fintype T] (f g : T → ℂ) :
      (∑ i, f i * (c * g i)) = c * ∑ i, f i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [test, score, raw, pair, move, ← mul_sum, norm_mul, mul_pow, mul_div_assoc]

private theorem diff_sq (v w : ℂ) {t : ℝ} (ht : 0 < t) :
    t * (‖v‖ ^ 2 - ‖w‖ ^ 2) ≤ t ^ 2 * ‖v‖ ^ 2 + ‖v - w‖ ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (norm_sub_norm_le v w)
    (show 0 ≤ 2 * t * ‖v‖ by positivity)
  have h₂ := mul_nonneg ht.le (sq_nonneg (‖v‖ - ‖w‖))
  linarith only [h₁,h₂,sq_nonneg (t * ‖v‖ - ‖v - w‖)]

theorem score_diff (v w : Wave X Y) (b : Decoder Y) {t : ℝ} (ht : 0 < t) :
    t * (score v b - score w b) ≤ t ^ 2 * score v b + score (v - w) b := by
  unfold score
  simp only [← sub_div, ← mul_div_assoc, ← add_div, Pi.sub_apply, mul_sub, sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  conv_rhs => rhs; simp only [sum_sub_distrib]
  exact diff_sq _ _ ht

theorem test_diff (v w : L → R → ℂ) {t : ℝ} (ht : 0 < t) :
    t * (test e x y d v - test e x y d w) ≤ t ^ 2 * energy v + energy (v - w) := by
  have he : raw e x y v - raw e x y w = raw e x y (v - w) := by
    funext s i j
    simp only [raw, pair, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have h := score_diff (raw e x y v) (raw e x y w) d ht
  rw [he] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (test_le e x y d v) (sq_nonneg _))
    (test_le e x y d (v - w)))

end
end Compression
end QuantumCDS
