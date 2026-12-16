import Quantum.FlatCopies

/-!
# Comparing copied and original scores

Use a second label controlled by the discarded index for comparison.
It does not affect the original decoder. On all pairs where the two
label vectors agree, the comparison and dephased states coincide.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


def disagree (z w : T → ℂ) : ℝ := by
  classical
  exact if z = w then 0 else 1

theorem agree (z : T → ℂ) : disagree z z = 0 := by simp [disagree]

theorem disagree_range (z w : T → ℂ) : disagree z w ∈ Set.Icc (0:ℝ) 1 := by
  unfold disagree
  split <;> simp

theorem label_error {z w : T → ℂ} (hz : ∑ t, ‖z t‖ ^ 2 = 1) (hw : ∑ t, ‖w t‖ ^ 2 = 1) :
    (∑ t, ‖z t - w t‖ ^ 2) ≤ 4 * disagree z w := by
  unfold disagree
  split
  · next h => simp [h]
  · calc
      _ ≤ ∑ t, 2 * ‖z t‖^2 + ∑ t, 2 * ‖w t‖^2 := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun t _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
        nlinarith [sq_nonneg (‖z t‖ - ‖w t‖)]
      _ = _ := by rw [← mul_sum, ← mul_sum,hz,hw]; norm_num

def shadow (z : X → T → ℂ) (v : Wave X U) : Wave (X × T) U :=
  fun s x u => z x.1 x.2 * v s x.1 u

theorem shadow_mass {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) (v : Wave X U) :
    mass (shadow z v) = mass v := by
  simp only [mass, shadow, Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, ← sum_mul,
    hz, one_mul]

theorem shadow_value {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) (v : Wave X U) :
    value (shadow z v) = value v := by
  suffices h : score (shadow z v) = score v from by rw [value, value, h]
  funext b
  have he (x : X) (t : T) (j : b.Env) :
      (∑ s, ∑ u, b.op.amp (s,j) u * shadow z v s (x,t) u) =
      z x t * ∑ s, ∑ u, b.op.amp (s,j) u * v s x u := by
    simp only [shadow, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [score, Fintype.sum_prod_type, he, norm_mul, mul_pow, ← mul_sum, ← sum_mul,
    hz, one_mul]

namespace Split
variable (d : Split U A T)

def error (z : X → T → ℂ) (v : Wave X U) :=
  ∑ s, ∑ x, ∑ u, disagree (d.z u) (z x) * ‖v s x u‖ ^ 2

omit [Fintype A] in
theorem shadow_error {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) (v : Wave X U) :
    mass (shadow z v - d.smear v) ≤ 4 * d.error z v := by
  simp only [mass, shadow, smear, Pi.sub_apply, Fintype.sum_prod_type, error, mul_sum]
  refine sum_le_sum fun s _ => sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  simp only [← sub_mul, norm_mul, mul_pow, ← sum_mul, ← mul_assoc, norm_sub_rev (z x _)]
  exact mul_le_mul_of_nonneg_right (label_error (d.unit u) (hz x)) (by positivity)

theorem copy_close [DecidableEq T] {z : X → T → ℂ} (hz : ∀ x, ∑ t, ‖z x t‖ ^ 2 = 1)
    {v : Wave X U} (hv : mass v = 1) {η : ℝ} (hη : 0 < η) (he : d.error z v ≤ η ^ 2 / 16) :
    |value (d.copy v) - value v| ≤ η := by
  have h := transfer (v := shadow z v) (w := d.smear v) ((shadow_mass hz v).trans hv) hη
    ((d.shadow_error hz v).trans (by linarith))
  rw [shadow_value hz] at h
  exact abs_sub_le_iff.mpr ⟨by linarith [d.copy_upper v], by linarith [d.copy_lower v]⟩

def risk (z : X → T → ℂ) (f : Frame I S U X) (g : Frame I J V Y) :=
  ∑ u, ∑ x, disagree (d.z u) (z x) * edge f g u x

omit [Fintype A] in
theorem risk_eq (z : X → T → ℂ) (f : Frame I S U X) {g : Word n → Frame I J V Y}
    (hg : Consistent g) (p q : Word n) : d.risk z f (g p) = d.risk z f (g q) := by
  rw [risk, risk, edge_eq f hg p q]

omit [Fintype A] in
theorem risk_left (z : X → T → ℂ) (f : Frame I Q U X) (g : Frame I Unit V Y) :
    (∑ s, ∑ p, ∑ q, disagree (d.z q.1) (z p.1) * ‖join f g s p q‖ ^ 2) =
      d.risk z f g := by
  simp only [risk, edge, energy, join, Fintype.sum_prod_type, Fintype.sum_unique,
    mul_comm (g _ _ _ _), mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

omit [Fintype A] in
theorem risk_right (z : X → T → ℂ) (f : Frame I Unit U X) (g : Frame I Q V Y) :
    (∑ s, ∑ p, ∑ q, disagree (d.z q.2) (z p.2) * ‖join g f s p q‖ ^ 2) =
      d.risk z f g := by
  simp only [risk, edge, energy, join, Fintype.sum_prod_type, Fintype.sum_unique, mul_sum]
  conv_lhs =>
    arg 2; ext s; arg 2; ext y; arg 2; ext x; rw [sum_comm]
  conv_lhs =>
    arg 2; ext s; arg 2; ext y; rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

omit [Fintype A] [Fintype B] in
theorem pair_error (b : Split V B H) (z : X → T → ℂ) (w : Y → H → ℂ)
    (f : Frame I Q U X) (g : Frame I Unit V Y) :
    (d.prod b).error (fun p t => z p.1 t.1 * w p.2 t.2) (join f g) ≤
      d.risk z f g + b.risk w g f := by
  rw [← risk_left, ← risk_right]
  simp only [error, ← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : (d.prod b).z q = fun t => d.z q.1 t.1 * b.z q.2 t.2 := rfl
  rw [he]
  by_cases h : d.z q.1 = z p.1
  · by_cases h' : b.z q.2 = w p.2
    · simp [h,h',agree]
    · refine (disagree_range _ _).2.trans ?_
      simp [disagree,h',h]
  · refine (disagree_range _ _).2.trans ?_
    have ht : disagree (d.z q.1) (z p.1) = 1 := by simp [disagree,h]
    rw [ht]
    exact le_add_of_nonneg_right (disagree_range _ _).1

end Split

end
end QuantumCDS.Flat
