import Quantum.FlatAxes

/-!
# Weighted tails at a local encoder

The joint squared amplitude on each row-column pair is controlled by the
local squared amplitude. Orthogonality gives a bound in either direction
after dividing by the row or column weight.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


theorem bessel {f : Frame I S U X} (hf : Rows f) (i : I) (s : S) (x : X) :
    (∑ u, ‖f i s u x‖ ^ 2 / weight f u) ≤ 1 := by
  classical
  let k := fun (p : I × S × X) (u : U) => f p.1 p.2.1 u p.2.2 / (Real.sqrt (weight f u) : ℂ)
  have hc : Output.Contractive k := by
    intro c
    simp only [k, Fintype.sum_prod_type, div_mul_eq_mul_div, mul_div_assoc]
    rw [hf (fun u => c u / (Real.sqrt (weight f u) : ℂ))]
    refine sum_le_sum fun u _ => ?_
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (weight_nonneg f u), ← mul_div_assoc, mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)
  have h := hc.adjoint (fun p => if p = (i,s,x) then 1 else 0)
  simpa [k, apply_ite (fun x : ℂ => ‖x‖ ^ 2), norm_div, div_pow,
    Real.sq_sqrt (weight_nonneg f _)] using h

theorem finite_cauchy (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ z) 2) ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => ‖z i‖)

theorem thin_energy {g : Frame I T V Y} (hg : Thin g) (c : I → ℂ) :
    energy g c ≤ (Fintype.card I : ℝ) * ∑ i, ‖c i‖ ^ 2 := by
  calc
    _ ≤ ∑ t, ∑ v, ∑ y, (Fintype.card I : ℝ) * ∑ i, ‖g i t v y * c i‖ ^ 2 :=
      sum_le_sum fun t _ => sum_le_sum fun v _ => sum_le_sum fun y _ => finite_cauchy _
    _ ≤ _ := by
      simp only [← mul_sum, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      conv_lhs =>
        arg 2; ext t
        arg 2; ext v; rw [sum_comm]
      conv_lhs =>
        arg 2; ext t; rw [sum_comm]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      simp only [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (hg i)

omit [Fintype U] [Fintype X] in
theorem edge_dom (f : Frame I S U X) {g : Frame I T V Y} (hg : Thin g) (u : U) (x : X) :
    edge f g u x ≤ (Fintype.card I : ℝ) * ∑ i, ∑ s, ‖f i s u x‖ ^ 2 := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun _ _ => thin_energy hg _

omit [Fintype U] [Fintype X] in
theorem edge_nonneg (f : Frame I S U X) (g : Frame I T V Y) (u : U) (x : X) :
    0 ≤ edge f g u x := by
  simp only [edge, energy]
  positivity

omit [Fintype U] in
theorem edge_zero (f : Frame I S U X) {g : Frame I T V Y} (hg : Thin g)
    (u : U) (x : X) (h : weight f u = 0) : edge f g u x = 0 := by
  refine le_antisymm ((edge_dom f hg u x).trans ?_) (edge_nonneg _ _ _ _)
  suffices hh : (∑ i, ∑ s, ‖f i s u x‖ ^ 2) ≤ weight f u by
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) _)).trans (by rw [h, mul_zero])
  exact sum_le_sum fun i _ => sum_le_sum fun s _ =>
    single_le_sum (f := fun t => ‖f i s u t‖ ^ 2) (fun _ _ => by positivity) (mem_univ x)

theorem edge_row {f : Frame I S U X} (hf : Rows f) {g : Frame I T V Y} (hg : Thin g)
    (hs : Fintype.card S ≤ 2) (x : X) :
    ∑ u, edge f g u x / weight f u ≤ 2 * (Fintype.card I : ℝ)^2 := by
  calc
    _ ≤ ∑ u, ((Fintype.card I : ℝ) * ∑ i, ∑ s, ‖f i s u x‖ ^ 2) / weight f u :=
      sum_le_sum fun u _ => div_le_div_of_nonneg_right (edge_dom f hg u x) (weight_nonneg f u)
    _ = (Fintype.card I : ℝ) * ∑ i, ∑ s, ∑ u, ‖f i s u x‖ ^ 2 / weight f u := by
      simp only [mul_div_assoc, sum_div, ← mul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ (Fintype.card I : ℝ) * ∑ _i : I, ∑ _s : S, (1:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun s _ => bessel hf i s x)
        (by positivity)
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [← mul_assoc, mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

omit [Fintype U] [Fintype X] in
theorem edge_flip (f : Frame I S U X) (g : Frame I T V Y) (u : U) (x : X) :
    edge (across f) g x u = edge f g u x := rfl

end
end QuantumCDS.Flat
