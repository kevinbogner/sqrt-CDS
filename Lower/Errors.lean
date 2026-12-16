import Lower.Clipping
import Lower.Means

/-! A randomized decoder distinguishes the two transcript laws on true
inputs. On false inputs a common simulator bounds their distance. -/
namespace ExplicitCDS
open Finset

namespace Scheme
variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B) {e d : ℝ}

/-- The overlap of the transcript laws is at most the sum of the two
decoding errors, even when the referee randomizes. -/
theorem distance_of_decoder (x y : Word n) (zero : A × B → ℝ)
    (hz : ∀ z, zero z ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : 1 - e ≤ ∑ z, p.transcript x y false z * zero z)
    (h₁ : (∑ z, p.transcript x y true z * zero z) ≤ e) :
    1 - 2*e ≤ p.distance x y := by
  have hover : p.common x y ≤
      ∑ z, (p.transcript x y false z * (1 - zero z) + p.transcript x y true z * zero z) := by
    refine sum_le_sum fun z _ => ?_
    have h := add_le_add
      (mul_le_mul_of_nonneg_right
        (min_le_left (p.transcript x y false z) (p.transcript x y true z))
        (sub_nonneg.mpr (hz z).2))
      (mul_le_mul_of_nonneg_right
        (min_le_right (p.transcript x y false z) (p.transcript x y true z)) (hz z).1)
    simpa only [mul_sub, mul_one, sub_add_cancel] using h
  simp only [common_eq, sum_add_distrib, mul_sub, mul_one, sum_sub_distrib,
    transcript_total] at hover
  linarith

theorem distance_of_simulator (x y : Word n) (sim : Law (A × B))
    (hs : ∀ s, (∑ z, |p.transcript x y s z - sim.mass z|) / 2 ≤ d) :
    p.distance x y ≤ 2*d := by
  have h : (∑ z, |p.transcript x y false z - p.transcript x y true z|) ≤
      ∑ z, (|p.transcript x y false z - sim.mass z| +
        |p.transcript x y true z - sim.mass z|) := by
    refine sum_le_sum fun z _ => ?_
    rw [abs_sub_comm (p.transcript x y true z)]
    exact abs_sub_le _ _ _
  rw [sum_add_distrib] at h
  unfold distance
  linarith [hs false, hs true]

theorem gap_of_errors (hp : p.Errors e d) (hn : 1 ≤ n) :
    1 - 2*e - 2*d ≤ classMean true p.distance - classMean false p.distance := by
  obtain ⟨⟨zero, hz, hdec⟩, hsim⟩ := hp
  refine sub_le_sub (mean_lower hn ?_) (mean_upper hn ?_)
  · intro x y hxy
    exact p.distance_of_decoder x y (zero x y) (hz x y)
      (hdec x y hxy).1 (hdec x y hxy).2
  · intro x y hxy
    obtain ⟨sim, hs⟩ := hsim x y hxy
    exact p.distance_of_simulator x y sim hs

end Scheme

theorem fixed_of_information (h : InformationBound) : FixedErrorBound := by
  intro e d he hd hed
  obtain ⟨c, hc, n₀, hbound⟩ := h (1 - 2*e - 2*d) (by linarith) (by linarith)
  refine ⟨c, hc, max 1 n₀, ?_⟩
  intro n hn R A B _ _ _ p hp
  obtain ⟨hn₁, hn₀⟩ := max_le_iff.mp hn
  exact hbound n hn₀ R A B p (p.gap_of_errors hp hn₁)

theorem imperfect_of_information (h : InformationBound) : ClassicalLowerBound := by
  obtain ⟨c, hc, n₀, hbound⟩ := fixed_of_information h (1/10) (1/10)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn R A B _ _ _ p hp
  exact (hbound n hn R A B p hp).2

end ExplicitCDS
