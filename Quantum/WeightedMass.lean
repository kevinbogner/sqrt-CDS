import Quantum.Tests
import Quantum.Helstrom

/-!
# Optimal test for the weighted difference

The spectral projector onto the positive eigenspace maximizes the
pairing over binary effects. The pencil can have nonzero trace.
-/
namespace QuantumCDS.Tests
noncomputable section
open Matrix Choi QuantumCDS.Uniform
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℂ} {t : ℝ}

namespace Weighted

omit [DecidableEq K] in
private theorem herm (ha : density A) (hb : density B) (t : ℝ) :
    (pencil A B t).IsHermitian :=
  ((ha.1.isHermitian.sub hb.1.isHermitian).smul
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (1/2:ℝ))).sub
    (((ha.1.isHermitian.add hb.1.isHermitian).smul
      (by simp [IsSelfAdjoint] : IsSelfAdjoint (1/2:ℝ))).smul
      (by simp [IsSelfAdjoint] : IsSelfAdjoint t))

theorem upper (ha : density A) (hb : density B) (t : ℝ) {F : Matrix K K ℂ}
    (hf : 0 ≤ F) (hf' : F ≤ 1) : pair (pencil A B t) F ≤ mass A B t := by
  let h := herm ha hb t
  let p := fun i => max (h.eigenvalues i) 0
  have hp := diag_nn h p (fun i => le_max_right _ _)
  have he : pencil A B t ≤ diagOf h p := by
    have hh := diag_nn h (fun i => p i - h.eigenvalues i)
      (fun _ => sub_nonneg.mpr (le_max_left _ _))
    apply le_trans (le_add_of_nonneg_right hh)
    conv_lhs => arg 1; rw [← diag_self h]
    rw [Uniform.diag_add]
    simp only [add_sub_cancel, le_refl]
  rw [pair_comm]
  refine (pair_mono hf he).trans ((pair_comm F _).trans_le ((pair_mono hp hf').trans_eq ?_))
  rw [pair_one, diag_trace, Complex.ofReal_re, mass, dite_eq_left h]

theorem attain (ha : density A) (hb : density B) (t : ℝ) :
    ∃ F : Matrix K K ℂ, 0 ≤ F ∧ F ≤ 1 ∧ pair (pencil A B t) F = mass A B t := by
  let h := herm ha hb t
  let f (i : K) : ℝ := if 0 < h.eigenvalues i then 1 else 0
  have hf (i : K) : f i ∈ Set.Icc (0:ℝ) 1 := by unfold f; split <;> simp
  refine ⟨diagOf h f, diag_nn h _ (fun i => (hf i).1), ?_, ?_⟩
  · have hn := diag_nn h (fun i => 1-f i) (fun i => sub_nonneg.mpr (hf i).2)
    apply le_trans (le_add_of_nonneg_right hn)
    rw [Uniform.diag_add]
    simpa only [add_sub_cancel] using (Uniform.diag_one h).le
  · have he : pencil A B t * diagOf h f = diagOf h (fun i => max (h.eigenvalues i) 0) := by
      conv_lhs => arg 1; rw [← diag_self h]
      rw [diag_mul]
      congr 1
      funext i
      unfold f
      split
      next h' => rw [mul_one, max_eq_left h'.le]
      next h' => rw [mul_zero, max_eq_right (not_lt.mp h')]
    rw [pair, he, diag_trace, Complex.ofReal_re, mass, dite_eq_left h]

end Weighted

theorem mass_le (ha : density A) (hb : density B) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    mass A B t ≤ (1-t)/2 := by
  obtain ⟨F,hF,hF',he⟩ := Weighted.attain ha hb t
  have hu := pair_mono ha.1.nonneg hF'
  rw [pair_one, ha.2, Complex.one_re] at hu
  have hl := pair_nonneg hb.1.nonneg hF
  rw [← he, pencil, diff, mid, pair_sub, pair_smul, pair_sub, pair_smul, pair_smul, pair_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hu), mul_nonneg ht.le hl]

end
end QuantumCDS.Tests
