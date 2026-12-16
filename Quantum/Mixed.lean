import Quantum.DecodedMatrix

/-!
# Mixed reference inputs

A pure state can be a singleton ensemble. In the converse direction
each binary test is linear in the ensemble and absolute value is convex.
The trace duality theorem is applied to normalized output matrices.
-/
namespace QuantumCDS
open Finset Matrix Choi
open scoped ComplexOrder
noncomputable section

variable {Z Y L R I : Type} [Fintype Z] [Fintype Y] [Fintype L] [Fintype R] [Fintype I]

theorem mixture_density (w : Source L R) (A : Fin w.count → Matrix I I ℂ)
    (h : ∀ i, density (A i)) : density (∑ i, w.p i • A i) := by
  refine ⟨posSemidef_sum _ fun i _ => (h i).1.smul (w.nonneg i), ?_⟩
  rw [trace_sum]
  simp only [trace_smul, fun i => (h i).2, Complex.real_smul, mul_one, ← Complex.ofReal_sum,
    w.total, Complex.ofReal_one]

theorem mixture_pair (w : Source L R) (A : Fin w.count → Matrix I I ℂ) (F : Matrix I I ℂ) :
    pair (∑ i, w.p i • A i) F = ∑ i, w.p i * pair (A i) F := by
  simp only [pair, Matrix.sum_mul, trace_sum, Complex.re_sum, Matrix.smul_mul, trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]

variable [DecidableEq Z] [DecidableEq Y]

theorem mixed_close_iff (A B : (Z → Q → ℂ) → Matrix (Z × Y) (Z × Y) ℂ)
    (ha : ∀ ξ, (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1 → density (A ξ))
    (hb : ∀ ξ, (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1 → density (B ξ)) (ε : ℝ) :
    mixedClose A B ε ↔ ∀ ξ, (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1 → ∀ h : Effect Z Y,
      2 * |pair (A ξ) h.matrix - pair (B ξ) h.matrix| ≤ ε := by
  constructor
  · intro hm ξ hξ h
    have hu := hm (Source.pure ⟨ξ, hξ⟩)
    change nuclear ((∑ _ : Fin 1, (1:ℝ) • A ξ) - (∑ _ : Fin 1, (1:ℝ) • B ξ)) ≤ ε at hu
    simp only [Fintype.sum_unique, one_smul] at hu
    have hv := (trace_duality Z Y _ _ (ha ξ hξ).1.isHermitian (hb ξ hξ).1.isHermitian
      ((ha ξ hξ).2.trans (hb ξ hξ).2.symm) ε).mp hu h
    rw [← pair_sub]
    exact hv
  · intro h τ
    have hu := mixture_density τ (fun i => A (τ.state i).amp)
      (fun i => ha _ (τ.state i).normalized)
    have hv := mixture_density τ (fun i => B (τ.state i).amp)
      (fun i => hb _ (τ.state i).normalized)
    apply (trace_duality Z Y _ _ hu.1.isHermitian hv.1.isHermitian
      (hu.2.trans hv.2.symm) ε).mpr
    intro t
    change 2 * |pair (averageState τ A - averageState τ B) t.matrix| ≤ ε
    rw [pair_sub, averageState, averageState, mixture_pair, mixture_pair, ← sum_sub_distrib]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, τ.p i * ε := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (τ.nonneg i), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h _ (τ.state i).normalized t) (τ.nonneg i)
      _ = ε := by rw [← Finset.sum_mul, τ.total, one_mul]

end
end QuantumCDS
