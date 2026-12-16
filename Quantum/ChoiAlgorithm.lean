import Quantum.ChoiApprox
import Quantum.ChoiLipschitz
import Quantum.ChoiStep
import Quantum.ChoiRepair

/-!
# Approximating the repaired last iterate

The entire finite calculation can be approximated uniformly in operator
norm. Pairing its result with a positive input charges only the trace.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Approx

theorem lifted {F : Family} (hf : Approx F)
    (hh : ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K), Box Z → (F K Z).IsHermitian)
    (f : ℝ → ℝ) (hc : Continuous f) :
    Approx (fun K _ _ Z => lift (cfc f (marginal (F K Z)))) := by
  intro ε hε
  obtain ⟨p,hp⟩ := hf.lift_marginal.functional
    (fun K _ _ Z hz => lift_hermitian (marginal_hermitian (hh K Z hz))) f hc ε hε
  refine ⟨p,fun K _ _ Z hz => ?_⟩
  change ‖Expr.run Z p - lift (cfc f (marginal (F K Z)))‖ ≤ ε
  rw [lift_cfc hc (marginal_hermitian (hh K Z hz)).isSelfAdjoint]
  exact hp K Z hz

theorem steps (c : ℝ) (m : ℕ) : Approx (fun _ _ _ Z => iterate c Z m) := by
  induction m with
  | zero => simpa only [zero_smul,iterate] using unit.scale 0
  | succ m ih =>
    have h := ih.lifted (fun _ _ _ _ hz =>
      (iterate_box c hz.1.posSemidef.isHermitian m).1.posSemidef.isHermitian)
      (fun x => max (x-1) 0) (by fun_prop)
    have hg := (input.scale (1/2)).sub (h.scale (2*c))
    exact (ih.add (hg.scale (4*c)⁻¹)).functional (fun _ _ _ _ hz =>
      step_input c hz.1.posSemidef.isHermitian (iterate_box c hz.1.posSemidef.isHermitian m))
      (fun x => min 2 (max x 0)) (by fun_prop)

theorem repaired (c : ℝ) (m : ℕ) : Approx (fun _ _ _ Z => repair (iterate c Z m)) := by
  have h := (steps c m).lifted (fun _ _ _ _ hz =>
    (iterate_box c hz.1.posSemidef.isHermitian m).1.posSemidef.isHermitian)
    (fun x => max 0 (min 1 (2-x))) (by fun_prop)
  exact (h.mul (steps c m)).mul h

end Approx

variable {K : Type} [Fintype K] [DecidableEq K]

theorem nuclear_of_nonneg {A : Matrix K K ℂ} (ha : 0 ≤ A) : nuclear A = A.trace.re := by
  let U := (ha.posSemidef.isHermitian.eigenvectorUnitary : Matrix K K ℂ)
  let d := ha.posSemidef.isHermitian.eigenvalues
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hu' : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he : A = U * Loss.D d * Uᴴ := by
    have h := ha.posSemidef.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hgram : (A*U)ᴴ * (A*U) = Loss.D (fun i => d i^2) := by
    have huA : A*U = U * Loss.D d := by rw [he,mul_assoc,hu',mul_one]
    rw [huA,conjTranspose_mul,Loss.D_star,mul_assoc,← mul_assoc Uᴴ,hu',one_mul,Loss.D_mul]
    simp only [pow_two]
  have h := Loss.sum_singular_of_gram hu ha.posSemidef.eigenvalues_nonneg hgram id
  rw [nuclear, ha.posSemidef.isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum]
  exact h.trans (Finset.sum_congr rfl fun _ _ => rfl)

theorem eval_error {Z W Y : Op K} {ξ : ℝ} (hz : 0 ≤ Z) (h : ‖W-Y‖ ≤ ξ) :
    |eval Z W - eval Z Y| ≤ ξ * Z.trace.re / 2 := by
  have hh := abs_pair_nuclear (W-Y) Z
  rw [nuclear_of_nonneg hz, pair_comm, pair_sub'] at hh
  change |pair Z W/2 - pair Z Y/2| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_right h (Complex.le_def.mp hz.posSemidef.trace_nonneg).1))
    (by norm_num)

end
end QuantumCDS.Choi
