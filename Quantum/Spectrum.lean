import Quantum.Interfaces

/-!
# Spectra of the shared state and its marginals

The hidden choice of pure state gives a positive trace-one matrix. Tracing
out either participant preserves both properties, so each spectrum is a
probability law.
-/

namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

theorem density_psd (w : Source L R) : w.density.PosSemidef := by
  let v : Fin w.count → L × R → ℂ := fun i z => (w.state i).amp z.1 z.2
  have he : w.density = ∑ i, w.p i • vecMulVec (v i) (star (v i)) := by
    ext x y
    simp only [Source.density, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, mul_assoc, v]
  rw [he]
  exact posSemidef_sum _ fun i _ =>
    (posSemidef_vecMulVec_self_star _).smul (w.nonneg i)

theorem density_trace (w : Source L R) : w.density.trace = 1 := by
  unfold Matrix.trace
  simp only [diag_apply, Source.density]
  rw [sum_comm]
  calc
    _ = ∑ i, (w.p i : ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← mul_sum, ← Complex.ofReal_sum, (w.state i).normalized, Complex.ofReal_one, mul_one]
    _ = 1 := by rw [← Complex.ofReal_sum, w.total, Complex.ofReal_one]

theorem left_psd (w : Source L R) : (left w).PosSemidef := by
  have he : left w = ∑ r : R, w.density.submatrix (fun i => (i,r)) (fun i => (i,r)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem right_psd (w : Source L R) : (right w).PosSemidef := by
  have he : right w = ∑ l : L, w.density.submatrix (fun i => (l,i)) (fun i => (l,i)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem left_trace (w : Source L R) : (left w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem right_trace (w : Source L R) : (right w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type_right] at h
  exact h

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

theorem spectrum_mem (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i : I) :
    hp.isHermitian.eigenvalues i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hp.eigenvalues_nonneg i,
    (single_le_sum (f := hp.isHermitian.eigenvalues) (fun j _ => hp.eigenvalues_nonneg j)
      (mem_univ i)).trans_eq (spectrum_sum hp ht)⟩

theorem entropy_eq (hp : ρ.PosSemidef) :
    entropy ρ = ∑ i, hp.isHermitian.eigenvalues i *
      (-Real.logb 2 (hp.isHermitian.eigenvalues i)) := by
  rw [entropy, dite_eq_left hp.isHermitian]
  simp only [mul_neg]

theorem entropy_term_nonneg (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i : I) :
    0 ≤ hp.isHermitian.eigenvalues i * (-Real.logb 2 (hp.isHermitian.eigenvalues i)) := by
  obtain ⟨h0,h1⟩ := spectrum_mem hp ht i
  exact mul_nonneg h0 (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) h0 h1))

theorem entropy_nonneg (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : 0 ≤ entropy ρ := by
  rw [entropy_eq hp]
  exact sum_nonneg fun i _ => entropy_term_nonneg hp ht i

theorem left_entropy_nonneg [DecidableEq L] (w : Source L R) : 0 ≤ entropy (left w) :=
  entropy_nonneg (left_psd w) (left_trace w)

theorem right_entropy_nonneg [DecidableEq R] (w : Source L R) : 0 ≤ entropy (right w) :=
  entropy_nonneg (right_psd w) (right_trace w)

end QuantumCDS
