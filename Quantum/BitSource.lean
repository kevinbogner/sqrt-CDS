import Quantum.BitEntropy

/-!
# Shared selector for a secret bit

Each sender receives one half of a new Bell pair. The source weights stay
unchanged. Tracing out the other side gives two equal diagonal blocks.
-/
namespace QuantumCDS.Selector
open Finset
noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

def coeff : ℂ := ↑(Real.sqrt (1/2))

theorem coeff_norm : ‖coeff‖ ^ 2 = 1/2 := by
  rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private theorem coeff_sq : coeff * star coeff = 2⁻¹ := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, coeff_norm]
  norm_num

def attach (v : Pure L R) : Pure (L × Q) (R × Q) where
  amp l r := if l.2 = r.2 then coeff * v.amp l.1 r.1 else 0
  normalized := by
    simp only [Fintype.sum_prod_type, apply_ite (fun x : ℂ => ‖x‖), norm_zero, ite_pow,
      zero_pow (by decide : 2 ≠ 0), Fintype.sum_ite_eq, norm_mul, mul_pow, coeff_norm]
    simp only [Q, Fin.sum_univ_two, ← mul_sum, sum_add_distrib, v.normalized]
    ring

def source (w : Source L R) : Source (L × Q) (R × Q) where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state i := attach (w.state i)

theorem density_source (w : Source L R) (i j : L) (k l : R) (s t u v : Q) :
    (source w).density ((i,s),(k,t)) ((j,u),(l,v)) =
      if s = t ∧ u = v then (2 : ℂ)⁻¹ * w.density (i,k) (j,l) else 0 := by
  by_cases hs : s = t
  · by_cases hu : u = v
    · simp only [Source.density, source, attach, hs, hu, and_self, ↓reduceIte,
        star_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← coeff_sq]
      ring
    · simp [Source.density, source, attach, hu]
  · simp [Source.density, source, attach, hs]

theorem left_source (w : Source L R) : left (source w) = duplicate (left w) := by
  ext ⟨i,s⟩ ⟨j,u⟩
  simp only [left, duplicate, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, density_source]
  by_cases hs : s = u
  · subst u
    simp [mul_sum]
  · have h (t : Q) : ¬ (s = t ∧ u = t) := fun h => hs (h.1.trans h.2.symm)
    simp [hs, h]

theorem right_source (w : Source L R) : right (source w) = duplicate (right w) := by
  ext ⟨i,s⟩ ⟨j,u⟩
  simp only [right, duplicate, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, density_source]
  by_cases hs : s = u
  · subst u
    simp [mul_sum]
  · have h (t : Q) : ¬ (t = s ∧ t = u) := fun h => hs (h.1.symm.trans h.2)
    simp [hs, h]

theorem shared_source [DecidableEq L] [DecidableEq R] (w : Source L R) :
    shared (source w) = shared w + 1 := by
  rw [shared, shared, left_source, right_source,
    entropy_duplicate (left_psd w) (left_trace w),
    entropy_duplicate (right_psd w) (right_trace w), min_add_add_right]

end
end QuantumCDS.Selector
