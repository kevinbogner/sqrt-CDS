import Quantum.Diagonal

/-!
# Every finite density matrix has a source ensemble

The columns of an eigenbasis are normalized even for zero eigenvalues.
The corresponding eigenvalues supply the probabilities. This avoids
division by the norm of a potentially zero column of a square root.
-/
namespace QuantumCDS
open Matrix Finset
open scoped ComplexOrder

theorem source_of_density {L R : Type} [Fintype L] [Fintype R]
    {ρ : Matrix (L × R) (L × R) ℂ} (h : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ w : Source L R, w.density = ρ := by
  classical
  have hf := density.frame (P := ρ) ⟨h,ht⟩
  let p := h.isHermitian.eigenvalues
  obtain ⟨U,hU,_,he⟩ := hf.gram
  have hu (i : L × R) : (∑ l, ∑ r, ‖U (l,r) i‖ ^ 2) = 1 := by
    have hh := congrFun (congrFun hU i) i
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply_eq,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum] at hh
    rw [Fintype.sum_prod_type] at hh
    apply Complex.ofReal_injective
    exact hh
  let e := (Fintype.equivFin (L × R)).symm
  let w : Source L R :=
    ⟨_, p ∘ e, fun i => hf.nn (e i), (e.sum_comp p).trans hf.sum,
      fun i => ⟨fun l r => U (l,r) (e i), hu (e i)⟩⟩
  refine ⟨w,?_⟩
  ext i j
  calc
    _ = ∑ k, (p k : ℂ) * U i k * star (U j k) :=
      e.sum_comp (fun k => (p k : ℂ) * U i k * star (U j k))
    _ = _ := by
      conv_rhs => rw [he, Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [Loss.D,mul_diagonal,conjTranspose_apply,mul_comm (p k : ℂ)]

end QuantumCDS
