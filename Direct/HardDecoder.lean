import Direct.Defs

/-! Bell recovery from a diagonal table. A decoder reads the index
and prepares whichever of the two bits has larger conditional mass. -/
namespace ExplicitCDS.Direct.Diag
open Finset QuantumCDS
open scoped ComplexOrder
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

def state (p : K → Q → ℝ) : Matrix ((Q × K) × Unit) ((Q × K) × Unit) ℂ :=
  Matrix.diagonal fun i => p i.1.2 i.1.1

theorem state_density (p : K → Q → ℝ) (hp : ∀ i s, 0 ≤ p i s)
    (ht : ∑ i, (p i 0 + p i 1) = 1) : density (state p) := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    simp [Complex.le_def, hp]
  · rw [state, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_prod_type_right, Q, Fin.sum_univ_two,
      ← Complex.ofReal_sum]
    exact_mod_cast ht

private def pick (p : K → Q → ℝ) (i : K) : Q := if p i 1 ≤ p i 0 then 0 else 1

private abbrev read (p : K → Q → ℝ) : Decoder (K × Unit) where
  Env := K
  op :=
    { amp := fun sj i => if sj.2 = i.1 ∧ sj.1 = pick p i.1 then 1 else 0
      preserves := by
        intro v
        simp [Fintype.sum_prod_type_right, ite_and, ite_mul]
        refine sum_congr rfl fun i _ => ?_
        generalize pick p i = s
        fin_cases s <;> simp }

private theorem expansion (p : K → Q → ℝ) (d : Decoder (K × Unit)) :
    response (state p) d =
      (∑ i, ∑ s, p i s * ∑ j : d.Env, ‖d.op.amp (s,j) (i,())‖ ^ 2) / 2 := by
  simp only [response, state, Matrix.diagonal_apply, Prod.mk.injEq, Fintype.sum_prod_type,
    Fintype.sum_unique, and_true, ite_and, mul_ite, mul_zero, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq, Complex.re_sum]
  simp only [Finset.mul_sum]
  congr 1
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext s; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm _ ((p i s) : ℂ), mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem column (d : Decoder (K × Unit)) (i : K) :
    (∑ s, ∑ j : d.Env, ‖d.op.amp (s,j) (i,())‖ ^ 2) = 1 := by
  have hh := d.op.preserves (fun u => if u = (i,()) then 1 else 0)
  simp [mul_ite, apply_ite (fun x : ℂ => ‖x‖), ite_pow] at hh
  simpa [Fintype.sum_prod_type] using hh

theorem state_best (p : K → Q → ℝ) :
    best (state p) = (∑ i, max (p i 0) (p i 1)) / 2 := by
  have hub (d : Decoder (K × Unit)) :
      response (state p) d ≤ (∑ i, max (p i 0) (p i 1)) / 2 := by
    rw [expansion]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun i _ => ?_
    conv_rhs => rw [← mul_one (max _ _), ← column d i, Finset.mul_sum]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    fin_cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hat : response (state p) (read p) = (∑ i, max (p i 0) (p i 1)) / 2 := by
    rw [expansion]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [read, ite_and, apply_ite (fun x : ℂ => ‖x‖), norm_one, norm_zero,
      ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    by_cases h : p i 1 ≤ p i 0
    · simp [pick,h]
    · simp [pick,h,max_eq_right (le_of_not_ge h)]
  exact le_antisymm (csSup_le ⟨_,read p,rfl⟩ (by rintro _ ⟨d,rfl⟩; exact hub d))
    (hat ▸ le_csSup (show BddAbove (Set.range (response (state p))) from
      ⟨_,by rintro _ ⟨d,rfl⟩; exact hub d⟩) (Set.mem_range_self (read p)))

end
end ExplicitCDS.Direct.Diag
