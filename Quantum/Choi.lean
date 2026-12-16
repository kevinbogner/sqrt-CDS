import Quantum.ChoiOpt

/-!
# Operational decoders and the Choi optimization

Reshape a decoder isometry into one row per environment coordinate.
Its Gram matrix is positive with identity partial trace. Conversely,
complete any feasible operator to identity partial trace, then reshape
a Gram factor into a decoder isometry. The trace pairing with the Choi
matrix is the original Bell score.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {K E : Type} [Fintype K] [Fintype E]

private theorem sum_sq (v : K → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem sum_sq_mul (A : Matrix E K ℂ) (v : K → ℂ) :
    ((∑ i, ‖∑ j, A i j * v j‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (Aᴴ * A) *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact sum_sq (A *ᵥ v)

private def unstack (H : Matrix E (Q × K) ℂ) : Matrix (Q × E) K ℂ :=
  of fun i u => H i.2 (i.1,u)

omit [Fintype K] in
private theorem gram_unstack (H : Matrix E (Q × K) ℂ) :
    (unstack H)ᴴ * unstack H = marginal (Hᴴ * H) := by
  ext i j
  simp only [marginal_apply, Matrix.mul_apply, Fintype.sum_prod_type, unstack, of_apply,
    conjTranspose_apply]

def rows (d : Decoder K) : Matrix d.Env (Q × K) ℂ := of fun j i => d.op.amp (i.1,j) i.2

def choi (d : Decoder K) : Op K := (rows d)ᴴ * rows d

theorem choi_nonneg (d : Decoder K) : 0 ≤ choi d :=
  (posSemidef_conjTranspose_mul_self _).nonneg

variable [DecidableEq K]

theorem gram_iff (A : Matrix E K ℂ) :
    (∀ v : K → ℂ, ∑ i, ‖∑ j, A i j * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2) ↔ Aᴴ * A = 1 := by
  constructor
  · intro h
    have he (v : K → ℂ) : star v ⬝ᵥ (Aᴴ * A) *ᵥ v = star v ⬝ᵥ v := by
      rw [← sum_sq_mul, h v, sum_sq]
    have hp := (posSemidef_conjTranspose_mul_self A).isHermitian
    have hi := (PosSemidef.one (n := K) (R := ℂ)).isHermitian
    refine le_antisymm (posSemidef_iff_dotProduct_mulVec.mpr ⟨hi.sub hp, ?_⟩)
      (posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.sub hi, ?_⟩)
    all_goals
      intro v
      rw [sub_mulVec, dotProduct_sub, one_mulVec, he, sub_self]
  · intro h v
    apply Complex.ofReal_injective
    rw [sum_sq_mul, h, one_mulVec, sum_sq]

theorem choi_marginal (d : Decoder K) : marginal (choi d) = 1 := by
  rw [choi, ← gram_unstack]
  exact (gram_iff _).mp d.op.preserves

theorem choi_feasible (d : Decoder K) : Feasible (choi d) :=
  ⟨choi_nonneg d, (choi_marginal d).le⟩

theorem of_marginal {W : Op K} (hw : 0 ≤ W) (hm : marginal W = 1) :
    ∃ d : Decoder K, choi d = W := by
  obtain ⟨H, rfl⟩ := factor hw
  have hh := (gram_unstack H).trans hm
  let d : Decoder K := ⟨Q × K, ⟨unstack H, (gram_iff _).mpr hh⟩⟩
  exact ⟨d,rfl⟩

theorem Feasible.complete {W : Op K} (hw : Feasible W) :
    ∃ d : Decoder K, W ≤ choi d := by
  let Y := includeAt 0 (1 - marginal W)
  have hy : 0 ≤ Y := includeAt_nonneg _ (sub_nonneg.mpr hw.2)
  have hm : marginal (W + Y) = 1 := by
    rw [marginal_add, show marginal Y = _ from marginal_includeAt _ _, add_sub_cancel]
  obtain ⟨d,hd⟩ := of_marginal (add_nonneg hw.1 hy) hm
  exact ⟨d, hd.symm ▸ le_add_of_nonneg_right hy⟩

variable {A B : Type} [Fintype A] [Fintype B]

/-- Associate the message indices before computing the blocks. -/
def blocks (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) : Op (A × B) :=
  Matrix.reindex (Equiv.prodAssoc Q A B) (Equiv.prodAssoc Q A B) Z

omit [Fintype A] [Fintype B] in
theorem blocks_nonneg {Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ} (hz : 0 ≤ Z) :
    0 ≤ blocks Z := (hz.posSemidef.submatrix _).nonneg

theorem response_eq_eval (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ)
    (d : Decoder (A × B)) :
    response Z d = eval (blocks Z) (choi d) := by
  unfold response eval
  congr 2
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, choi, rows, of_apply,
    conjTranspose_apply, mul_sum, Fintype.sum_prod_type (α₁ := Q)]
  conv_rhs =>
    arg 2; ext s
    arg 2; ext u
    arg 2; ext t
    rw [sum_comm]
  conv_rhs =>
    arg 2; ext s
    arg 2; ext u
    rw [sum_comm]
  conv_rhs =>
    arg 2; ext s
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  change _ = Z ((s,u.1),u.2) ((t,v.1),v.2) * (star (d.op.amp (t,j) v) * d.op.amp (s,j) u)
  ring

variable [DecidableEq A] [DecidableEq B]

theorem response_le_opt (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ)
    (d : Decoder (A × B)) : response Z d ≤ opt (blocks Z) := by
  rw [response_eq_eval]
  exact eval_le_opt _ (choi_feasible d)

theorem best_eq_opt {Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ} (hz : 0 ≤ Z) :
    best Z = opt (blocks Z) := by
  obtain ⟨W,hw,he,_⟩ := optimal_exists (blocks Z)
  obtain ⟨d,hd⟩ := hw.complete
  have hu : ∀ r ∈ Set.range (response Z), r ≤ opt (blocks Z) := by
    rintro _ ⟨d',rfl⟩
    exact response_le_opt Z d'
  refine le_antisymm (csSup_le ⟨_, d, rfl⟩ hu)
    (le_trans ?_ (le_csSup ⟨_,hu⟩ (Set.mem_range_self d)))
  rw [response_eq_eval, ← he]
  exact eval_mono (blocks_nonneg hz) hd

end
end QuantumCDS.Choi
