import Quantum.GeometrySplit
import Quantum.GeometryWire

/-! # Restriction to a binary alphabet and the Euclidean error of the tile -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Real Matrix Finset
noncomputable section

variable {m q : ℕ} {I : Type} [Fintype I]

lemma binary_index (I : Type) [Fintype I] [Nonempty I] :
    ∃ (q : ℕ) (e : Word q → I), Function.Injective e ∧ Fintype.card I < 2^(q+1) ∧
      bits I ≤ q+1 := by
  let q := Nat.log 2 (Fintype.card I)
  have he : Fintype.card (Word q) ≤ Fintype.card I := by
    simpa [Word,q] using Nat.pow_log_le_self 2 (Fintype.card_pos (α := I)).ne'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hd : Fintype.card I < 2^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨q,e,e.injective,hd,(bits_le_iff _ _).mpr ?_⟩
  have h : (Fintype.card I : ℝ) ≤ 2^(q+1:ℕ) := by exact_mod_cast hd.le
  simpa only [← rpow_natCast, Nat.cast_add, Nat.cast_one] using h

omit [Fintype I] in
lemma energy_labelled (e : Word q → I) (J : MatrixTable m I) :
    Robust.energy (labelled e J) =
      ∑ x, ∑ y, ∑ i, ∑ j, ‖J x y (e i) (e j)‖^2 := by
  rw [Robust.energy,Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (x,y)]
  · simp [labelled,Fintype.sum_prod_type]
  · rintro ⟨a,b⟩ _ h
    have hh : ¬ (x=a ∧ y=b) := fun hx => h (Prod.ext hx.1.symm hx.2.symm)
    simp [labelled,hh]
  · simp

omit [Fintype I] in
lemma energy_on [DecidableEq I] (e : Word q → I) (he : Function.Injective e) (m : ℕ) :
    labelled e (fun x y : Word m => (walsh x y : ℂ) • 1) = ideal m q := by
  funext z
  simp only [labelled,ideal,Matrix.smul_apply,Matrix.one_apply,he.eq_iff,smul_eq_mul]
  split_ifs <;> simp_all

lemma energy_ideal (m q : ℕ) :
    Robust.energy (ideal m q) = ∑ _ : Word m, ∑ _ : Word m, (Fintype.card (Word q) : ℝ) := by
  rw [← energy_on id Function.injective_id m,energy_labelled]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  cases h : ip x y <;> simp [Matrix.one_apply,walsh,h,apply_ite norm,ite_pow]

lemma sum_inj {K : Type} [Fintype K] (e : K → I) (he : Function.Injective e)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ i, f (e i) ≤ ∑ j, f j := by
  classical
  rw [← sum_image he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j

lemma energy_bound (e : Word q → I) (he : Function.Injective e)
    (hd : Fintype.card I < 2^(q+1)) (F : MatrixTable m I)
    (hf : ∀ x y, (∑ i, ∑ j, ‖F x y i j‖^2) ≤ (Fintype.card I : ℝ)*(((2:ℝ)^40)⁻¹)^2) :
    Robust.energy (labelled e F) ≤ (((2:ℝ)^32)⁻¹)^2 * Robust.energy (ideal m q) := by
  have hc : (Fintype.card I : ℝ) ≤ (Fintype.card (Word q):ℝ)*2 := by
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [pow_succ] at hd
    exact_mod_cast hd.le
  rw [energy_labelled,energy_ideal,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := sum_inj e he (fun i => ∑ j, ‖F x y i j‖^2) (fun _ => by positivity)
  have hg (i : Word q) := sum_inj e he (fun j => ‖F x y (e i) j‖^2) (fun _ => sq_nonneg _)
  apply (sum_le_sum (s := univ) (fun i _ => hg i)).trans
  apply (h.trans (hf x y)).trans
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Word q))]

end
end QuantumCDS.Geometry
