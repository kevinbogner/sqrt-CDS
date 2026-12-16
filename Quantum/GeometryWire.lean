import Quantum.GeometrySites

/-! # Two local factors joined by one wire -/
open OAI.NumberTheory.Transcendence.Tensor
namespace QuantumCDS.Geometry
open Matrix Real Finset
noncomputable section

lemma connect {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} (s t : Plane)
    (u v : X → I → ℂ) (hu : L.At s u) (hv : L.At t v) :
    TP L (fun x => ∑ i, u x i * v x i) (dist s t * bits I) := by
  let D := L.prod (Layout.wire s t I)
  have hl : D.At s (fun z => u z.1 z.2.1) :=
    fun x y h => congr (hu _ _ h.1) (h.2.1 rfl)
  have hr : D.At t (fun z => v z.1 z.2.2) :=
    fun x y h => congr (hv _ _ h.1) (h.2.2 rfl)
  simpa only [zero_add,Pi.mul_apply] using (hl.tp.mul hr.tp).trace

/-- The basis of the column space gives exactly rank many terms. -/
lemma decompose {I : Type} [Fintype I] (A : Matrix I I ℂ) :
    ∃ U V : I → Fin A.rank → ℂ, ∀ i j, A i j = ∑ r, U i r * V j r := by
  let S := Submodule.span ℂ (Set.range A.col)
  let a : I → S := fun j => ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let B := Module.finBasis ℂ S
  rw [A.rank_eq_finrank_span_cols]
  refine ⟨fun i r => (B r).val i, fun j r => B.repr (a j) r, fun i j => ?_⟩
  have h := congrArg (fun v : S => v.val i) (B.sum_repr (a j))
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

variable {m q t : ℕ} {I : Type} [Fintype I]

abbrev MatrixTable (m : ℕ) (I : Type) := Word m → Word m → Matrix I I ℂ

def labelled (e : Word q → I) (J : MatrixTable m I) : Tile m q → ℂ :=
  fun (((x,y),(x',y')),(i,j)) => if x = x' ∧ y = y' then J x y (e i) (e j) else 0

abbrev Channel (J : MatrixTable m I) :=
  Σ z : Word m × Word m, Fin (J z.1 z.2).rank

lemma channel_size {J : MatrixTable m I} (hd : Fintype.card I < 2^(q+1))
    (hr : ∀ x y, 2^(10*t)*(J x y).rank ≤ Fintype.card I) [Nonempty (Channel J)] :
    bits (Channel J) ≤ 2*m+q+1-10*t := by
  have hc : 2^(10*t)*Fintype.card (Channel J) ≤ 2^(m+m+(q+1)) := by
    unfold Channel; rw [Fintype.card_sigma,mul_sum]
    simp only [Fintype.card_fin]
    have h := sum_le_sum (s := univ) (fun z : Word m × Word m =>
      fun _ => (hr z.1 z.2).trans hd.le)
    simpa [Word,pow_add, mul_assoc] using h
  have h' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at h'
  have hg := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h'
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,logb_self_eq_one (by norm_num)] at hg
  rw [bits_eq]
  push_cast at hg
  linarith

lemma channel_factors (e : Word q → I) (J : MatrixTable m I) :
    ∃ u v : (Word m × Word m) × Word q → Channel J → ℂ, ∀ z : Tile m q,
      labelled e J z = ∑ i, u (z.1.1,z.2.1) i * v (z.1.2,z.2.2) i := by
  choose U V h using fun x y => decompose (J x y)
  refine ⟨fun z i => if z.1 = i.1 then U i.1.1 i.1.2 (e z.2) i.2 else 0,
    fun z i => if z.1 = i.1 then V i.1.1 i.1.2 (e z.2) i.2 else 0,?_⟩
  rintro ⟨⟨⟨x,y⟩,⟨a,b⟩⟩,i,j⟩
  rw [Fintype.sum_sigma, sum_eq_single (x,y)]
  · by_cases h' : x = a ∧ y = b
    · rcases h' with ⟨rfl,rfl⟩
      simp [labelled,h]
    · have h'' : (a,b) ≠ (x,y) := Ne.symm (fun e => h' (Prod.mk.inj e))
      simp [labelled,h',h'']
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

end
end QuantumCDS.Geometry
