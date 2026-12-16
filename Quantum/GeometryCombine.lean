import Quantum.GeometryExtend
import Quantum.GeometrySplit

/-! # The accumulated error of the retained table -/
namespace QuantumCDS.Geometry
open Matrix Real Finset
noncomputable section

variable {n t : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B]

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
lemma target_product (x y : Word (t*n)) :
    tensor (factors (target n A B) x y) = (walsh x y : ℂ) • 1 := by
  unfold factors target row
  rw [tensor_one,walsh_split (t := t) (n := n),Complex.ofReal_prod]

lemma accumulated {M : Table n A B}
    (hm : ∀ x y, loss (M x y - (walsh x y : ℂ) • 1) ≤ tolerance)
    (x y : Word (t*n)) :
    loss ((walsh x y : ℂ) • 1 - mainPart M (target n A B-M) t x y) ≤ ((2:ℝ)^62)⁻¹ ^ t := by
  let R := target n A B - M
  have he (x y : Word n) : loss (R x y) ≤ tolerance := by
    have hg : R x y = (-1:ℂ) • (M x y - (walsh x y : ℂ) • 1) := by
      simp [R,target]
    rw [hg,loss_smul]
    simpa using hm x y
  have hl (x y : Word n) : loss (M x y) ≤ 2 := by
    have hw : ‖(walsh x y : ℂ)‖ = 1 := by unfold walsh; split <;> simp
    have hh := loss_add_le (M x y - (walsh x y : ℂ) • 1) ((walsh x y : ℂ) • 1)
    rw [sub_add_cancel, loss_smul,loss_one,hw,sqrt_one] at hh
    linarith [hm x y,tol_le]
  have hs : (fun i => factors R x y i + factors M x y i) =
      factors (target n A B) x y := by funext i; simp [factors,R]
  have h := loss_discard (L := factors M x y) (R := factors R x y)
    (fun i => hl _ _) (fun i => he _ _)
  rw [hs,target_product] at h
  exact h

lemma split_expansion (ht : 1 ≤ t) (M : Table n A B)
    (hm : ∀ x y, loss (M x y - (walsh x y : ℂ) • 1) ≤ tolerance) :
    ∃ J F : MatrixTable (t*n) (ArrayIndex t A B),
      (∀ x y, 2^(10*t)*(J x y).rank ≤ Fintype.card (ArrayIndex t A B)) ∧
      (∀ x y, (∑ i, ∑ j, ‖F x y i j‖^2) ≤ (Fintype.card (ArrayIndex t A B) : ℝ)*
        (((2:ℝ)^40)⁻¹)^2) ∧
      ∀ x y, (walsh x y : ℂ) • 1 - (mainPart M (target n A B-M) t x y + J x y) = F x y := by
  choose J hr he using fun x y : Word (t*n) => split_small ht _ (accumulated hm x y)
  exact ⟨J,_,hr,he,fun _ _ => (sub_sub _ _ _).symm⟩

end
end QuantumCDS.Geometry
