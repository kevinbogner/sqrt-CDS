import Quantum.Deficit
import Quantum.Horizontal
import Quantum.Walsh
import Quantum.LossBasic

/-! # Choosing between a translated density and the uniform density -/
namespace QuantumCDS
noncomputable section
open Real Matrix
open scoped ComplexOrder

variable {I A B : Type} [Fintype I] [DecidableEq I]

def flat (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  (Fintype.card I : ℂ)⁻¹ • 1

lemma flat_density [Nonempty I] : density (flat I) := by
  refine ⟨PosSemidef.smul PosSemidef.one ?_, ?_⟩
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · rw [flat, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

lemma flat_bound [Nonempty I] {b : ℝ} (hb : 0 ≤ b) : boundedSpectrum (flat I) b := by
  unfold boundedSpectrum flat
  rw [smul_smul, mul_inv_cancel₀ (by positivity), ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr (by
    exact_mod_cast Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb))

lemma flat_deficit [Nonempty I] : deficit (flat I) = 0 :=
  le_antisymm (flat_density.deficit_le (flat_bound le_rfl)) flat_density.deficit_nonneg

variable {n : ℕ} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def switchTable (M : Table n A B) (u : Cells n) : Table n A B :=
  fun x y => if ip x u.2 = localSign u.1 u.2 y then M (shift x u.1) (shift y u.2)
    else flat (A × B)

lemma switch_prepared {c b : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b) {M : Table n A B}
    (hm : Prepared M c b) (u : Cells n) : Prepared (switchTable M u) (c+2) b := by
  have := (hm.1 u.1 u.2).1.nonempty
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  constructor
  · intro x y
    unfold switchTable
    split
    · obtain ⟨hd,hs⟩ := hm.1 (shift x u.1) (shift y u.2)
      refine ⟨hd, ?_⟩
      have ha : (↑((2:ℝ)^(c*b)) : ℂ) ≤ (↑((2:ℝ)^((c+2)*b)) : ℂ) :=
        by exact_mod_cast Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : c*b ≤ (c+2)*b)
      have ht := hs.add ((PosSemidef.one (n := A × B)).smul (sub_nonneg.mpr ha))
      rw [sub_smul, add_comm, sub_add_sub_cancel] at ht
      exact ht
    · exact ⟨flat_density,flat_bound (by positivity)⟩
  intro ξ hξ hξ'
  obtain ⟨P,r,hr,hl,he⟩ := hm.2 ξ hξ hξ'
  refine ⟨switchTable P u, r+r+(1+1), hr.choose
    (HasRank.one.scale (Fintype.card (A × B) : ℂ)⁻¹) (fun x => ip x u.2)
    (localSign u.1 u.2) (fun x => shift x u.1) (fun y => shift y u.2), ?_, ?_⟩
  · push_cast
    have hg : 0 ≤ logb 2 (1/ξ) := logb_nonneg (by norm_num)
      ((le_div_iff₀ hξ).mpr (by linarith))
    calc
      _ ≤ logb 2 ((2:ℝ)^2 * (1+(r:ℝ))) :=
        logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
      _ ≤ _ := by
        rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
        push_cast
        linarith
  · intro x y
    unfold switchTable
    split
    · exact he _ _
    · rw [sub_self, show nuclear (0 : Matrix (A × B) (A × B) ℂ) = 0 by
        simpa using nuclear_smul 0 (flat (A × B))]
      exact hξ.le

end
end QuantumCDS
