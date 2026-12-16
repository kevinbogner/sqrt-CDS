import Quantum.Operator

/-!
# From truncated sums to sums of square roots

On a finite set of nonnegative arguments, the square root is a nonnegative
linear combination of truncations. The induction removes the largest
argument and subtracts the slope of the last segment on the smaller set.
-/

namespace QuantumCDS.Loss
open Finset
noncomputable section

private def Respects (g : ℝ → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x y z : I → ℝ),
    (∀ t : ℝ, 0 ≤ t → ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) →
    ∑ i, g (x i) ≤ (∑ i, g (y i)) + ∑ i, g (z i)

private lemma extend {g : ℝ → ℝ} (hg : Respects g)
    {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Respects (fun x => g (min x s) + c * min x t) := by
  intro I _ x y z h
  have h₀ := hg (fun i => min (x i) s) (fun i => min (y i) s) (fun i => min (z i) s)
    (fun u hu => by simpa only [min_assoc] using h (min s u) (le_min hs hu))
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [h₀, mul_le_mul_of_nonneg_left (h t ht) hc]

private lemma interpolant (S : Finset ℝ) (hz : 0 ∈ S) (hn : ∀ x ∈ S, 0 ≤ x)
    (a : ℝ) (hslope : ∀ x ∈ S, ∀ y ∈ S, x < y → a * (Real.sqrt x + Real.sqrt y) ≤ 1) :
    ∃ g : ℝ → ℝ, Respects g ∧ ∀ x ∈ S, g x = Real.sqrt x - a*x := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    let t := S.max' ⟨0,hz⟩
    have ht : t ∈ S := S.max'_mem _
    have ht' : ∀ x ∈ S, x ≤ t := fun x hx => S.le_max' x hx
    by_cases h0 : t = 0
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro I _ x y z h
        simp
      · intro x hx
        have hx0 := le_antisymm ((ht' x hx).trans_eq h0) (hn x hx)
        simp [hx0]
    have ht0 : 0 < t := lt_of_le_of_ne (hn t ht) (Ne.symm h0)
    let T := S.erase t
    have hz' : 0 ∈ T := mem_erase.mpr ⟨Ne.symm h0, hz⟩
    let s := T.max' ⟨0,hz'⟩
    have hs : s ∈ T := T.max'_mem _
    have hs' : ∀ x ∈ T, x ≤ s := fun x hx => T.le_max' x hx
    obtain ⟨hsne, hsS⟩ := mem_erase.mp hs
    have hst := lt_of_le_of_ne (ht' _ hsS) hsne
    have hs0 := hn s hsS
    let b := (Real.sqrt s + Real.sqrt t)⁻¹
    have hp : 0 < Real.sqrt s + Real.sqrt t := by positivity
    have hb : 0 ≤ b := (inv_pos.mpr hp).le
    have hb' : b * (Real.sqrt s + Real.sqrt t) = 1 := inv_mul_cancel₀ hp.ne'
    have hba : a ≤ b := le_of_mul_le_mul_right ((hslope _ hsS _ ht hst).trans_eq hb'.symm) hp
    obtain ⟨g,hg,hge⟩ := ih T (erase_ssubset ht) hz' (fun x hx => hn _ (mem_of_mem_erase hx))
      b (by
        intro x hx y hy _
        exact (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (hs' _ hx))
          (Real.sqrt_le_sqrt ((hs' _ hy).trans hst.le))) hb).trans_eq hb')
    refine ⟨fun x => g (min x s) + (b-a)*min x t, extend hg hs0 ht0.le (sub_nonneg.mpr hba), ?_⟩
    intro x hx
    simp only [min_eq_left (ht' _ hx)]
    by_cases he : x = t
    · rw [he, min_eq_right hst.le, hge _ hs]
      have hsec : b * (t - s) = Real.sqrt t - Real.sqrt s := by
        calc
          _ = b * (Real.sqrt s + Real.sqrt t) * (Real.sqrt t - Real.sqrt s) := by
            rw [mul_assoc, add_comm, ← sq_sub_sq, Real.sq_sqrt ht0.le, Real.sq_sqrt hs0]
          _ = _ := by rw [hb', one_mul]
      linarith only [hsec]
    · have hT : x ∈ T := mem_erase.mpr ⟨he,hx⟩
      rw [min_eq_left (hs' _ hT), hge _ hT]
      ring

lemma sqrt_sums {I : Type} [Fintype I] (x y z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ t : ℝ, 0 ≤ t → ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) :
    ∑ i, Real.sqrt (x i) ≤ (∑ i, Real.sqrt (y i)) + ∑ i, Real.sqrt (z i) := by
  let S := insert (0 : ℝ) (univ.image x ∪ univ.image y ∪ univ.image z)
  have hn : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    simp only [S, mem_insert, mem_union, mem_image, mem_univ, true_and] at ht
    rcases ht with rfl | ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩)
    · exact le_rfl
    · exact hx i
    · exact hy i
    · exact hz i
  obtain ⟨g,hg,he⟩ := interpolant S (mem_insert_self ..) hn 0 (by simp)
  have he' : ∀ t ∈ S, g t = Real.sqrt t := by simpa using he
  have ex i := he' (x i) (by simp [S])
  have ey i := he' (y i) (by simp [S])
  have ez i := he' (z i) (by simp [S])
  simpa only [ex, ey, ez] using hg x y z h

end
end QuantumCDS.Loss
