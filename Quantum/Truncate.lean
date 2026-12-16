import Quantum.Spectrum

/-!
# Entropy truncation

For a trace-one positive matrix, retain the eigenvalues whose information
content is at most `entropy ρ / β` bits. The omitted trace is at most β.
This includes the zero entropy case and permits arbitrary null spaces.
-/

namespace QuantumCDS
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

/-- Indices retained in the spectral truncation of the marginal. -/
def retained (hp : ρ.PosSemidef) (β : ℝ) : Finset I :=
  univ.filter fun i =>
    0 < hp.isHermitian.eigenvalues i ∧
    -Real.logb 2 (hp.isHermitian.eigenvalues i) ≤ entropy ρ / β

theorem mem_retained (hp : ρ.PosSemidef) (β : ℝ) (i : I) :
    i ∈ retained hp β ↔ 0 < hp.isHermitian.eigenvalues i ∧
      -Real.logb 2 (hp.isHermitian.eigenvalues i) ≤ entropy ρ / β := by
  simp [retained]

variable (hp : ρ.PosSemidef) (ht : ρ.trace = 1) {β : ℝ}

include ht in
theorem omitted_mass (hb : 0 < β) :
    (∑ i ∈ (retained hp β)ᶜ, hp.isHermitian.eigenvalues i) ≤ β := by
  let p := hp.isHermitian.eigenvalues
  let t := entropy ρ / β
  let omitted := (retained hp β)ᶜ
  have ht0 : 0 ≤ t := div_nonneg (entropy_nonneg hp ht) hb.le
  have low (i : I) (hi : i ∈ omitted) (hpos : 0 < p i) :
      p i * t < p i * (-Real.logb 2 (p i)) := by
    refine mul_lt_mul_of_pos_left (lt_of_not_ge ?_) hpos
    exact fun h => (mem_compl.mp hi) ((mem_retained hp β i).mpr ⟨hpos,h⟩)
  by_contra! h
  obtain ⟨i,hi,hpos⟩ : ∃ i ∈ omitted, 0 < p i := by
    by_contra! hall
    exact (hb.trans h).not_ge (sum_nonpos hall)
  have impossible : entropy ρ < entropy ρ := by
    calc
      entropy ρ = β * t := (mul_div_cancel₀ _ hb.ne').symm
      _ ≤ (∑ i ∈ omitted, p i) * t := mul_le_mul_of_nonneg_right h.le ht0
      _ = ∑ i ∈ omitted, p i * t := sum_mul _ _ _
      _ < ∑ i ∈ omitted, p i * (-Real.logb 2 (p i)) := by
        refine sum_lt_sum (fun j hj => ?_) ⟨i,hi,low i hi hpos⟩
        rcases (hp.eigenvalues_nonneg j).eq_or_lt with hz | hz
        · change 0 = p j at hz
          simp [← hz]
        exact (low j hj hz).le
      _ ≤ ∑ i, p i * (-Real.logb 2 (p i)) := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun j _ _ => entropy_term_nonneg hp ht j)
      _ = entropy ρ := (entropy_eq hp).symm
  exact lt_irrefl _ impossible

include ht in
theorem retained_mass (hb : 0 < β) :
    1 - β ≤ ∑ i ∈ retained hp β, hp.isHermitian.eigenvalues i := by
  have h := sum_compl_add_sum (retained hp β) hp.isHermitian.eigenvalues
  rw [spectrum_sum hp ht] at h
  linarith only [h, omitted_mass hp ht hb]

include ht in
theorem retained_nonempty (hb : 0 < β) (hb1 : β < 1) : (retained hp β).Nonempty := by
  by_contra! hempty
  have h := retained_mass hp ht hb
  rw [hempty, sum_empty] at h
  linarith

include ht in
theorem retained_card :
    ((retained hp β).card : ℝ) ≤ (2:ℝ) ^ (entropy ρ / β) := by
  have hbound (i : I) (hi : i ∈ retained hp β) :
      (2:ℝ) ^ (-(entropy ρ / β)) ≤ hp.isHermitian.eigenvalues i := by
    obtain ⟨h0,h1⟩ := (mem_retained hp β i).mp hi
    apply (Real.le_logb_iff_rpow_le (by norm_num) h0).mp
    linarith only [h1]
  have hle : (∑ _i ∈ retained hp β, (2:ℝ) ^ (-(entropy ρ / β))) ≤ 1 := by
    exact (sum_le_sum hbound).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp.eigenvalues_nonneg j)).trans_eq
        (spectrum_sum hp ht))
  rw [sum_const, nsmul_eq_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul] at hle
  exact hle

include ht in
theorem retained_log_card (hb : 0 < β) (hb1 : β < 1) :
    Real.logb 2 (retained hp β).card ≤ entropy ρ / β := by
  have hpos : 0 < ((retained hp β).card : ℝ) := by
    exact_mod_cast card_pos.mpr (retained_nonempty hp ht hb hb1)
  exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr (retained_card hp ht)

end
end QuantumCDS
