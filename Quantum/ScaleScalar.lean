import Quantum.ScaleIntegrals

/-!
# A single polynomial filter for all spectra

For eigenvalues within a factor α², the two damped profiles are both
large on [2δa, τα²a]. We make the logarithmic length of this interval
large enough that the omitted tails cost at most an α fraction.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Real Set Filter

namespace Profile

variable {α τ δ a b β : ℝ} {q : Polynomial ℝ}

lemma Window.upper (h : Window q τ δ) (ha : 0 ≤ a) :
    ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ 2 - log δ := by
  rcases ha.eq_or_lt with rfl | ha
  · exact Eventually.of_forall fun T => by
      simp only [avg, kernel, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, intervalIntegral.integral_zero]
      linarith [log_nonpos h.dpos.le h.dsmall]
  exact avg_upper ha h.dpos h.dsmall ((kernel_good ha.le q).pow _) fun _ => h.kernel_upper ha

lemma Window.lower (h : Window q τ δ) (ha : 0 < a) (hab : α^2*a ≤ b) (hba : b ≤ a)
    (hα : 0 < α) (hβ : β = τ * α^2 / 2) (hd : δ ≤ β) :
    ∀ᶠ T in atTop, (1-6*τ) * log (β/δ) ≤ avg (fun u => damp q a u * damp q b u) T := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hab
  have hd' := h.dpos
  have ht := h.tpos
  have hx : 0 < 2*δ*a := by positivity
  have hxy : 2*δ*a ≤ 2*β*a := by gcongr
  have he : (2*β*a)/(2*δ*a) = β/δ := by field_simp
  rw [← he]
  refine avg_lower hx hxy _ ((damp_good ha.le q).mul (damp_good hb.le q))
    (fun u hu => mul_nonneg (h.damp_nn ha.le hu) (h.damp_nn hb.le hu)) ?_
  intro u hu
  have hu' := hx.trans_le hu.1
  have hu₁ : 2*δ*b ≤ u := (mul_le_mul_of_nonneg_left hba (by positivity)).trans hu.1
  have hu₂ : u ≤ τ*b := hu.2.trans (by
    rw [hβ, show 2*(τ * α^2 / 2)*a = τ*(α^2*a) by ring]
    exact mul_le_mul_of_nonneg_left hab ht.le)
  have hc := h.damp_lower ha hu' hu.1 (hu₂.trans (mul_le_mul_of_nonneg_left hba ht.le))
  have hd₂ := h.damp_lower hb hu' hu₁ hu₂
  have hpow := one_add_mul_le_pow (show -2 ≤ -τ by linarith [h.tsmall]) 6
  norm_num [← sub_eq_add_neg] at hpow
  have hnn := sub_nonneg.mpr h.tsmall
  calc
    _ ≤ (1-τ)^6 := by linarith
    _ = (1-τ)^3 * (1-τ)^3 := by ring
    _ ≤ (damp q a u * √u) * (damp q b u * √u) :=
      mul_le_mul hc hd₂ (by positivity) ((by positivity : 0 ≤ (1-τ)^3).trans hc)
    _ = _ := by rw [mul_mul_mul_comm, ← sq, sq_sqrt hu'.le]

lemma width (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ δ, 0 < δ ∧ δ ≤ β ∧
      (1-α)*(2-log δ) ≤ (1-6*(α/12))*log (β/δ) := by
  let N := 2*(2-log β)/α
  have hg := log_nonpos hβ.le hβ'
  have hg' : 0 < 2-log β := by linarith
  have hn : 0 < N := by unfold N; positivity
  have he : α*N = 2*(2-log β) := by unfold N; field_simp
  refine ⟨β * exp (-N), by positivity,
    mul_le_of_le_one_right hβ.le (exp_le_one_iff.mpr (by linarith)), ?_⟩
  rw [log_div hβ.ne' (by positivity), log_mul hβ.ne' (by positivity), log_exp]
  nlinarith [mul_pos hα hg']

end Profile

theorem kernel_choice {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ (q : Polynomial ℝ) (L : ℝ), 0 < L ∧
      (∀ a, 0 ≤ a → ∀ u, 0 < u → 0 ≤ kernel q a u) ∧
      (∀ a, 0 ≤ a → ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ L) ∧
      (∀ a b, 0 < a → α^2*a ≤ b → b ≤ a →
        ∀ᶠ T in atTop, (1-α)*L ≤ avg (fun u => damp q a u * damp q b u) T) := by
  let β := (α/12) * α^2 / 2
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 := by
    have hc := pow_le_one₀ hα.le hα'.le (n := 2)
    unfold β
    nlinarith [mul_le_of_le_one_right hα.le hc]
  obtain ⟨δ,hd,hδ,hw⟩ := Profile.width hα hα' hb hb'
  obtain ⟨q,h⟩ := Profile.choose (by positivity : 0 < α/12) (by linarith) hd (hδ.trans hb')
  refine ⟨q,2-log δ,by linarith [log_nonpos hd.le h.dsmall],
    fun _ ha _ hu => h.kernel_nn ha hu, fun _ => h.upper, ?_⟩
  intro a b ha hab hba
  exact (h.lower ha hab hba hα rfl hδ).mono fun _ ht => hw.trans ht

end
end QuantumCDS.Uniform
