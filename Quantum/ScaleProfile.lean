import Quantum.ScaleDefs

/-!
# Scalar bounds for a clipped inverse square root

Approximate a slightly reduced inverse square root. The resulting
polynomial stays below the original profile everywhere and loses at
most a factor 1−τ wherever the profile is unclipped.
-/
namespace QuantumCDS.Uniform.Profile
noncomputable section
open Real Set

structure Window (q : Polynomial ℝ) (τ δ : ℝ) : Prop where
  tpos : 0 < τ
  tsmall : τ ≤ 1
  dpos : 0 < δ
  dsmall : δ ≤ 1
  bounds : ∀ x ∈ Icc (0:ℝ) 1,
    1-τ ≤ q.eval x * √(max δ (1-x)) ∧ q.eval x * √(max δ (1-x)) ≤ 1

variable {q : Polynomial ℝ} {τ δ a b u : ℝ}

lemma choose (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ q, Window q τ δ := by
  let f (x : ℝ) := (1-τ/2) / √(max δ (1-x))
  have hs (x : ℝ) : 0 < √(max δ (1-x)) :=
    sqrt_pos.mpr (hd.trans_le (le_max_left ..))
  have hf : Continuous f := continuous_const.div (by fun_prop) fun x => (hs x).ne'
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (τ/2)
    (by positivity)
  refine ⟨q,ht,ht',hd,hd',?_⟩
  intro x hx
  have he : √(max δ (1-x)) ≤ 1 := sqrt_le_one.mpr (max_le hd' (by linarith [hx.1]))
  have ha := mul_le_mul (hq x hx).le he (hs x).le (by positivity)
  rw [← abs_of_pos (hs x)] at ha
  dsimp only [f] at ha
  rw [← abs_mul, sub_mul, mul_one, div_mul_cancel₀ _ (hs x).ne'] at ha
  exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩

namespace Window
variable (h : Window q τ δ)

include h

lemma at_ratio (ha : 0 ≤ a) (hu : 0 < u) :
    1 - τ ≤ q.eval (a/(a+u)) * √(max δ (u/(a+u))) ∧
    q.eval (a/(a+u)) * √(max δ (u/(a+u))) ≤ 1 := by
  have hr : a/(a+u) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hb := h.bounds _ hr
  rwa [show 1-a/(a+u) = u/(a+u) by field_simp; ring] at hb

lemma q_nonneg (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ q.eval (a/(a+u)) := by
  have hb := (sub_nonneg.mpr h.tsmall).trans (h.at_ratio ha hu).1
  exact nonneg_of_mul_nonneg_left hb (sqrt_pos.mpr (h.dpos.trans_le (le_max_left ..)))

lemma kernel_nn (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ kernel q a u := by
  have := h.q_nonneg ha hu
  rw [kernel, rfun, max_eq_left ha]
  positivity

lemma damp_nn (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ damp q a u :=
  mul_nonneg (by positivity) (h.kernel_nn ha hu)

lemma kernel_upper (ha : 0 < a) (hu : 0 < u) :
    (kernel q a u)^2 ≤ 1/(δ*a) ∧ (kernel q a u)^2 ≤ 1/u ∧ (kernel q a u)^2 ≤ a/u^2 := by
  let d := max δ (u/(a+u))
  have hd : 0 < d := h.dpos.trans_le (le_max_left ..)
  have he : (q.eval (a/(a+u)))^2 * d ≤ 1 := by
    rw [← sq_sqrt hd.le, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (h.q_nonneg ha.le hu) (sqrt_nonneg _))
      (h.at_ratio ha.le hu).2
  have hk : (kernel q a u)^2 * (d*(a+u)) ≤ (a/(a+u))^2 := by
    rw [kernel, rfun, max_eq_left ha.le, mul_pow, mul_pow, inv_pow, sq_sqrt (by positivity)]
    calc
      _ = (a/(a+u))^2 * ((q.eval (a/(a+u)))^2 * d) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) he
  have hr : a/(a+u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hv := hk.trans (pow_le_of_le_one (by positivity) hr (by decide : 2 ≠ 0))
  have hu' : u ≤ d*(a+u) := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  have hd' : δ*a ≤ d*(a+u) := mul_le_mul (le_max_left ..) (by linarith) ha.le hd.le
  have hw := (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans hv
  refine ⟨(le_div_iff₀ (mul_pos h.dpos ha)).mpr
    ((mul_le_mul_of_nonneg_left hd' (sq_nonneg _)).trans (hv.trans hr)),
    (le_div_iff₀ hu).mpr (hw.trans hr), ?_⟩
  rw [sq u, ← div_div, le_div_iff₀ hu]
  exact hw.trans (div_le_div_of_nonneg_left ha.le hu (by linarith))

lemma damp_lower (ha : 0 < a) (hu : 0 < u) (hlo : 2*δ*a ≤ u) (hhi : u ≤ τ*a) :
    (1-τ)^3 ≤ damp q a u * √u := by
  have ht := h.tpos
  have hd := h.dpos
  have ha' := hhi.trans (mul_le_of_le_one_left ha.le h.tsmall)
  have he : δ ≤ u/(a+u) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left ha' hd.le])
  have hb := (h.at_ratio ha.le hu).1
  rw [max_eq_right he, sqrt_div hu.le] at hb
  have hr : 1-τ ≤ a/(a+u) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hc := sub_nonneg.mpr h.tsmall
  calc
    _ = (1-τ)^2 * (1-τ) := pow_succ _ _
    _ ≤ (a/(a+u))^2 * (q.eval (a/(a+u)) * (√u / √(a+u))) :=
      mul_le_mul (pow_le_pow_left₀ hc hr _) hb hc (sq_nonneg _)
    _ = _ := by rw [damp, kernel, rfun, max_eq_left ha.le, div_eq_mul_inv (√u)]; ring

end Window

end
end QuantumCDS.Uniform.Profile
