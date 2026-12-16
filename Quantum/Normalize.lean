import Quantum.Cut

/-!
# Normalizing the restricted ensemble

Update the weight of each state by its probability of surviving the
joint projection. Zero-mass states may be replaced by any unit vector.
The referee still has no access to the mixture label.
-/
namespace QuantumCDS
namespace Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

private theorem normalize [Nonempty L] [Nonempty R] (v : L → R → ℂ) :
    ∃ z : Pure L R, v = fun l r => (Real.sqrt (energy v) : ℂ) * z.amp l r := by
  classical
  by_cases h : 0 < energy v
  · have hc : (Real.sqrt (energy v) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr h).ne'
    refine ⟨⟨fun l r => v l r / (Real.sqrt (energy v) : ℂ), ?_⟩, ?_⟩
    · simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt h.le, ← sum_div]
      exact div_self h.ne'
    · funext l r
      exact (mul_div_cancel₀ _ hc).symm
  · have hz := le_antisymm (le_of_not_gt h) (energy_nonneg v)
    obtain ⟨l₀⟩ := ‹Nonempty L›
    obtain ⟨r₀⟩ := ‹Nonempty R›
    refine ⟨⟨fun l r => if l = l₀ then if r = r₀ then 1 else 0 else 0, ?_⟩, ?_⟩
    · simp [apply_ite, ite_pow]
    · funext l r
      have hlt : ‖v l r‖ ^ 2 ≤ energy v := by
        exact (single_le_sum (f := fun j => ‖v l j‖ ^ 2) (fun _ _ => by positivity)
          (mem_univ r)).trans (single_le_sum (f := fun i => ∑ j, ‖v i j‖ ^ 2)
          (fun _ _ => by positivity) (mem_univ l))
      have hn : ‖v l r‖ = 0 := by nlinarith only [hz,hlt]
      simp only [norm_eq_zero.mp hn, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

variable [DecidableEq L] [DecidableEq R]
variable (S : Finset L) (T : Finset R) (w : Source L R)
  (e : Encoders n L R X Y U V)

def projected (x y : Word n) (d : Decoder (U × V)) : ℝ :=
  ∑ i, w.p i * test e x y d (mask S T (w.state i).amp)

theorem normalized_source (hs : S.Nonempty) (ht : T.Nonempty)
    (h : loss S T w < 1) :
    ∃ z : Source S T, ∀ x y d, (1 - loss S T w) * recover z (cutEncoders S T e) x y d =
      projected S T w e x y d := by
  let _ : Nonempty S := hs.to_subtype
  let _ : Nonempty T := ht.to_subtype
  let u := fun i => cut S T (w.state i).amp
  choose z hz using fun i => normalize (u i)
  let q := 1 - loss S T w
  have hq : 0 < q := sub_pos.mpr h
  let p := fun i => w.p i * energy (u i) / q
  have h0 (i) : 0 ≤ p i :=
    div_nonneg (mul_nonneg (w.nonneg i) (energy_nonneg _)) hq.le
  have h1 : ∑ i, p i = 1 := by
    unfold p u
    rw [← sum_div, kept_weight]
    exact div_self hq.ne'
  refine ⟨⟨w.count,p,h0,h1,z⟩, fun x y d => ?_⟩
  let e' := cutEncoders S T e
  change q * ∑ i, p i * test e' x y d (z i).amp = _
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, show q * p i = w.p i * energy (u i) from mul_div_cancel₀ _ hq.ne',
    mul_assoc, test_mask]
  apply congrArg (w.p i * ·)
  have he := test_scale e' x y d (z i).amp (Real.sqrt (energy (u i)) : ℂ)
  rw [← hz i, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (energy_nonneg _)] at he
  exact he.symm

end
end Compression
end QuantumCDS
