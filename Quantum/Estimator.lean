import Quantum.EstimateMoment
import Quantum.EstimateTwirl
import Quantum.EstimateBounds

/-!
# Entropy estimation by averages of product unitaries

Each random function assigns a pair of local signed permutations to
every sample at every dyadic scale. The small-eigenvalue terms have
mean zero after centering. Independence bounds their total fluctuation
by a constant. The large-eigenvalue and rounding terms satisfy
deterministic bounds.
-/

namespace QuantumCDS
open Matrix Finset
open scoped BigOperators
noncomputable section

namespace Estimate

abbrev Slot (m : ℕ) := Σ j : Fin m, Fin (2 ^ j.val)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}

def random (w : Slot m → Pair A B) : Family A B m where
  a j k := signed (w ⟨j,k⟩).1
  b j k := signed (w ⟨j,k⟩).2
  ha _ _ := signed_unitary _
  hb _ _ := signed_unitary _

variable {P : Mat A B}

private def centered (S : Split m P) (j : Fin m) (r : Pair A B) : Mat A B :=
  ((2:ℂ)^j.val)⁻¹ • (twirl r (S.small j) - (S.avg j : ℂ) • 1)

private lemma fluctuation_sum (S : Split m P) (w : Slot m → Pair A B) :
    fluctuation (random w) S = ∑ t : Slot m, centered S t.1 (w t) := by
  rw [Fintype.sum_sigma, fluctuation]
  apply sum_congr rfl
  intro j _
  simp only [centered]
  rw [← Finset.smul_sum, sum_sub_distrib, smul_sub, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, inv_smul_smul₀ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  rfl

variable [Nonempty A] [Nonempty B]

private lemma centered_zero (S : Split m P) (j : Fin m) (x y : A × B) :
    (𝔼 r, centered S j r x y) = 0 := by
  simp only [centered, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    ← mul_expect, expect_sub_distrib, Fintype.expect_const]
  rw [unbiased (S.small j) (S.trace j)]
  simp

private lemma centered_size (S : Split m P) (j : Fin m) :
    (𝔼 r, sqSize (centered S j r)) ≤ ((2:ℝ)^j.val)⁻¹ ^ 2 * sqSize (S.small j) := by
  simp only [centered, size_smul, norm_inv, norm_pow, Complex.norm_ofNat, ← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he (r : Pair A B) : sqSize (twirl r (S.small j)) = sqSize (S.small j) :=
    size_unitary (tensor_unitary r) _
  calc
    _ ≤ 𝔼 r, sqSize (twirl r (S.small j)) := by
      simp only [sqSize, Matrix.sub_apply, expect_sum_comm]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        variance_le (fun r => twirl r (S.small j) x y) (unbiased _ (S.trace j) x y)
    _ = _ := by simp only [he, Fintype.expect_const]

lemma average_fluctuation (S : Split m P) :
    (𝔼 w, loss (fluctuation (random w) S)) ≤ 6/5 := by
  apply average_loss
  simp only [fluctuation_sum]
  rw [independent_size (J := Slot m) (fun t => centered S t.1)
    (fun t => centered_zero S t.1), Fintype.sum_sigma]
  refine (sum_le_sum (fun j _ => ?_)).trans S.low
  refine (sum_le_sum (fun _ _ => centered_size S j)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  exact le_rfl

lemma average_error (hp : density P) (hb : boundedSpectrum P m) :
    (𝔼 w : Slot m → Pair A B, loss (error (random w) P)) ≤ 6 := by
  obtain ⟨S⟩ := split_exists hp hb
  refine (expect_le_expect (s := univ) (fun w _ => error_le (random w) S hp)).trans ?_
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
  linarith only [average_fluctuation S]

end Estimate

open Estimate

theorem estimator_exists : Estimator := by
  intro A B _ _ _ _ _ _ m _
  let Ω := Slot m → Pair A B
  let e := (Fintype.equivFin Ω).symm
  refine ⟨Fintype.card Ω, Fintype.card_pos, fun k => random (e k), ?_⟩
  intro P hp hb
  refine ⟨?_, fun k => deterministic (random (e k)) hp hb⟩
  have he := Fintype.expect_equiv e (fun k => loss (error (random (e k)) P))
    (fun w => loss (error (random w) P)) (fun _ => rfl)
  have h := he.trans_le (average_error hp hb)
  simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_fin] using h

end
end QuantumCDS
