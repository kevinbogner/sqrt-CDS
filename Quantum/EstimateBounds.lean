import Quantum.EstimateSpectrum

/-!
# Deterministic estimates for a family of local unitaries

We first bound the error without randomness. We then split it into a
scalar rounding term, a fluctuation term for the small eigenvalues,
and the contribution from the large eigenvalues.
-/

namespace QuantumCDS.Estimate
open Matrix Finset
open scoped Kronecker
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I]

lemma nuclear_sum_le (s : Finset J) (M : J → Matrix I I ℂ) :
    nuclear (∑ j ∈ s, M j) ≤ ∑ j ∈ s, nuclear (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := nuclear_smul 0 (0 : Matrix I I ℂ)
    simpa using h.le
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (nuclear_add_le _ _).trans (add_le_add le_rfl ih)

lemma loss_sum_le (s : Finset J) (M : J → Matrix I I ℂ) :
    loss (∑ j ∈ s, M j) ≤ ∑ j ∈ s, loss (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := loss_smul 0 (0 : Matrix I I ℂ)
    simpa using h.le
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (loss_add_le _ _).trans (add_le_add le_rfl ih)

lemma nuclear_sub_le (M N : Matrix I I ℂ) : nuclear (M-N) ≤ nuclear M + nuclear N := by
  have hn : nuclear (-N) = nuclear N := by simpa using nuclear_smul (-1) N
  simpa only [sub_eq_add_neg, hn] using nuclear_add_le M (-N)

lemma loss_sub_le (M N : Matrix I I ℂ) : loss (M-N) ≤ loss M + loss N := by
  have hn : loss (-N) = loss N := by simpa using loss_smul (-1) N
  simpa only [sub_eq_add_neg, hn] using loss_add_le M (-N)

lemma nuclear_one : nuclear (1 : Matrix I I ℂ) = Fintype.card I := by
  have h := Loss.sum_singular_of_gram (M := (1 : Matrix I I ℂ)) (U := 1)
    (s := fun _ => 1) (by simp) (fun _ => zero_le_one) (by simp [Loss.D]) id
  simpa [nuclear] using h

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}

abbrev Mat (A B : Type) := Matrix (A × B) (A × B) ℂ

def mix (W : Family A B m) (j : Fin m) (T : Mat A B) : Mat A B :=
  ((2:ℂ)^j.val)⁻¹ • ∑ k, (W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ

private lemma unitary (W : Family A B m) (j : Fin m) (k : Fin (2 ^ j.val)) :
    (W.a j k ⊗ₖ W.b j k)ᴴ * (W.a j k ⊗ₖ W.b j k) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, W.ha, W.hb, one_kronecker_one]

lemma nuclear_mix (W : Family A B m) (j : Fin m) (T : Mat A B) :
    nuclear (mix W j T) ≤ nuclear T := by
  rw [mix, nuclear_smul]
  apply (mul_le_mul_of_nonneg_left (nuclear_sum_le _ _) (norm_nonneg _)).trans
  have he (k : Fin (2^j.val)) :
      nuclear ((W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ) = nuclear T :=
    nuclear_unitary (unitary W j k) (by rw [conjTranspose_conjTranspose, unitary]) T
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_cancel_left₀ (by positivity : (2:ℝ)^j.val ≠ 0)]
  exact le_rfl

lemma loss_mix (W : Family A B m) (j : Fin m) (T : Mat A B) :
    loss (mix W j T) ≤ Real.sqrt (2^j.val) * loss T := by
  rw [mix, loss_smul]
  apply (mul_le_mul_of_nonneg_left (loss_sum_le _ _) (Real.sqrt_nonneg _)).trans
  have he (k : Fin (2^j.val)) :
      loss ((W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ) = loss T :=
    loss_unitary (unitary W j k) (by rw [conjTranspose_conjTranspose, unitary]) T
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    norm_inv, norm_pow, Complex.norm_ofNat, Real.sqrt_inv]
  rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

lemma mix_add (W : Family A B m) (j : Fin m) (T R : Mat A B) :
    mix W j (T+R) = mix W j T + mix W j R := by
  simp [mix, mul_add, add_mul, sum_add_distrib, smul_add]

variable {P : Mat A B}

lemma deterministic (W : Family A B m) (hp : density P) (hb : boundedSpectrum P m) :
    loss (error W P) ≤ Real.sqrt (3 * m) := by
  have := hp.nonempty
  have hd : (0 : ℝ) < Fintype.card (A × B) := by positivity
  have ht : nuclear (scale P) = Fintype.card (A × B) := by
    rw [scale, nuclear_smul, nuclear_density hp]
    simp
  have hs : nuclear (∑ j, mix W j (scale P)) ≤ (m : ℝ) * Fintype.card (A × B) := by
    refine (nuclear_sum_le _ _).trans ?_
    have h := sum_le_sum (s := univ) (fun j _ => (nuclear_mix W j (scale P)).trans_eq ht)
    simpa using h
  have hc : nuclear (error W P) ≤ 3 * m * Fintype.card (A × B) := by
    change nuclear ((m : ℂ) • (1 : Mat A B) - (∑ j, mix W j (scale P)) -
      (deficit P : ℂ) • 1) ≤ _
    refine (nuclear_sub_le _ _).trans ((add_le_add (nuclear_sub_le _ _) le_rfl).trans ?_)
    rw [nuclear_smul, nuclear_smul, nuclear_one, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hp.deficit_nonneg]
    linarith only [hs, mul_le_mul_of_nonneg_right (hp.deficit_le hb) hd.le]
  exact (loss_le_sqrt_nuclear_div _).trans (Real.sqrt_le_sqrt ((div_le_iff₀ hd).mpr hc))

def fluctuation (W : Family A B m) (S : Split m P) : Mat A B :=
  ∑ j, (mix W j (S.small j) - (S.avg j : ℂ) • 1)

private lemma decomp (W : Family A B m) (S : Split m P) :
    error W P = (↑(((m:ℝ) - ∑ j, S.avg j) - deficit P) : ℂ) • 1 -
      fluctuation W S - ∑ j, mix W j (S.large j) := by
  have he j : mix W j (scale P) = mix W j (S.small j) + mix W j (S.large j) := by
    rw [← mix_add, S.split]
  change (m : ℂ) • (1 : Mat A B) - (∑ j, mix W j (scale P)) - (deficit P : ℂ) • 1 = _
  simp only [he, sum_add_distrib, fluctuation, sum_sub_distrib, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_sum, sub_smul, sum_smul]
  abel

lemma error_le (W : Family A B m) (S : Split m P) (hp : density P) :
    loss (error W P) ≤ 4/3 + loss (fluctuation W S) + 24/7 := by
  have := hp.nonempty
  rw [decomp W S]
  refine (loss_sub_le _ _).trans (add_le_add ((loss_sub_le _ _).trans
    (add_le_add ?_ le_rfl)) ((loss_sum_le _ _).trans ?_))
  · rw [loss_smul, loss_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.sqrt_le_sqrt S.round).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  · exact (sum_le_sum (fun j _ => loss_mix W j (S.large j))).trans S.high

end
end QuantumCDS.Estimate
