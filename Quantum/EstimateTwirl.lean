import Quantum.Estimate

/-!
# Twirling with independent local signed permutations

Flipping one output sign kills each off-diagonal entry. Swapping two
outputs shows that every diagonal entry has the same expectation. The
trace determines this common value.
-/

namespace QuantumCDS.Estimate
open Matrix Finset
open scoped Kronecker BigOperators
noncomputable section

abbrev Draw (A : Type) := (A → Bool) × Equiv.Perm A
abbrev Pair (A B : Type) := Draw A × Draw B

variable {A B : Type} [DecidableEq A] [DecidableEq B]

private def sign (b : Bool) : ℂ := if b then -1 else 1

private lemma sign_star (b : Bool) : star (sign b) = sign b := by cases b <;> simp [sign]

private lemma sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

def signed (r : Draw A) : Matrix A A ℂ :=
  fun i j => if r.2 i = j then sign (r.1 i) else 0

def tensor (r : Pair A B) := signed r.1 ⊗ₖ signed r.2

private def perm (r : Pair A B) (i : A × B) : A × B :=
  (r.1.2 i.1, r.2.2 i.2)

private def phase (r : Pair A B) (i : A × B) := sign (r.1.1 i.1) * sign (r.2.1 i.2)

private lemma tensor_entry (r : Pair A B) (i j : A × B) :
    tensor r i j = if perm r i = j then phase r i else 0 := by
  rw [tensor, kroneckerMap_apply]
  by_cases ha : r.1.2 i.1 = j.1 <;> by_cases hb : r.2.2 i.2 = j.2 <;>
    simp [signed, perm, phase, Prod.ext_iff, ha, hb]

variable [Fintype A] [Fintype B]

lemma signed_unitary (r : Draw A) : (signed r)ᴴ * signed r = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  rw [mul_apply, one_apply]
  simp only [signed, conjTranspose_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  by_cases h : i = j
  · subst j
    simp [sign_star, sign_sq]
  · simp [h, Ne.symm h]

lemma tensor_unitary (r : Pair A B) : (tensor r)ᴴ * tensor r = 1 := by
  rw [tensor, conjTranspose_kronecker, ← mul_kronecker_mul, signed_unitary, signed_unitary,
    one_kronecker_one]

def twirl (r : Pair A B) (M : Matrix (A × B) (A × B) ℂ) := tensor r * M * (tensor r)ᴴ

private lemma twirl_entry (r : Pair A B) (M : Matrix (A × B) (A × B) ℂ) (i j : A × B) :
    twirl r M i j = phase r i * M (perm r i) (perm r j) * phase r j := by
  simp only [twirl, mul_apply, tensor_entry, conjTranspose_apply, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte, apply_ite star, star_zero, mul_ite, mul_zero, phase, star_mul, sign_star]
  ring

private def flip (i : A) (s : A → Bool) (x : A) := if i = x then !s x else s x

omit [Fintype A] in
private lemma flip_twice (i : A) (s : A → Bool) : flip i (flip i s) = s := by
  funext x
  by_cases h : i = x <;> simp [flip, h]

private def turn (i : A) : Equiv.Perm (Draw A) :=
  Equiv.prodCongr (⟨flip i, flip i, flip_twice i, flip_twice i⟩ : Equiv.Perm (A → Bool))
    (Equiv.refl _)

private lemma offdiag (M : Matrix (A × B) (A × B) ℂ) {i j : A × B} (h : i ≠ j) :
    (𝔼 r, twirl r M i j) = 0 := by
  have he : (𝔼 r, twirl r M i j) = (𝔼 r, -(twirl r M i j)) := by
    by_cases ha : i.1 = j.1
    · have hb : i.2 ≠ j.2 := fun hb => h (Prod.ext ha hb)
      apply Fintype.expect_equiv (Equiv.prodCongr (Equiv.refl _) (turn i.2))
      intro r
      simp [twirl_entry, phase, perm, turn, flip, hb, sign_not]
    · apply Fintype.expect_equiv (Equiv.prodCongr (turn i.1) (Equiv.refl _))
      intro r
      simp [twirl_entry, phase, perm, turn, flip, ha, sign_not]
  rw [expect_neg_distrib] at he
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from by norm_num)
  rw [two_mul, mul_zero, ← sub_neg_eq_add, sub_eq_zero.mpr he]

private lemma twirl_diag (r : Pair A B) (M : Matrix (A × B) (A × B) ℂ) (i : A × B) :
    twirl r M i i = M (perm r i) (perm r i) := by
  rw [twirl_entry, mul_right_comm, phase, mul_mul_mul_comm (sign _) (sign _), sign_sq, sign_sq,
    one_mul, one_mul]

private def exchange (i j : A) : Equiv.Perm (Draw A) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight (Equiv.swap i j))

private lemma diag_eq (M : Matrix (A × B) (A × B) ℂ) (i j : A × B) :
    (𝔼 r, twirl r M i i) = (𝔼 r, twirl r M j j) := by
  apply Fintype.expect_equiv (Equiv.prodCongr (exchange i.1 j.1) (exchange i.2 j.2))
  intro r
  simp [twirl_diag, perm, exchange, Equiv.Perm.mul_apply]

lemma unbiased [Nonempty A] [Nonempty B] (M : Matrix (A × B) (A × B) ℂ)
    {a : ℝ} (ht : M.trace = (Fintype.card (A × B) : ℂ) * (a:ℂ)) (i j : A × B) :
    (𝔼 r, twirl r M i j) = ((a:ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) i j := by
  rw [Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one]
    apply mul_left_cancel₀ (show (Fintype.card (A × B) : ℂ) ≠ 0 from by exact_mod_cast Fintype.card_ne_zero)
    calc
      _ = ∑ _k : A × B, 𝔼 r, twirl r M i i := by simp
      _ = ∑ k : A × B, 𝔼 r, twirl r M k k := sum_congr rfl fun k _ => diag_eq M i k
      _ = 𝔼 r, (twirl r M).trace := by simp only [trace, diag_apply, expect_sum_comm]
      _ = M.trace := by
        have htr r : (twirl r M).trace = M.trace := by
          rw [twirl, trace_mul_cycle, tensor_unitary, one_mul]
        simp only [htr, Fintype.expect_const]
      _ = _ := ht
  · rw [ite_eq_right h, mul_zero, offdiag M h]

end
end QuantumCDS.Estimate
