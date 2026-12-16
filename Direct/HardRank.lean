import Direct.HardState

/-! Each sampled local product contributes one term to horizontal rank,
and completing the probability distribution adds only one constant term. -/
namespace ExplicitCDS.Direct.Diag
open Finset QuantumCDS
noncomputable section

variable {m l n : ℕ}

private def base : Option (Fin m) → ℝ
  | none => 1/2
  | some _ => 0

private def coeff : Option (Fin m) → Q → Bool → Fin m → ℝ
  | none, _, _, _ => -1/2
  | some k, q, s, i => if i = k then (if s = bit q then 1 else 0) else 0

private theorem packet_linear (c : Bool → Fin m → ℝ) (k : Option (Fin m)) (q : Q) :
    packet c k q = base k + ∑ s, ∑ i, coeff k q s i * c s i := by
  cases k with
  | none =>
    simp only [packet, base, coeff, Fintype.sum_bool, ← mul_sum, sum_add_distrib]
    ring
  | some k =>
    simp only [packet, base, coeff, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq',
      zero_add]

abbrev Labels (m l : ℕ) := Option (Bool × Fin m × Fin l)

private theorem separate (P : Weights n (Fin m) (Fin l)) (hP : Admissible P) :
    ∃ (A : Word n → Option (Fin m) → Q → Labels m l → ℝ)
      (B : Word n → Labels m l → ℝ),
      ∀ x y k q, packet (weight P x y) k q = ∑ t, A x k q t * B y t := by
  have hh (s : Bool) (i : Fin m) (j : Fin l) := hP.1 s i j
  unfold Split at hh
  choose a b hab using hh
  let A (x : Word n) (k : Option (Fin m)) (q : Q) : Labels m l → ℝ
    | none => base k
    | some (s,i,j) => coeff k q s i * (a s i j x / l / (4*m))
  let B (y : Word n) : Labels m l → ℝ
    | none => 1
    | some (s,i,j) => b s i j y
  refine ⟨A,B,fun x y k q => ?_⟩
  rw [packet_linear, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, A, B, mul_one]
  refine congrArg (base k + ·) (sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_)
  rw [weight, cell, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [hab, sum_div, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem table_rank (P : Weights n (Fin m) (Fin l)) (hP : Admissible P) :
    HasRank (table P) (Fintype.card (Labels m l)) := by
  obtain ⟨A,B,h⟩ := separate P hP
  let e := (Fintype.equivFin (Labels m l)).symm
  refine ⟨fun x i j a => if i = j then A x i.2 i.1 (e a) else 0,
    fun y _ _ a => B y (e a), ?_⟩
  rintro x y i j ⟨⟩ ⟨⟩
  by_cases hij : i = j
  · subst j
    simp only [table, state, Matrix.diagonal_apply_eq, h, ↓reduceIte,
      Complex.ofReal_sum, Complex.ofReal_mul]
    exact (e.sum_comp (fun t => (A x i.2 i.1 t : ℂ) * B y t)).symm
  · simp [table, state, hij]

end
end ExplicitCDS.Direct.Diag
