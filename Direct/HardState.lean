import Direct.HardDecoder

/-! A subprobability distribution over pairs of bits and indices is
completed by placing the unused mass uniformly on a fresh index. -/
namespace ExplicitCDS.Direct.Diag
open Finset QuantumCDS
open scoped BigOperators
noncomputable section

variable {m l n : ℕ}

def bit (s : Q) : Bool := decide (s = 1)

def packet (c : Bool → Fin m → ℝ) : Option (Fin m) → Q → ℝ
  | none, _ => (1 - ∑ i, (c false i + c true i)) / 2
  | some i, s => c (bit s) i

@[simp] theorem bit_zero : bit 0 = false := by decide
@[simp] theorem bit_one : bit 1 = true := by decide

private theorem packet_density (c : Bool → Fin m → ℝ) (hc : ∀ s i, 0 ≤ c s i)
    (ht : ∑ i, (c false i + c true i) ≤ 1) :
    density (state (packet c)) := by
  apply state_density
  · intro i s
    cases i
    · exact div_nonneg (sub_nonneg.mpr ht) (by norm_num)
    · exact hc _ _
  · simp only [Fintype.sum_option, packet, bit_zero, bit_one]
    ring

private theorem packet_best (c : Bool → Fin m → ℝ) :
    best (state (packet c)) = 1/4 + (∑ i, |c false i - c true i|) / 4 := by
  simp only [state_best, Fintype.sum_option, packet, bit_zero, bit_one, max_self]
  have h (i : Fin m) :
      max (c false i) (c true i) = ((c false i + c true i) + |c false i - c true i|) / 2 := by
    rcases le_total (c false i) (c true i) with hi|hi
    · rw [max_eq_right hi, abs_of_nonpos (sub_nonpos.mpr hi)]
      ring
    · rw [max_eq_left hi, abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
  simp_rw [h, ← sum_div, sum_add_distrib]
  ring

variable (P : Weights n (Fin m) (Fin l))

def weight (x y : Word n) (s : Bool) (i : Fin m) : ℝ := cell P s i x y / (4*m)

def table : Table n (Q × Option (Fin m)) Unit :=
  fun x y => state (packet (weight P x y))

theorem table_density [NeZero m] (hP : Admissible P) (x y : Word n) :
    density (table P x y) := by
  apply packet_density
  · intro s i
    rw [weight, cell, Fintype.expect_eq_sum_div_card]
    exact div_nonneg (div_nonneg (sum_nonneg fun j _ => hP.2.1 s i j x y)
      (by positivity)) (by positivity)
  · have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hh := hP.2.2 x y
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)] at hh
    simp only [weight, ← add_div, ← sum_div]
    exact (div_le_one (by positivity : 0 < 4*(m:ℝ))).mpr hh

theorem table_best (x y : Word n) :
    best (table P x y) = 1/4 + empirical P x y / 16 := by
  rw [table, packet_best, empirical, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [weight, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 4*(m:ℝ)),
    ← sum_div]
  ring

end
end ExplicitCDS.Direct.Diag
