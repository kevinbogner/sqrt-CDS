import Quantum.Operator

/-!
# Finite logarithmic partitions

Use N shifts of intervals of width N on the real line. Two points at
distance at most one are separated by at most one shift. We apply this
to logarithms of eigenvalues. Rounding down the left endpoint in the
original scale gives a positive integer number of copies after adding one.
-/
namespace QuantumCDS.Flat
noncomputable section

variable {N : ℕ}

private def index (s : Fin N) (x : ℝ) : ℤ := ⌊(x + s.val) / N⌋

private def lower (s : Fin N) (x : ℝ) : ℤ := index s x * N - s.val

private theorem covers (s : Fin N) (x : ℝ) :
    (lower s x : ℝ) ≤ x ∧ x < lower s x + N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt s.isLt
  have h1 := (le_div_iff₀ hn).mp (Int.floor_le ((x + s.val) / N))
  have h2 := (div_lt_iff₀ hn).mp (Int.lt_floor_add_one ((x + s.val) / N))
  simp only [lower, index, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  constructor <;> linarith

private theorem right_boundary (s : Fin N) {x y : ℝ} (h : x ≤ y)
    (h' : index s x ≠ index s y) : x < lower s y := by
  have he : index s x ≤ index s y := by
    unfold index
    apply Int.floor_mono
    gcongr
  have hs : (index s x : ℝ) + 1 ≤ (index s y : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne he h')
  have hc := (covers s x).2
  simp only [lower, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hc ⊢
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ))]

private theorem at_most_one_ordered {s t : Fin N} {x y : ℝ} (h : x ≤ y) (h' : y ≤ x+1)
    (hs : index s x ≠ index s y) (ht : index t x ≠ index t y) : s = t := by
  have hi {i j : ℤ} (h1 : x < i) (h2 : (j:ℝ) ≤ y) : j ≤ i := by
    apply Int.lt_add_one_iff.mp
    exact_mod_cast (by linarith : (j:ℝ) < i+1)
  have he : lower s y = lower t y :=
    le_antisymm (hi (right_boundary t h ht) (covers s y).1)
      (hi (right_boundary s h hs) (covers t y).1)
  have hm : (s.val : ℤ) ≡ t.val [ZMOD N] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨index t y - index s y, ?_⟩
    unfold lower at he
    linarith
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast t.isLt)] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem at_most_one {s t : Fin N} {x y : ℝ} (h : x ≤ y+1) (h' : y ≤ x+1)
    (hs : index s x ≠ index s y) (ht : index t x ≠ index t y) : s = t := by
  rcases le_total x y with hxy | hyx
  · exact at_most_one_ordered hxy h' hs ht
  · exact at_most_one_ordered hyx h (Ne.symm hs) (Ne.symm ht)

private def coord (T x : ℝ) : ℝ := Real.logb 2 x / Real.logb 2 T

private def endpoint (T : ℝ) (s : Fin N) (x : ℝ) : ℝ :=
  (lower s (coord T x) : ℝ) * Real.logb 2 T

def copies (n : ℕ) (T : ℝ) (s : Fin N) (x : ℝ) : ℕ :=
  if 0 < x then ⌊n * (2:ℝ)^endpoint T s x⌋₊ + 1 else 1

theorem copies_pos (n : ℕ) (T : ℝ) (s : Fin N) (x : ℝ) : 1 ≤ copies n T s x := by
  unfold copies
  split <;> omega

variable {n : ℕ} {T x y : ℝ}

private theorem lower_bound (hT : 1 < T) (s : Fin N) (x : ℝ) :
    endpoint T s x ≤ Real.logb 2 x ∧
    Real.logb 2 x ≤ N * Real.logb 2 T + endpoint T s x := by
  have hT' := Real.logb_pos (by norm_num : (1:ℝ) < 2) hT
  obtain ⟨h1,h2⟩ := covers s (coord T x)
  exact ⟨(le_div_iff₀ hT').mp h1, by
    unfold endpoint
    rw [add_comm, ← add_mul]
    exact (div_le_iff₀ hT').mp h2.le⟩

theorem copies_le (n : ℕ) (hT : 1 < T) (s : Fin N) (hx : 0 ≤ x) :
    (copies n T s x : ℝ) ≤ n * x + 1 := by
  unfold copies
  split
  next hx' =>
    push_cast
    gcongr
    have hu : (2:ℝ)^endpoint T s x ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (lower_bound hT s x).1).trans_eq (Real.rpow_logb (by norm_num) (by norm_num) hx')
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  next => simp [mul_nonneg (Nat.cast_nonneg n) hx]

theorem le_copies (n : ℕ) (hT : 1 < T) (s : Fin N) (hx : 0 ≤ x) :
    x * n ≤ (2:ℝ)^(N * Real.logb 2 T) * (copies n T s x : ℝ) := by
  rcases eq_or_lt_of_le hx with h|h
  · subst x
    rw [zero_mul]
    positivity
  have hu := (Real.logb_le_iff_le_rpow (by norm_num) h).mp (lower_bound hT s x).2
  rw [Real.rpow_add (by norm_num)] at hu
  rw [copies, ite_eq_left h]
  push_cast
  calc
    _ ≤ ((2:ℝ)^(N * Real.logb 2 T) * 2^endpoint T s x) * n :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (2:ℝ)^(N * Real.logb 2 T) * (n * 2^endpoint T s x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)

private theorem coord_le (hT : 1 < T) (hx : 0 < x) (hy : 0 < y) (h : x ≤ T*y) :
    coord T x ≤ coord T y + 1 := by
  have hT' : 0 < T := by linarith
  have hm := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx h
  rw [Real.logb_mul hT'.ne' hy.ne'] at hm
  unfold coord
  rw [← div_self (Real.logb_pos (by norm_num : (1:ℝ) < 2) hT).ne', ← add_div, add_comm]
  exact div_le_div_of_nonneg_right hm (Real.logb_pos (by norm_num) hT).le

theorem separated_unique (n : ℕ) (hT : 1 < T) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ T*y) (hyx : y ≤ T*x) {s t : Fin N}
    (hs : copies n T s x ≠ copies n T s y) (ht : copies n T t x ≠ copies n T t y) :
    s = t := by
  apply at_most_one (coord_le hT hx hy hxy) (coord_le hT hy hx hyx)
  · intro h
    apply hs
    simp only [copies, ite_eq_left hx, ite_eq_left hy, endpoint, lower, h]
  · intro h
    apply ht
    simp only [copies, ite_eq_left hx, ite_eq_left hy, endpoint, lower, h]

end
end QuantumCDS.Flat
