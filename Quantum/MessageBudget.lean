import Quantum.Operator

/-!
# Size of the compressed output table

There are `(2^n D)^2` scalar entries for messages of total dimension
`D / 2`. Sampling to precision `ξ / D^2` gives a rank whose logarithm
is linear in the communication, log input length and log precision.
-/
namespace QuantumCDS
namespace Message

private theorem log_entries (n : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Real.log (2 + 4*((2:ℝ)^n * D)^2) ≤ 6*(n+2)*D := by
  have hD' : 0 < D := by linarith
  have h1 : 1 ≤ ((2:ℝ)^n * D)^2 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD)
  calc
    _ ≤ Real.log (6 * ((2:ℝ)^n * D)^2) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 6 + 2 * (n * Real.log 2 + Real.log D) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) hD'.ne', Real.log_pow]
      norm_num
    _ ≤ _ := by
      have hn : (0:ℝ) ≤ n := by positivity
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by norm_num : (0:ℝ) < 2)) hn
      nlinarith [Real.log_le_sub_one_of_pos hD',
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem log_rank (n : ℕ) {D ξ r : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξ1 : ξ < 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1 + 256 * Real.log (2 + 4*((2:ℝ)^n * D)^2) / (ξ/D^2)^2) :
    Real.logb 2 (1+r) ≤ 64*(Real.logb 2 D + Real.logb 2 ((n:ℝ)+2) + Real.logb 2 (1/ξ)) := by
  have hD' : 0 < D := by linarith
  have hi : 1 ≤ 1/ξ := (le_div_iff₀ hξ).mpr (by linarith)
  have hn : (2:ℝ) ≤ n+2 := by simp
  have hproduct : 1 ≤ (n+2) * D^5 * (1/ξ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)) (one_le_pow₀ hi)
  have hbound : 1 + r ≤ 2^11 * (n+2) * D^5 * (1/ξ)^2 := by
    calc
      _ ≤ 1 + (1 + 256 * (6*(n+2)*D) / (ξ/D^2)^2) := by
        refine add_le_add_right (hr'.trans ?_) _
        gcongr
        exact log_entries n hD
      _ = 2 + 1536 * ((n+2) * D^5 * (1/ξ)^2) := by field_simp; ring
      _ ≤ _ := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le hb (by positivity) hbound
  have hself := Real.logb_self_eq_one hb
  have hlogn := Real.logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) hn
  rw [hself] at hlogn
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, hself] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith [Real.logb_nonneg hb hD, Real.logb_nonneg hb hi]

theorem log_dim (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    Real.logb 2 (Fintype.card ((Q × U) × V)) = 1 + communication U V := by
  have hu : 0 < (Fintype.card U : ℝ) := by positivity
  have hv : 0 < (Fintype.card V : ℝ) := by positivity
  simp only [communication, Q, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [Real.logb_mul (by positivity) hv.ne', Real.logb_mul (by norm_num) hu.ne',
    Real.logb_self_eq_one (by norm_num), add_assoc]

theorem dim_le (n : ℕ) (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    (Fintype.card ((Q × U) × V) : ℝ) ≤ (2:ℝ)^(64*budget n (communication U V)) := by
  have hb : (1:ℝ) < 2 := by norm_num
  apply (Real.logb_le_iff_le_rpow hb (by positivity)).mp
  unfold budget
  rw [← log_dim]
  have hD : 1 ≤ (Fintype.card ((Q × U) × V) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ((Q × U) × V))
  linarith [Real.logb_nonneg hb hD, Real.logb_nonneg hb
    (by linarith [(by positivity : (0:ℝ) ≤ n)] : 1 ≤ (n:ℝ)+2)]

end Message
end QuantumCDS
