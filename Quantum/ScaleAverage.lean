import Quantum.ScaleSchur

/-! # The loss in score from integrating damped scalar filters -/
namespace QuantumCDS.Uniform.Scale
noncomputable section
open Matrix Choi Filter Finset Loss
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

structure Profile (q : Polynomial ℝ) (α L : ℝ) : Prop where
  pos : 0 < α
  mass : 0 < L
  nn : ∀ a, 0 ≤ a → ∀ u, 0 < u → 0 ≤ kernel q a u
  upper : ∀ a, 0 ≤ a → ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ L
  lower : ∀ a b, 0 < a → α^2*a ≤ b → b ≤ a →
    ∀ᶠ T in atTop, (1-α)*L ≤ avg (fun u => damp q a u * damp q b u) T

variable {q : Polynomial ℝ} {a b α L : ℝ}

def err (q : Polynomial ℝ) (L T a b : ℝ) :=
  L - avg (fun u => damp q a u * damp q b u) T

theorem err_symm (T : ℝ) : err q L T a b = err q L T b a := by
  unfold err
  simp only [mul_comm (damp q a _)]

private theorem damp_range (h : Profile q α L) (ha : 0 ≤ a) {u : ℝ} (hu : 0 < u) :
    0 ≤ damp q a u ∧ damp q a u ≤ kernel q a u := by
  have hn := h.nn _ ha _ hu
  exact ⟨mul_nonneg (by positivity) hn, mul_le_of_le_one_left hn
    ((div_le_iff₀ (by positivity : 0 < a+u)).mpr (by linarith))⟩

theorem err_range (h : Profile q α L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ T in atTop, 0 ≤ err q L T a b ∧ err q L T a b ≤ L := by
  filter_upwards [eventually_ge_atTop (0:ℝ),h.upper a ha,h.upper b hb] with T ht h1 h2
  have hca : Good (fun u => (kernel q a u)^2) := (kernel_good ha q).pow 2
  have hcb : Good (fun u => (kernel q b u)^2) := (kernel_good hb q).pow 2
  have hcc : Good (fun u => 2 * (damp q a u * damp q b u)) :=
    continuousOn_const.mul ((damp_good ha q).mul (damp_good hb q))
  have hu := avg_le ht hcc (hca.add hcb) fun u hu => by
    obtain ⟨ha',ha''⟩ := damp_range h ha hu
    obtain ⟨hb',hb''⟩ := damp_range h hb hu
    rw [Pi.add_apply]
    nlinarith [mul_le_mul ha'' hb'' hb' (ha'.trans ha''), sq_nonneg (kernel q a u - kernel q b u)]
  change avg (fun u => 2 * (damp q a u * damp q b u)) T ≤
    avg (fun u => (kernel q a u)^2 + (kernel q b u)^2) T at hu
  rw [avg_mul, avg_add ht hca hcb] at hu
  refine ⟨sub_nonneg.mpr (by linarith), sub_le_self _ ?_⟩
  exact intervalIntegral.integral_nonneg (cutoff_order ht) fun u hu => by
    have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    exact mul_nonneg (damp_range h ha hu').1 (damp_range h hb hu').1

theorem err_weight (h : Profile q α L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ᶠ T in atTop, b * err q L T a b ^ 2 ≤ a * (α*L)^2 := by
  by_cases hab : α^2*a ≤ b ∧ 0 < a
  · filter_upwards [err_range h ha hb,h.lower a b hab.2 hab.1 hba] with T he hl
    have h' : err q L T a b ≤ α*L := by unfold err; linarith
    exact mul_le_mul hba (pow_le_pow_left₀ he.1 h' 2) (sq_nonneg _) ha
  have hba' : b ≤ α^2*a := by
    by_contra! h'
    exact hab ⟨h'.le,lt_of_le_of_ne ha (by intro h0; rw [← h0,mul_zero] at h'; linarith)⟩
  filter_upwards [err_range h ha hb] with T he
  exact (mul_le_mul hba' (pow_le_pow_left₀ he.1 he.2 2) (sq_nonneg _) (by positivity)).trans_eq
    (by ring)

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {A B : Mat I}

def profileD (q : Polynomial ℝ) (d : I → ℝ) (u : ℝ) : Mat I := D (fun i => damp q (d i) u)

private theorem pair_profile (q : Polynomial ℝ) (d : I → ℝ) (A B : Mat I) (u : ℝ) :
    pair A (profileD q d u * B * profileD q d u) =
    ∑ i, ∑ j, (A i j * B j i).re * (damp q (d i) u * damp q (d j) u) := by
  rw [← weight_score]
  congr 1
  ext i j
  rw [profileD, D, Matrix.mul_diagonal, Matrix.diagonal_mul,weight,Complex.ofReal_mul]
  ring

private theorem score_error (q : Polynomial ℝ) (L : ℝ) (A B : Mat I) (hd : ∀ i, 0 ≤ d i)
    {T : ℝ} (hT : 0 ≤ T) :
    L * pair A B - avg (fun u => pair A (profileD q d u * B * profileD q d u)) T =
      pair A (weight (fun i j => err q L T (d i) (d j)) B) := by
  have he : pair A B = ∑ i, ∑ j, (A i j * B j i).re := by
    simp only [pair, Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  let g (i j : I) (u : ℝ) := (A i j * B j i).re * (damp q (d i) u * damp q (d j) u)
  have hc (i j : I) : Good (g i j) :=
    continuousOn_const.mul ((damp_good (hd i) q).mul (damp_good (hd j) q))
  have hg (i : I) : Good (fun u => ∑ j, g i j u) := continuousOn_finsetSum _ fun j _ => hc i j
  simp_rw [pair_profile]
  rw [he,weight_score,avg_sum univ hT hg, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum univ hT (hc i), Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold g err
  rw [avg_mul]
  ring

theorem lower_average (h : Profile q α L) (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (ha : 0 ≤ A) (ht : A.trace.re = 1) (hA : A ≤ 2 * D d) (hB : B.IsHermitian) (hb : ‖B‖ ≤ 2) :
    ∀ᶠ T in atTop, L*pair A B - 18*(α*L) ≤
      avg (fun u => pair A (profileD q d u * B * profileD q d u)) T := by
  have hev : ∀ᶠ T in atTop, ∀ i j, d j ≤ d i →
      d j * err q L T (d i) (d j) ^ 2 ≤ d i * (α*L)^2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : d j ≤ d i
    · exact (err_weight h (hd i) (hd j) hij).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [hev,eventually_ge_atTop (0:ℝ)] with T hh hT
  rw [sub_le_comm, score_error q L A B hd hT]
  exact symmetric_score_bound hd hs ha ht hA hB hb (mul_pos h.pos h.mass)
    (fun _ _ => err_symm T) hh

end
end QuantumCDS.Uniform.Scale
