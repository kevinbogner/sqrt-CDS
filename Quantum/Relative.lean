import Quantum.LogSeries

/-!
# Relative perturbations

If the perturbation lies between the positive and negative base, so
does its normalization by the shifted base. Taking the trace of the
product of the two order differences controls the sum of squares.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


def Relative (P M : Mat K) : Prop := 0 ≤ P + M ∧ 0 ≤ P - M

variable {P M : Mat K}

omit [Fintype K] in
theorem Relative.le {P M : Mat K} (h : Relative P M) : M ≤ P := sub_nonneg.mp h.2

omit [Fintype K] in
theorem Relative.ge {P M : Mat K} (h : Relative P M) : -P ≤ M := neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact h.1)

omit [Fintype K] in
theorem Relative.herm (h : Relative P M) (hp : 0 ≤ P) : M.IsHermitian := by
  simpa only [add_sub_cancel_left] using h.1.posSemidef.isHermitian.sub hp.posSemidef.isHermitian

omit [Fintype K] in
theorem Relative.shrink (h : Relative P M) (hp : 0 ≤ P) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ P - t • M := by
  have he : P - t • M = (1-t) • P + t • (P - M) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  exact add_nonneg (hp.posSemidef.smul (sub_nonneg.mpr ht')).nonneg (h.2.posSemidef.smul ht).nonneg

variable [DecidableEq K]

theorem Relative.trace_bound (h : Relative P M) :
    (M^2).trace.re ≤ (P^2).trace.re := by
  have he := Choi.trace_nonneg h.1 h.2
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, trace_add, trace_sub, trace_sub,
    trace_mul_comm M P, Complex.add_re, Complex.sub_re, Complex.sub_re] at he
  rw [sq,sq]
  linarith

theorem Relative.wrap (h : Relative P M) (hp : 0 ≤ P) (u : ℝ) :
    Relative (Uniform.wrap P P u) (Uniform.wrap P M u) := by
  unfold Relative Uniform.wrap
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hx := (h.1.posSemidef.mul_mul_conjTranspose_same (rad P u)).nonneg
  have hy := (h.2.posSemidef.mul_mul_conjTranspose_same (rad P u)).nonneg
  rw [rad_star hp.posSemidef.isHermitian] at hx hy
  exact ⟨hx,hy⟩

theorem wrap_range (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) : wrap P P u ∈ Set.Icc (0:Mat K) 1 := by
  have hx := (hp.posSemidef.mul_mul_conjTranspose_same (rad P u)).nonneg
  have hy := (((zero_le_one : (0:Mat K) ≤ 1).posSemidef.smul hu.le).mul_mul_conjTranspose_same (rad P u)).nonneg
  rw [rad_star hp.posSemidef.isHermitian] at hx hy
  refine ⟨hx,?_⟩
  rw [← rad_shift hp hu, Matrix.mul_add, Matrix.add_mul]
  exact le_add_of_nonneg_right hy

omit [DecidableEq K] in
theorem trace_good {F : ℝ → Mat K} (h : ContinuousOn F (Set.Ioi 0)) :
    Good (fun u => (F u).trace.re) :=
  Complex.continuous_re.comp_continuousOn (continuous_id.matrix_trace.comp_continuousOn h)

theorem squareMass_good (hp : 0 ≤ P) : Good (squareMass P) :=
  trace_good ((wrap_cont hp.posSemidef.isHermitian P).pow 2)

def trMoment (P M : Mat K) (n : ℕ) (u : ℝ) := ((wrap P M u)^n).trace.re

theorem trMoment_good (hp : 0 ≤ P) (M : Mat K) (n : ℕ) : Good (trMoment P M n) :=
  trace_good ((wrap_cont hp.posSemidef.isHermitian M).pow n)

theorem local_expansion (hp : 0 ≤ P) (h : Relative P M) {t u : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hu : 0 < u) (n : ℕ) :
    |(∑ k ∈ range (n+1), coeff t k * trMoment P M (k+1) u) -
      (shifted P u - shifted (P - t • M) u)| ≤
        2 * t^(n+2) * squareMass P u := by
  have hs := rad_shift hp hu
  have hn := h.wrap hp u
  have hw := wrap_range hp hu
  have hb := h.shrink hp ht.le (by linarith : t ≤ 1)
  have he : rad P u * (P - t • M + u • (1 : Mat K)) * rad P u = 1 - t • wrap P M u := by
    rw [sub_add_eq_add_sub, Matrix.mul_sub, Matrix.sub_mul, hs, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [logDet_ratio hp hb hu _ hs, he, sub_neg_eq_add]
  exact (trace_expansion n (hn.herm hw.1) ((neg_le_neg hw.2).trans hn.ge)
    (hn.le.trans hw.2) ht ht').trans
    (mul_le_mul_of_nonneg_left hn.trace_bound (by positivity))

theorem global_expansion (hp : 0 ≤ P) (h : Relative P M)
    {t T : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hT : 0 ≤ T) (n : ℕ) :
    |(∑ k ∈ range (n+1), coeff t k * avg (trMoment P M (k+1)) T) -
      avg (fun u => shifted P u - shifted (P - t • M) u) T| ≤
        2 * t^(n+2) * avg (squareMass P) T := by
  have h1 (k : ℕ) : Good (fun u => coeff t k * trMoment P M (k+1) u) :=
    continuousOn_const.mul (trMoment_good hp M _)
  have h2 := continuousOn_finsetSum (range (n+1)) (fun k _ => h1 k)
  have h3 : Good (fun u => shifted P u - shifted (P - t • M) u) := (shifted_good hp).sub (shifted_good (h.shrink hp ht.le (by linarith : t ≤ 1)))
  have hh := avg_bound hT (h2.sub h3)
    (continuousOn_const.mul (squareMass_good hp)) (fun _ hu => local_expansion hp h ht ht' hu n)
  change |avg (fun u => (∑ k ∈ range (n+1), coeff t k * trMoment P M (k+1) u) -
    (shifted P u - shifted (P - t • M) u)) T| ≤ avg (fun u => 2 * t^(n+2) * squareMass P u) T at hh
  rw [avg_sub hT h2 h3, avg_sum _ hT h1] at hh
  simpa only [avg_mul] using hh

end
end QuantumCDS.Uniform
