import Quantum.ChoiPair

/-!
# Scalar functions in the decoder algorithm

Clipping to [0,2] is a metric projection. The positive part of the excess
over one gives the penalty. A second piecewise linear clip, equal to one
up to one and zero above two, suffices to repair the partial trace.
-/
namespace QuantumCDS.Choi
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A Y : Matrix K K ℂ}

def Box (A : Matrix K K ℂ) : Prop := 0 ≤ A ∧ A ≤ 2

def clip (A : Matrix K K ℂ) : Matrix K K ℂ := cfc (fun x : ℝ => min 2 (max x 0)) A

def excess (A : Matrix K K ℂ) : Matrix K K ℂ := cfc (fun x : ℝ => max (x-1) 0) A

def shrink (A : Matrix K K ℂ) : Matrix K K ℂ := cfc (fun x : ℝ => max 0 (min 1 (2-x))) A

private theorem map_two : algebraMap ℝ (Matrix K K ℂ) 2 = 2 := by
  rw [← (one_add_one_eq_two : (1:ℝ)+1=2), map_add, map_one, one_add_one_eq_two]

theorem clip_box (ha : A.IsHermitian) : Box (clip A) := by
  have h := ha.isSelfAdjoint
  refine ⟨cfc_nonneg fun x _ => le_min (by norm_num) (le_max_right _ _), ?_⟩
  have he := (cfc_le_iff (fun x : ℝ => min 2 (max x 0)) (fun _ => 2) A).mpr
    (fun x _ => min_le_left _ _)
  rw [cfc_const (2:ℝ) A h, map_two] at he
  exact he

theorem clip_ineq (ha : A.IsHermitian) (hy : Box Y) :
    pair (A-clip A) (Y-clip A) ≤ 0 := by
  have h := ha.isSelfAdjoint
  let L := cfc (fun x : ℝ => max (-x) 0) A
  let H := cfc (fun x : ℝ => max (x-2) 0) A
  have hl : 0 ≤ L := cfc_nonneg fun _ _ => le_max_right _ _
  have hh : 0 ≤ H := cfc_nonneg fun _ _ => le_max_right _ _
  have he : A - clip A = H-L := by
    have he' : (fun x : ℝ => x - min 2 (max x 0)) =
        fun x => max (x-2) 0 - max (-x) 0 := by
      funext x
      simp only [min_def,max_def]
      split_ifs <;> linarith
    have he'' := congrArg (fun f => cfc f A) he'
    change cfc (fun x : ℝ => id x - _) A = _ at he''
    rw [cfc_sub id (fun x : ℝ => min 2 (max x 0)) A, cfc_id ℝ A h,
      cfc_sub (fun x : ℝ => max (x-2) 0) (fun x => max (-x) 0) A] at he''
    exact he''
  have hlo : pair L (clip A) = 0 := by
    unfold pair L clip
    rw [← cfc_mul (fun x : ℝ => max (-x) 0) (fun x => min 2 (max x 0)) A, show (fun x : ℝ => max (-x) 0 * min 2 (max x 0)) = 0 by
      funext x
      rcases le_total x 0 with hx|hx
      · simp [max_eq_right hx]
      · simp [max_eq_right (neg_nonpos.mpr hx)], cfc_zero ℝ A]
    simp
  have hhi : pair H (clip A) = pair H 2 := by
    have hm : H * clip A = H * 2 := by
      have he' : (fun x : ℝ => max (x-2) 0 * min 2 (max x 0)) =
          fun x => max (x-2) 0 * 2 := by
        funext x
        rcases le_total x 2 with hx|hx
        · simp [max_eq_right (sub_nonpos.mpr hx)]
        · rw [min_eq_left (hx.trans (le_max_left _ _))]
      have he'' := congrArg (fun f => cfc f A) he'
      rw [cfc_mul (fun x : ℝ => max (x-2) 0) (fun x => min 2 (max x 0)) A,
        cfc_mul (fun x : ℝ => max (x-2) 0) (fun _ => 2) A, cfc_const (2:ℝ) A h,
        map_two] at he''
      exact he''
    rw [pair, pair, hm]
  rw [he, pair_sub, pair_sub', pair_sub', hlo, hhi]
  linarith [pair_nonneg hl hy.1, pair_mono hh hy.2]

theorem excess_nonneg (A : Matrix K K ℂ) : 0 ≤ excess A :=
  cfc_nonneg fun _ _ => le_max_right _ _

theorem excess_ge (ha : A.IsHermitian) : A-1 ≤ excess A := by
  have h := ha.isSelfAdjoint
  have he := (cfc_le_iff (fun x : ℝ => id x - 1) (fun x => max (x-1) 0) A).mpr
    (fun x _ => le_max_left _ _)
  rw [cfc_sub id (fun _ : ℝ => 1) A, cfc_id ℝ A h, cfc_const (1:ℝ) A h, map_one] at he
  exact he

theorem pair_excess (ha : A.IsHermitian) : pair (A-1) (excess A) = square (excess A) := by
  have h := ha.isSelfAdjoint
  have he : (fun x : ℝ => (id x - 1) * max (x-1) 0) =
      fun x => max (x-1) 0 * max (x-1) 0 := by
    funext x
    rcases le_total (x-1) 0 with hx|hx
    · simp [max_eq_right hx]
    · simp [max_eq_left hx]
  have he' := congrArg (fun f => cfc f A) he
  rw [cfc_mul (fun x : ℝ => id x - 1) (fun x => max (x-1) 0) A,
    cfc_sub id (fun _ : ℝ => 1) A, cfc_id ℝ A h, cfc_const (1:ℝ) A h, map_one,
    cfc_mul (fun x : ℝ => max (x-1) 0) (fun x => max (x-1) 0) A] at he'
  exact congrArg (fun X => X.trace.re) he'

theorem shrink_hermitian (A : Matrix K K ℂ) : (shrink A).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

theorem shrink_feasible (ha : A.IsHermitian) : shrink A * A * shrink A ≤ 1 := by
  have h := ha.isSelfAdjoint
  have he := (cfc_le_iff
    (fun x : ℝ => max 0 (min 1 (2-x)) * id x * max 0 (min 1 (2-x))) (fun _ => 1) A).mpr
    (by
      intro x _
      simp only [id_eq,min_def,max_def]
      split_ifs <;> try nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (show (2-x)*x ≤ 1 by nlinarith)
        (show 0 ≤ 2-x by linarith)])
  rw [cfc_mul (fun x : ℝ => max 0 (min 1 (2-x)) * id x) (fun x => max 0 (min 1 (2-x))) A,
    cfc_mul (fun x : ℝ => max 0 (min 1 (2-x))) id A, cfc_id ℝ A h, cfc_const (1:ℝ) A h,
    map_one] at he
  exact he

theorem shrink_error (ha : A.IsHermitian) :
    (1-shrink A)*(1-shrink A) ≤ excess A * excess A := by
  have h := ha.isSelfAdjoint
  have he := (cfc_le_iff
    (fun x : ℝ => (1-max 0 (min 1 (2-x))) * (1-max 0 (min 1 (2-x))))
    (fun x => max (x-1) 0 * max (x-1) 0) A).mpr (by
      intro x _
      simp only [min_def,max_def]
      split_ifs <;> nlinarith)
  rw [cfc_mul (fun x : ℝ => 1-max 0 (min 1 (2-x))) (fun x => 1-max 0 (min 1 (2-x))) A,
    cfc_sub (fun _ : ℝ => 1) (fun x => max 0 (min 1 (2-x))) A, cfc_const (1:ℝ) A h, map_one,
    cfc_mul (fun x : ℝ => max (x-1) 0) (fun x => max (x-1) 0) A] at he
  exact he

end
end QuantumCDS.Choi
