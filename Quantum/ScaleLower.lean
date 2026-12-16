import Quantum.ScaleAverage
import Quantum.ChoiDirect
import Quantum.Relative

/-!
# A comparison decoder at each scale

Filter an optimal decoder on both sides by the normalized marginal.
Rewriting its score in the marginal eigenbasis gives an integrated
entrywise error to which the weighted estimate applies.
-/
namespace QuantumCDS.Uniform.Scale
noncomputable section
open Matrix Choi Filter Finset Loss
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z W : Op K} {P : Mat K}

def witness (Z W : Op K) (u : ℝ) : Op K := cut (wrap (marginal Z) (marginal Z) u) W

def basis (h : P.IsHermitian) : Op K := lift h.eigenvectorUnitary.val

def eig (h : P.IsHermitian) (i : Q × K) := h.eigenvalues i.2

theorem basis_unit (h : P.IsHermitian) : (basis h)ᴴ * basis h = 1 := by
  rw [basis, ← lift_star, ← lift_mul, show h.eigenvectorUnitary.valᴴ *
    h.eigenvectorUnitary.val = 1 from h.eigenvectorUnitary.property.1, lift_one]

theorem unit_basis (h : P.IsHermitian) : basis h * (basis h)ᴴ = 1 := by
  rw [basis, ← lift_star, ← lift_mul, show h.eigenvectorUnitary.val *
    h.eigenvectorUnitary.valᴴ = 1 from h.eigenvectorUnitary.property.2, lift_one]

theorem lift_diag (h : P.IsHermitian) (f : K → ℝ) :
    lift (diagOf h f) = basis h * D (fun i => f i.2) * (basis h)ᴴ := by
  have he : lift (D f) = D (fun i : Q × K => f i.2) := by
    ext i j
    rw [lift_apply, D, D, diagonal_apply, diagonal_apply]
    simp only [Prod.ext_iff]
    split_ifs <;> grind
  rw [diagOf, lift_mul, lift_mul, he, lift_star,basis]

theorem lift_eig (h : P.IsHermitian) :
    lift P = basis h * D (eig h) * (basis h)ᴴ := by
  exact (congrArg lift (diag_self h).symm).trans (lift_diag h _)

theorem rotate_bound (hz : 0 ≤ Z) (h : (marginal Z).IsHermitian) :
    (basis h)ᴴ * Z * basis h ≤ 2 * D (eig h) := by
  have h0 := ((sub_nonneg.mpr (pinch hz)).posSemidef.conjTranspose_mul_mul_same (basis h)).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul,two_mul,Matrix.mul_add, Matrix.add_mul,
    lift_eig h] at h0
  have he : (basis h)ᴴ * (basis h * D (eig h) * (basis h)ᴴ) * basis h = D (eig h) := by
    rw [← mul_assoc, ← mul_assoc, basis_unit h, one_mul, mul_assoc, basis_unit h,mul_one]
  rw [he, ← two_mul, sub_nonneg] at h0
  exact h0

theorem rotate_box (hw : Box W) (h : P.IsHermitian) : Box ((basis h)ᴴ * W * basis h) := by
  have h0 := ((sub_nonneg.mpr hw.2).posSemidef.conjTranspose_mul_mul_same (basis h)).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul,mul_two, Matrix.add_mul,basis_unit h,one_add_one_eq_two,
    sub_nonneg] at h0
  exact ⟨(hw.1.posSemidef.conjTranspose_mul_mul_same _).nonneg,h0⟩

theorem trace_rotate (Z : Op K) (h : P.IsHermitian) :
    ((basis h)ᴴ * Z * basis h).trace = Z.trace := by
  rw [trace_mul_cycle,unit_basis,one_mul]

theorem pair_rotate (Z W : Op K) (h : P.IsHermitian) :
    pair ((basis h)ᴴ * Z * basis h) ((basis h)ᴴ * W * basis h) = pair Z W := by
  rw [pair, ← mul_assoc, ← mul_assoc, mul_assoc _ (basis h) (basis h)ᴴ,
    unit_basis,mul_one,mul_assoc (basis h)ᴴ, trace_rotate]
  rfl

theorem eval_scaled (hz : 0 ≤ Z) (W : Op K) (q : Polynomial ℝ) (r : ℝ)
    {u : ℝ} (hu : 0 < u) :
    let h := (marginal_nonneg hz).posSemidef.isHermitian
    eval (scaled q r Z u) (witness Z W u) =
      (r/2) * pair ((basis h)ᴴ * Z * basis h)
        (profileD q (eig h) u * ((basis h)ᴴ * W * basis h) * profileD q (eig h) u) := by
  let P := marginal Z
  let hp := marginal_nonneg hz
  let h := hp.posSemidef.isHermitian
  let M := wrap P P u
  let F := filterOp q P u
  let G := diagOf h (fun i => damp q (h.eigenvalues i) u)
  have he : M * F = G := by
    unfold M F P
    rw [diag_wrap hp hu, diag_filter hp, diag_mul]
    rfl
  have he' : F * M = G := by
    unfold M F P
    rw [diag_wrap hp hu, diag_filter hp, diag_mul]
    congr 1
    funext i
    rw [mul_comm]
    rfl
  have hcut : cut F (cut M W) = cut G W := by
    unfold cut
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (lift M) (lift F), ← lift_mul, ← lift_mul,he,he']
  have hscore : eval (scaled q r Z u) (witness Z W u) = r * eval Z (cut G W) := by
    change eval (r • cut F Z) (cut M W) = _
    rw [show eval (r • cut F Z) (cut M W) = r * eval (cut F Z) (cut M W) by
      change pair (r • cut F Z) (cut M W)/2 = r*(pair (cut F Z) (cut M W)/2)
      rw [pair_smul]; ring, eval_cut, hcut]
  let V := basis h
  let E := profileD q (eig h) u
  have hg : lift G = V * E * Vᴴ := lift_diag h _
  have hev : pair Z (cut G W) = pair (Vᴴ * Z * V) (E * (Vᴴ * W * V) * E) := by
    rw [pair,cut,hg,pair]
    simp only [← mul_assoc]
    rw [trace_mul_comm _ Vᴴ]
    simp only [mul_assoc]
  change eval (scaled q r Z u) (witness Z W u) = r/2 * pair (Vᴴ * Z * V) (E * (Vᴴ * W * V) * E)
  rw [hscore, ← hev]
  change r*(pair Z (cut G W)/2) = _
  ring

theorem lower (hz : 0 ≤ Z) (ht : Z.trace = 1) (hw : Feasible W)
    {q : Polynomial ℝ} {α L r : ℝ} (hq : Profile q α L) (hr : 0 < r) :
    ∀ᶠ T in atTop, r*L*eval Z W - 9*α*(r*L) ≤
      avg (fun u => eval (scaled q r Z u) (witness Z W u)) T := by
  let hp := marginal_nonneg hz
  let h := hp.posSemidef.isHermitian
  let V := basis h
  let A := Vᴴ * Z * V
  let B := Vᴴ * W * V
  have hd (i : Q × K) : 0 ≤ eig h i := hp.posSemidef.eigenvalues_nonneg _
  have hs : (∑ i, eig h i) = 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    change (∑ i, h.eigenvalues i) + (∑ i, h.eigenvalues i) = _
    rw [← trace_sum_eigs h, trace_marginal, ht]
    norm_num
  have ha : 0 ≤ A := (hz.posSemidef.conjTranspose_mul_mul_same _).nonneg
  have ht' : A.trace.re = 1 := by unfold A V; rw [trace_rotate,ht,Complex.one_re]
  have hb : Box B := rotate_box ⟨hw.1,hw.le_two⟩ h
  have hlow := lower_average hq hd hs ha ht' (rotate_bound hz h)
    hb.1.posSemidef.isHermitian hb.norm_le
  filter_upwards [hlow,eventually_ge_atTop (0:ℝ)] with T hh hT
  rw [avg_eq hT (fun u hu => eval_scaled hz W q r hu), avg_mul]
  have he : pair A B = 2 * eval Z W := by
    unfold A B V
    rw [pair_rotate,pair,eval]
    ring
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_left hh hr.le]

end
end QuantumCDS.Uniform.Scale
