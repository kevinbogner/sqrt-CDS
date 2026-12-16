import Quantum.Uniform

/-!
# Resolvents and ordered products

A letter is either the marginal or a single qubit block. We work with
the blocks themselves, so the adjoint of a letter just exchanges its two
qubit indices on Hermitian inputs.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]


abbrev Mat (K : Type) := Matrix K K ℂ
abbrev Symbol := Option Letter

def piece (Z : Op K) : Symbol → Mat K
  | none => marginal Z
  | some (s,t) => block Z s t

def flip : Symbol → Symbol := Option.map Prod.swap

omit [Fintype K] in
theorem piece_star {Z : Op K} (hz : Z.IsHermitian) (a : Symbol) :
    piece Z (flip a) = (piece Z a)ᴴ := by
  rcases a with _|⟨s,t⟩
  · rw [piece, ← marginal_star, hz.eq]
    rfl
  · ext i j
    exact (congrFun (congrFun hz.eq (t,i)) (s,j)).symm

def rfun (u x : ℝ) : ℝ := (Real.sqrt (max x 0 + u))⁻¹

theorem rfun_cont {u : ℝ} (hu : 0 < u) : Continuous (rfun u) :=
  (Continuous.sqrt (by fun_prop : Continuous (fun x : ℝ => max x 0 + u))).inv₀ fun x =>
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right _ _) hu)).ne'

theorem rfun_contOn (x : ℝ) : ContinuousOn (fun u => rfun u x) (Ioi 0) :=
  (Continuous.sqrt (by fun_prop : Continuous (fun u : ℝ => max x 0 + u))).continuousOn.inv₀
    fun _ hu => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right _ _) hu)).ne'

variable [DecidableEq K]

def rad (P : Mat K) (u : ℝ) := cfc (rfun u) P

def wrap (P D : Mat K) (u : ℝ) := rad P u * D * rad P u

def chunk (Z : Op K) (u : ℝ) (a : Symbol) := wrap (marginal Z) (piece Z a) u

def product (Z : Op K) (u : ℝ) (w : List Symbol) : Mat K := (w.map (chunk Z u)).prod

def moment (w : List Symbol) : Family :=
  fun x => avg fun u => (product x.state u w).trace.re

def MomentApproximation : Prop := ∀ w : List Symbol, 3 ≤ w.length → Approx (moment w)

theorem rad_eq {P : Mat K} (h : P.IsHermitian) (u : ℝ) :
    rad P u = h.eigenvectorUnitary.val *
      diagonal (fun i => (rfun u (h.eigenvalues i) : ℂ)) * h.eigenvectorUnitary.valᴴ := by
  rw [rad, h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

theorem rad_cont {P : Mat K} (h : P.IsHermitian) : ContinuousOn (rad P) (Ioi 0) := by
  have hd : ContinuousOn (fun u => diagonal (fun i => (rfun u (h.eigenvalues i) : ℂ))) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp (rfun_contOn _))
  rw [show rad P = _ from funext (rad_eq h)]
  exact (continuousOn_const.mul hd).mul continuousOn_const

theorem wrap_cont {P : Mat K} (h : P.IsHermitian) (D : Mat K) :
    ContinuousOn (wrap P D) (Ioi 0) := ((rad_cont h).mul continuousOn_const).mul (rad_cont h)

theorem product_cont {Z : Op K} (h : 0 ≤ Z) (w : List Symbol) :
    ContinuousOn (fun u => product Z u w) (Ioi 0) := by
  induction w with
  | nil => simpa [product] using (continuousOn_const (s := Ioi (0:ℝ)) (c := (1 : Mat K)))
  | cons a w ih =>
    simp only [product, List.map_cons, List.prod_cons]
    exact (wrap_cont (marginal_nonneg h).posSemidef.isHermitian (piece Z a)).mul ih

end
end QuantumCDS.Uniform
