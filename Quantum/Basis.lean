import Quantum.Truncate
import Quantum.Optimal

/-!
# Changes of basis before encoding

Rotate both shares into eigenbases of the marginal densities, and absorb
the inverse changes of basis into the two encoders. This leaves every
decoding score unchanged. In these coordinates the probability of a given
index at one party is the corresponding marginal eigenvalue.
-/
namespace QuantumCDS
namespace Compression
noncomputable section
open Finset Matrix
open scoped ComplexOrder

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

def applyIso (a : Iso L A) (v : L → ℂ) (i : A) := ∑ l, a.amp i l * v l

def pair (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) : ℂ :=
  ∑ l, a.amp i l * ∑ r, b.amp j r * v l r

theorem pair_swap (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) :
    pair a b v i j = pair b a (fun r l => v l r) j i := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_row (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) :
    (∑ j, ‖pair a b v i j‖ ^ 2) = ∑ r, ‖∑ l, a.amp i l * v l r‖ ^ 2 := by
  simp_rw [pair_swap a b]
  exact b.preserves (fun r => ∑ l, a.amp i l * v l r)

theorem pair_preserves (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) :
    (∑ i, ∑ j, ‖pair a b v i j‖ ^ 2) = ∑ l, ∑ r, ‖v l r‖ ^ 2 := by
  simp_rw [pair_row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun r _ => a.preserves (fun l => v l r)

def comp (a : Iso A X) (b : Iso L A) : Iso L X where
  amp := fun x l => ∑ i, a.amp x i * b.amp i l
  preserves v := by
    have h (x : X) : (∑ l, (∑ i, a.amp x i * b.amp i l) * v l) =
        ∑ i, a.amp x i * applyIso b v i := by
      simp only [applyIso, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    simp_rw [h]
    rw [a.preserves]
    exact b.preserves v

theorem pair_comp_left (a : Iso A X) (b : Iso L A) (c : Iso R B)
    (v : L → R → ℂ) (x : X) (j : B) :
    pair (comp a b) c v x j = ∑ i, a.amp x i * pair b c v i j := by
  suffices hh : ∀ w : L → ℂ, (∑ l, (comp a b).amp x l * w l) =
      ∑ i, a.amp x i * ∑ l, b.amp i l * w l from
    hh (fun l => ∑ r, c.amp j r * v l r)
  intro w
  simp only [comp, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem pair_comp (a : Iso A X) (b : Iso B Y) (c : Iso L A) (d : Iso R B)
    (v : L → R → ℂ) :
    pair (comp a c) (comp b d) v = pair a b (pair c d v) := by
  funext x y
  rw [pair_comp_left]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_swap, pair_comp_left]
  simp_rw [pair_swap c d]

/-- Prepended local isometries. -/
def adapt (e : Encoders n L R X Y U V) (a : Iso A L) (b : Iso B R) :
    Encoders n A B X Y U V where
  a x := comp (e.a x) a
  b y := comp (e.b y) b

def transform (v : Pure L R) (a : Iso L A) (b : Iso R B) : Pure A B where
  amp := pair a b v.amp
  normalized := (pair_preserves a b v.amp).trans v.normalized

theorem wave_adapt (e : Encoders n L R X Y U V) (a : Iso A L) (b : Iso B R)
    (v : Pure A B) (x y : Word n) :
    (adapt e a b).wave v x y = e.wave (transform v a b) x y := by
  funext s t u
  exact congrFun (congrFun (pair_comp (e.a x) (e.b y) a b v.amp) (s,t.1,u.1)) (t.2,u.2)

/-- A unitary matrix gives an isometry in the formulation of the theorem. -/
def unitIso [DecidableEq L] (u : unitaryGroup L ℂ) : Iso L L where
  amp := u.val
  preserves v := by
    have h : star (u.val *ᵥ v) ⬝ᵥ (u.val *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        show u.valᴴ * u.val = 1 from u.property.1, one_mulVec]
    have eq (z : L → ℂ) : ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj,
        Pi.star_apply, Complex.star_def]
      exact sum_congr rfl fun i _ => mul_comm _ _
    apply Complex.ofReal_injective
    exact (eq (u.val *ᵥ v)).trans (h.trans (eq v).symm)

theorem pair_inverse [DecidableEq L] [DecidableEq R]
    (a : unitaryGroup L ℂ) (b : unitaryGroup R ℂ) (v : L → R → ℂ) :
    pair (unitIso a) (unitIso b) (pair (unitIso (star a)) (unitIso (star b)) v) = v := by
  rw [← pair_comp]
  have h {I : Type} [Fintype I] [DecidableEq I] (u : unitaryGroup I ℂ) :
      (comp (unitIso u) (unitIso (star u))).amp = (1 : Matrix I I ℂ) := by
    funext x y
    exact congrFun (congrFun u.property.2 x) y
  funext l r
  simp [pair, h, Matrix.one_apply]

def rotate [DecidableEq L] [DecidableEq R] (w : Source L R)
    (a : unitaryGroup L ℂ) (b : unitaryGroup R ℂ) : Source L R where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state i := transform (w.state i) (unitIso (star a)) (unitIso (star b))

theorem rotate_optimal [DecidableEq L] [DecidableEq R] (w : Source L R)
    (e : Encoders n L R X Y U V) (a : unitaryGroup L ℂ) (b : unitaryGroup R ℂ) :
    optimal (rotate w a b) (adapt e (unitIso a) (unitIso b)) = optimal w e := by
  have he (i : Fin w.count) :
      transform ((rotate w a b).state i) (unitIso a) (unitIso b) = w.state i := by
    cases hv : w.state i
    unfold rotate
    dsimp only
    rw [hv]
    simp [transform, pair_inverse]
  funext x y
  have hr : recover (rotate w a b) (adapt e (unitIso a) (unitIso b)) x y = recover w e x y := by
    funext d
    unfold recover
    simp_rw [wave_adapt]
    exact sum_congr rfl fun i _ => congrArg (fun v => w.p i * score (e.wave v x y) d) (he i)
  rw [optimal, optimal, hr]

private theorem eigenweight {I : Type} [Fintype I] [DecidableEq L]
    {ρ : Matrix L L ℂ} (hp : ρ.PosSemidef) (p : I → ℝ) (v : I → L → R → ℂ)
    (h : ∀ l l', ρ l l' = ∑ r, ∑ i, (p i : ℂ) * v i l r * star (v i l' r)) (l : L) :
    (∑ i, p i * ∑ r, ‖∑ j, (unitIso (star hp.isHermitian.eigenvectorUnitary)).amp l j *
      v i j r‖ ^ 2) = hp.isHermitian.eigenvalues l := by
  let M := (star hp.isHermitian.eigenvectorUnitary).val
  have he : (M * ρ * Mᴴ) l l = (hp.isHermitian.eigenvalues l : ℂ) := by
    have hc := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hc
    exact (congrFun (congrFun hc l) l).trans (diagonal_apply_eq _ _)
  apply Complex.ofReal_injective
  rw [← he]
  change ((∑ i, p i * ∑ r, ‖∑ j, M l j * v i j r‖ ^ 2 : ℝ) : ℂ) = _
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj,
    ← Complex.star_def, star_sum, star_mul, Matrix.mul_apply, conjTranspose_apply, h, mul_sum,
    sum_mul]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext r; rw [sum_comm]
    arg 2; ext j; rw [sum_comm]
  conv_rhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Both marginals are diagonal in these local coordinates. -/
def diagonalize [DecidableEq L] [DecidableEq R] (w : Source L R) : Source L R :=
  rotate w (left_psd w).isHermitian.eigenvectorUnitary
    (right_psd w).isHermitian.eigenvectorUnitary

theorem diagonalize_left [DecidableEq L] [DecidableEq R] (w : Source L R) (l : L) :
    (∑ i, (diagonalize w).p i * ∑ r, ‖((diagonalize w).state i).amp l r‖ ^ 2) =
      (left_psd w).isHermitian.eigenvalues l := by
  refine Eq.trans ?_ (eigenweight (left_psd w) w.p (fun i => (w.state i).amp)
    (fun _ _ => rfl) l)
  exact sum_congr rfl fun i _ => congrArg (fun z => w.p i * z)
    (pair_row (unitIso (star (left_psd w).isHermitian.eigenvectorUnitary))
      (unitIso (star (right_psd w).isHermitian.eigenvectorUnitary)) (w.state i).amp l)

theorem diagonalize_right [DecidableEq L] [DecidableEq R] (w : Source L R) (r : R) :
    (∑ i, (diagonalize w).p i * ∑ l, ‖((diagonalize w).state i).amp l r‖ ^ 2) =
      (right_psd w).isHermitian.eigenvalues r := by
  refine Eq.trans ?_ (eigenweight (right_psd w) w.p (fun i r l => (w.state i).amp l r)
    (fun _ _ => rfl) r)
  let a := unitIso (star (left_psd w).isHermitian.eigenvectorUnitary)
  let b := unitIso (star (right_psd w).isHermitian.eigenvectorUnitary)
  refine sum_congr rfl fun i _ => congrArg (fun z => w.p i * z) ?_
  change (∑ l, ‖pair a b (w.state i).amp l r‖ ^ 2) = _
  simp_rw [pair_swap a b]
  exact pair_row b a (fun r l => (w.state i).amp l r) r

end
end Compression
end QuantumCDS
