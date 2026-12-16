import Quantum.OutputRank

/-!
# Bilinear representation by vectors in the unit ball

Move the first matrix coefficient across the shared state. The local
effects are contractions since each slice of either encoder and its
adjoint are contractions. The vector coordinates include the hidden
label with the square root of its probability.
-/
namespace QuantumCDS
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
namespace Output

def Contractive (f : X → L → ℂ) : Prop :=
  ∀ v : L → ℂ, (∑ x, ‖∑ l, f x l * v l‖ ^ 2) ≤ ∑ l, ‖v l‖ ^ 2

theorem Contractive.adjoint {f : X → L → ℂ} (hf : Contractive f) :
    Contractive (fun l x => star (f x l)) := by
  intro v
  let z := fun l => ∑ x, star (f x l) * v x
  let u := fun x => ∑ l, f x l * z l
  have he : (∑ l, ‖z l‖ ^ 2 : ℝ) = (∑ x, u x * star (v x)).re := by
    suffices h : ((∑ l, ‖z l‖ ^ 2 : ℝ) : ℂ) = ∑ x, u x * star (v x) by
      exact (congrArg Complex.re h)
    rw [Complex.ofReal_sum]
    simp only [u, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
    conv_lhs => rhs; unfold z; rw [star_sum]
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [star_mul, star_star]; ring
  have h0 : 0 ≤ ∑ x, ‖u x - v x‖ ^ 2 := by positivity
  simp only [Complex.sq_norm, Complex.normSq_sub] at h0
  simp only [Complex.normSq_eq_norm_sq,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← Complex.star_def] at h0
  have h1 : (∑ x, ‖u x‖ ^ 2) ≤ ∑ l, ‖z l‖ ^ 2 := hf z
  change (∑ l, ‖z l‖ ^ 2) ≤ _
  linarith only [h1,h0,he]

theorem Contractive.coefficient {f g : X → L → ℂ} (hf : Contractive f) (hg : Contractive g)
    (v : L → ℂ) : (∑ j, ‖∑ i, effect f g i j * v i‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) ((hg.adjoint (fun x => ∑ i, f x i * v i)).trans (hf v))
  refine sum_congr rfl fun j _ => ?_
  simp only [effect, mul_sum, sum_mul]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

variable (w : Source L R) (e : Encoders n L R X Y U V)

theorem a_contract (x : Word n) (i : Q × U) : Contractive (aSlice e x i) := by
  intro v
  have h := (e.a x).preserves v
  rw [Fintype.sum_prod_type] at h
  refine le_trans ?_ h.le
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i.1))
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => single_le_sum
    (f := fun z => ‖∑ l, (e.a x).amp (i.1,t,z) l * v l‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ i.2)

theorem b_contract (y : Word n) (k : V) : Contractive (bSlice e y k) := by
  intro v
  have h := (e.b y).preserves v
  rw [Fintype.sum_prod_type] at h
  exact le_trans (sum_le_sum fun z _ => single_le_sum
    (f := fun t => ‖∑ r, (e.b y).amp (z,t) r * v r‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ k)) h.le

def leftVec (x : Word n) (i j : Q × U) (t : Fin w.count × R × L) : ℂ :=
  (Real.sqrt (w.p t.1) : ℂ) * ∑ l, alice e x i j l t.2.2 * (w.state t.1).amp l t.2.1

def rightVec (y : Word n) (k l : V) (t : Fin w.count × R × L) : ℂ :=
  (Real.sqrt (w.p t.1) : ℂ) * ∑ r, bob e y k l t.2.1 r * star ((w.state t.1).amp t.2.2 r)

theorem left_bound (x : Word n) (i j : Q × U) :
    (∑ t, ‖leftVec w e x i j t‖ ^ 2) ≤ 1 := by
  simp only [Fintype.sum_prod_type, leftVec, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (w.nonneg _), ← mul_sum]
  rw [← w.total]
  refine sum_le_sum fun h _ => ?_
  refine mul_le_of_le_one_right (w.nonneg h) ?_
  rw [← (w.state h).normalized]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun r _ =>
    (a_contract e x i).coefficient (a_contract e x j) (fun u => (w.state h).amp u r)

theorem right_bound (y : Word n) (k l : V) :
    (∑ t, ‖rightVec w e y k l t‖ ^ 2) ≤ 1 := by
  simp only [Fintype.sum_prod_type, rightVec, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (w.nonneg _), ← mul_sum]
  rw [← w.total]
  refine sum_le_sum fun h _ => ?_
  refine mul_le_of_le_one_right (w.nonneg h) ?_
  rw [sum_comm, ← (w.state h).normalized]
  refine sum_le_sum fun m _ => ?_
  refine le_trans (le_of_eq ?_) ((b_contract e y l).coefficient (b_contract e y k) ((w.state h).amp m))
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => arg 1; rw [← norm_star]
  simp only [effect, bob, star_sum, star_mul, star_star]
  congr 2
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_comm]

end Output

theorem output_vectors (w : Source L R) (e : Encoders n L R X Y U V) :
    ∃ (K : Type) (_ : Fintype K) (a : Word n → (Q × U) → (Q × U) → K → ℂ)
      (b : Word n → V → V → K → ℂ),
      (∀ x i j, ∑ t, ‖a x i j t‖ ^ 2 ≤ 1) ∧ (∀ y k l, ∑ t, ‖b y k l t‖ ^ 2 ≤ 1) ∧
      ∀ x y i j k l, output w e x y (i,k) (j,l) = ∑ t, a x i j t * b y k l t := by
  refine ⟨_, inferInstance, Output.leftVec w e, Output.rightVec w e, Output.left_bound w e,
    Output.right_bound w e, ?_⟩
  intro x y i j k l
  rw [Output.entry]
  simp only [Fintype.sum_prod_type, Output.leftVec, Output.rightVec]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (w.nonneg h)]

end
end QuantumCDS
