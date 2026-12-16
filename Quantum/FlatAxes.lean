import Quantum.FlatFrame

/-!
# Orthogonal local coordinates

On each side, diagonalize the row and column Gram matrices formed by
summing over the spectator and common indices. Each diagonal controls
both an operator norm and a sum of normalized entries.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]

open Matrix
open scoped ComplexOrder

def across (f : Frame I S U X) : Frame I S X U := fun i s x u => f i s u x

def weight (f : Frame I S U X) (u : U) := ∑ i, ∑ s, ∑ x, ‖f i s u x‖ ^ 2

def Rows (f : Frame I S U X) : Prop :=
  ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) =
    ∑ u, weight f u * ‖c u‖ ^ 2

omit [Fintype I] in
theorem across_thin {f : Frame I S U X} (hf : Thin f) : Thin (across f) := by
  intro i
  exact le_trans (le_of_eq (sum_congr rfl fun s _ => sum_comm)) (hf i)

theorem weight_bound {f : Frame I S U X} (hf : Thin f) :
    (∑ u, weight f u) ≤ Fintype.card I := by
  unfold weight
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_) (by simp)
  rw [sum_comm]
  exact hf i

omit [Fintype U] in
theorem weight_nonneg (f : Frame I S U X) (u : U) : 0 ≤ weight f u := by
  unfold weight
  positivity

theorem orthogonalize [DecidableEq U] (K : Matrix U J ℂ) :
    ∃ a : unitaryGroup U ℂ, ∀ c : U → ℂ,
      (∑ j, ‖∑ u, (a.val * K) u j * c u‖ ^ 2) =
        ∑ u, (∑ j, ‖(a.val * K) u j‖ ^ 2) * ‖c u‖ ^ 2 := by
  let h := (posSemidef_self_mul_conjTranspose K).isHermitian
  let a := star h.eigenvectorUnitary
  let P := a.val * K
  have he : P * Pᴴ = diagonal (fun u => (h.eigenvalues u : ℂ)) := by
    have hh := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hh
    rw [show P = a.val * K from rfl, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc a.val K Kᴴ]
    exact hh
  refine ⟨a, fun c => ?_⟩
  apply Complex.ofReal_injective
  calc
    _ = ∑ u, ∑ v, (P * Pᴴ) u v * (c u * star (c v)) := by
      change ((∑ j, ‖∑ u, P u j * c u‖ ^ 2 : ℝ) : ℂ) = _
      simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def,
        star_sum, star_mul, Matrix.mul_apply, conjTranspose_apply, sum_mul, mul_sum]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ u, (P * Pᴴ) u u * (c u * star (c u)) := by
      rw [he]
      simp [diagonal_apply]
    _ = _ := by
      change _ = ((∑ u, (∑ j, ‖P u j‖ ^ 2) * ‖c u‖ ^ 2 : ℝ) : ℂ)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm,
        ← Complex.mul_conj, Complex.star_def, Matrix.mul_apply, conjTranspose_apply]

theorem row_rotation [DecidableEq U] (f : Frame I S U X) :
    ∃ a : unitaryGroup U ℂ, ∀ b : Iso X B, Rows (turn f (unitIso a) b) := by
  let K : Matrix U (I × S × X) ℂ := fun u p => f p.1 p.2.1 u p.2.2
  obtain ⟨a, ha⟩ := orthogonalize K
  refine ⟨a, fun b c => ?_⟩
  have h (i : I) (s : S) :
      (∑ j, ‖∑ u, turn f (unitIso a) b i s u j * c u‖ ^ 2) =
       ∑ x, ‖∑ u, (a.val * K) u (i,s,x) * c u‖ ^ 2 := by
    refine Eq.trans ?_ (b.preserves (fun x => ∑ u, (a.val * K) u (i,s,x) * c u))
    refine sum_congr rfl fun j _ => ?_
    congr 2
    have he (u : U) : turn f (unitIso a) b i s u j =
        ∑ x, b.amp j x * (a.val * K) u (i,s,x) :=
      pair_swap (unitIso a) b (f i s) u j
    simp only [he, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [h, weight]
  simp only [turn, pair_row]
  have hc := ha c
  simp only [Fintype.sum_prod_type] at hc
  exact hc

theorem axes [DecidableEq U] [DecidableEq X] (f : Frame I S U X) :
    ∃ (a : unitaryGroup U ℂ) (b : unitaryGroup X ℂ),
      Rows (turn f (unitIso a) (unitIso b)) ∧ Rows (across (turn f (unitIso a) (unitIso b))) := by
  obtain ⟨a,ha⟩ := row_rotation (B := X) f
  obtain ⟨b,hb⟩ := row_rotation (B := U) (across f)
  refine ⟨a,b,ha _,?_⟩
  have he : across (turn f (unitIso a) (unitIso b)) =
      turn (across f) (unitIso b) (unitIso a) := by
    funext i s x u
    exact pair_swap (unitIso a) (unitIso b) (f i s) u x
  rw [he]
  exact hb _

end
end QuantumCDS.Flat
