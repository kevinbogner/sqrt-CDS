import Quantum.CycleSpectrum
import Quantum.CycleNorm

/-!
# Cycle perturbations are local entropy differences

The two maps use the same normalized base. The first map includes
the chosen cycle perturbation and the second map has zero perturbation.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Edge

variable {K A B : Type} {n : ℕ} [NeZero n]

def unitCoeff : Symbol → Q → Q → ℂ
  | none, a, b => if a = b then 1 else 0
  | some (r,s), a, b => if a = r then if b = s then 1 else 0 else 0

lemma unit_sum (s : Symbol) (Z : Op K) (x y : K) :
    (∑ a, ∑ b, unitCoeff s a b * Z (a,x) (b,y)) = piece Z s x y := by
  rcases s with _ | ⟨r,t⟩
  · simp [unitCoeff, piece, marginal_apply]
  · simp [unitCoeff, piece, block]

def maps (w : Fin n → Symbol) (z : ℂ) (t : ℝ) : QubitPair where
  J := Fin n
  coeff := fun s i j a b =>
    (n:ℂ)⁻¹ * ((if i = j then 1 else 0) * unitCoeff none a b -
      (if s then (t:ℂ) else 0) * ((1/2:ℂ) *
        (z * ((if i+1 = j then 1 else 0) * unitCoeff (w i) a b) +
          star z * ((if j+1 = i then 1 else 0) * unitCoeff (flip (w j)) a b))))

lemma maps_apply (w : Fin n → Symbol) (z : ℂ) (t : ℝ) (s : Bool)
    (Z : Mat ((Q × A) × B)) :
    (maps w z t).apply s Z =
      reindex (Equiv.prodAssoc (Fin n) A B).symm (Equiv.prodAssoc (Fin n) A B).symm
        (cycle w z (if s then t else 0) (blocks Z)) := by
  ext ⟨⟨i,x⟩,y⟩ ⟨⟨j,u⟩,v⟩
  change (∑ a, ∑ b, (maps w z t).coeff s i j a b * blocks Z (a,x,y) (b,u,v)) =
    cycle w z (if s then t else 0) (blocks Z) (i,x,y) (j,u,v)
  simp only [maps, mul_assoc, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, unit_sum, cycle, base, direction, forward, backward, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  cases s <;> simp [piece]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma maps_density (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) (s : Bool) {Z : Mat ((Q × A) × B)} (hZ : density Z) :
    density (cycle w z (if s then t else 0) (blocks Z)) :=
  cycle_density hn w z hz (by split <;> linarith) (by split <;> linarith)
    (hZ.relabel (Equiv.prodAssoc Q A B))

lemma maps_valid (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ L, 1 ≤ L ∧ (maps w z t).Valid L := by
  refine ⟨max 1 (max (weight (maps w z t) true) (weight (maps w z t) false)),
    le_max_left .., ?_, ?_, ?_⟩
  · intro s A B _ _ Z hZ
    classical
    rw [maps_apply]
    exact (maps_density hn w z hz t ht ht' s hZ).relabel _
  · intro s A B _ _ _ _ Z b hZ hb
    rw [maps_apply]
    refine boundedSpectrum.relabel ?_ (maps_density hn w z hz t ht ht' s hZ) _
    apply cycle_spectral w z hz (by split <;> linarith) (by split <;> linarith)
      (hZ.relabel (Equiv.prodAssoc Q A B))
    exact hb.relabel hZ _
  · intro s A B _ _ _ _ Z
    refine (amplification _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (nuclear_nonneg _))
    apply le_max_of_le_right
    cases s
    · exact le_max_right ..
    · exact le_max_left ..

end Edge

open Edge

theorem cycle_pair {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    Approx (fun x _ => deficit (cycle w z t x.state) - deficit (cycle w z 0 x.state)) := by
  obtain ⟨L,hL,hv⟩ := maps_valid hn w z hz t ht ht'
  convert approx_pair _ hL hv using 1
  funext x _
  rw [QubitPair.difference, maps_apply, maps_apply]
  have h (s : Bool) := (maps_density hn w z hz t ht ht' s x.hd).deficit_relabel
    (Equiv.prodAssoc (Fin n) x.A x.B).symm
  exact congrArg₂ (fun a b : ℝ => a - b) (h true).symm (h false).symm

end
end QuantumCDS.Uniform
