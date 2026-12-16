import Quantum.Singleton
import Quantum.Decode

/-! # Optimal recovery on a channel output -/

namespace QuantumCDS
open Finset
noncomputable section

/-- Output the zero qubit and pass the input on to the environment. -/
def Decoder.discard (Y : Type) [Fintype Y] : Decoder Y := by
  classical
  refine ⟨Y, ⟨fun p y => if p.1 = 0 ∧ p.2 = y then 1 else 0, ?_⟩⟩
  intro v
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

theorem encode_mass (v : Pure L R) (a : Iso L (Q × X × U)) (b : Iso R (Y × V)) :
    mass (encode v a b) = 1 := by
  unfold mass
  simp only [Fintype.sum_prod_type, encode]
  calc
    _ = ∑ s, ∑ x, ∑ u, ∑ y, ∑ z, ‖∑ l, a.amp (s,x,u) l * ∑ r,
          b.amp (y,z) r * v.amp l r‖ ^ 2 := by
        exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ sxu : Q × X × U, ∑ yz : Y × V, ‖∑ l, a.amp sxu l * ∑ r,
          b.amp yz r * v.amp l r‖ ^ 2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ yz : Y × V, ∑ l, ‖∑ r, b.amp yz r * v.amp l r‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun yz _ => a.preserves (fun l => ∑ r, b.amp yz r * v.amp l r)
    _ = 1 := by
        rw [sum_comm, ← v.normalized]
        exact sum_congr rfl fun l _ => b.preserves (v.amp l)

theorem score_nonneg (v : Wave X Y) (d : Decoder Y) : 0 ≤ score v d := by
  unfold score
  positivity

theorem recover_mem (w : Source L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : recover w e x y d ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (score_nonneg _ _)
  · calc
      _ ≤ ∑ i, w.p i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((score_le_mass _ _).trans_eq (encode_mass (w.state i) (e.a x) (e.b y))) (w.nonneg i)
      _ = 1 := by simpa only [mul_one] using w.total

theorem optimal_mem (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n) :
    optimal w e x y ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Real.sSup_nonneg (by rintro _ ⟨d,rfl⟩; exact (recover_mem w e x y d).1)
  · exact csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ (by
      rintro _ ⟨d,rfl⟩; exact (recover_mem w e x y d).2)

theorem recover_le_optimal (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) : recover w e x y d ≤ optimal w e x y := by
  apply le_csSup _ (Set.mem_range_self d)
  exact ⟨1, by rintro _ ⟨d',rfl⟩; exact (recover_mem w e x y d').2⟩

theorem recover_pure (v : Pure L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) :
    recover (Source.pure v) e x y d = score (e.wave v x y) d := by
  change (∑ _ : Fin 1, 1 * score (e.wave v x y) d) = _
  simp

theorem alice_optimal_le (v : Pure L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (X × Y)) :
    score (swap (e.wave v x y)) d + optimal (Source.pure v) e x y ≤ 3/2 := by
  rw [add_comm, ← le_sub_iff_add_le]
  refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
  rintro _ ⟨b, rfl⟩
  rw [recover_pure, le_sub_iff_add_le, add_comm]
  have h := score_add_le (e.wave v x y) d b
  rwa [Encoders.wave, encode_mass, mul_one] at h

theorem mass_swap (v : Wave X Y) : mass (swap v) = mass v := by
  exact sum_congr rfl fun s _ => sum_comm

theorem win_le_one (v : Pure L R) (e : Encoders n L R X Y U V)
    (d : Decoders n X Y U V) (x y : Word n) : win v e d x y ≤ 1 := by
  rw [win]
  split
  · exact (score_le_mass _ _).trans_eq (encode_mass _ _ _)
  · exact (score_le_mass _ _).trans_eq ((mass_swap _).trans (encode_mass _ _ _))

end
end QuantumCDS
