import Quantum.Blocks
import Quantum.Switch
import Quantum.FiniteMean

/-! # Converting one Walsh coefficient to a pointwise signal -/
namespace QuantumCDS
open Real
open scoped BigOperators
noncomputable section

lemma shifted_signal {c η : ℝ} (hc : 1 ≤ c) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n A B), Prepared M c b →
    ∃ (m : ℕ) (T : Table n A (B × Fin m)), Prepared T C b ∧
      ∀ x y, |deficit (T x y) - (mean (fun i j => deficit (M i j)) / 2 +
        bias (fun i j => deficit (M i j)) / 2 * walsh x y)| ≤ η := by
  obtain ⟨C,hC,H⟩ := finite_means hc hη
  refine ⟨c+2+C,by linarith,?_⟩
  intro n b hb A B _ _ _ _ M hm
  let f (x y : Word n) := deficit (M x y)
  have h : ∀ j s, test f j s ∈ Set.Icc (0:ℝ) (c*b) := by
    intro j s
    unfold test
    split
    · obtain ⟨hd,hs⟩ := hm.1 (shift j.1 s.1) (shift j.2 s.2)
      exact ⟨hd.deficit_nonneg,hd.deficit_le hs⟩
    · exact ⟨le_rfl,mul_nonneg (by linarith) (by linarith [hb.1])⟩
  obtain ⟨m,_,p,hlog,hp⟩ := H n b hb (Cells n) (test f) h
  let R (i : Fin m) := switchTable M (p i)
  refine ⟨m, stackMix R, prepared_stackMix hC hb.1
    (fun i => switch_prepared hc hb.1 hm (p i)) (by simpa using hlog),?_⟩
  intro x y
  have := (hm.1 x y).1.nonempty
  have he (i : Fin m) : deficit (R i x y) = test f (x,y) (p i) := by
    dsimp [R,switchTable,test,f]
    split <;> simp [flat_deficit]
  have hh := hp (x,y)
  rw [test_mean] at hh
  rw [stackMix_deficit (M := R) x y (fun i => ((switch_prepared hc hb.1 hm (p i)).1 x y).1)]
  simp_rw [he]
  exact hh

end
end QuantumCDS
