import Quantum.FlatSpread
import Quantum.FlatCoarsen

/-!
# Choosing local multiplicities

The weight of a local pair depends only on the local input. Thus one
multiplicity assignment per input works simultaneously against all the
inputs on the other side. The same constant and dimension work across
the entire table.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


def Bound (f : Frame I S U X) (b : ℝ) :=
  ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤ b * ∑ u, ‖c u‖ ^ 2

def Choices (ε C : ℝ) : Prop :=
  ∀ (n : ℕ) (I S U X T V Y : Type) [Fintype I] [Fintype S] [Fintype U]
    [Fintype X] [Fintype T] [Fintype V] [Fintype Y],
    1 ≤ Fintype.card I → Fintype.card S ≤ 2 →
    ∀ (f : Word n → Frame I S U X) (g : Word n → Frame I T V Y),
      (∀ p, Thin (f p)) → (∀ q, Thin (g q)) → Consistent g →
      (∀ p, Rows (f p) ∧ Rows (across (f p))) →
      (∀ p q, ∑ u, ∑ x, edge (f p) (g q) u x = 1) →
      ∃ (D : ℕ), 1 ≤ D ∧ ∃ (d : Word n → Split U (Fin D) (Fin D))
        (z : Word n → X → Fin D → ℂ), (∀ p x, ∑ t, ‖z p x t‖ ^ 2 = 1) ∧
        (∀ p, Bound ((d p).spread (f p)) ((2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I))) / D)) ∧
        ∀ p q, (d p).risk (z p) (f p) (g q) ≤ ε

theorem choices {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ Choices ε C := by
  obtain ⟨C,hC,hc⟩ := coarsen hε hε'
  refine ⟨C,hC,?_⟩
  intro n I S U X T V Y _ _ _ _ _ _ _ hi hs f g hf hg hgc hr he
  obtain ⟨D,hD,hh⟩ := hc (Fintype.card I) hi U X
  have hn : Nonempty U := by
    by_contra! h
    have := he default default
    simp at this
  let K := (2:ℝ)^(C*(1+Real.logb 2 (Fintype.card I)))
  have chooseOne (p : Word n) :
      ∃ (d : Split U (Fin D) (Fin D)) (z : X → Fin D → ℂ),
        (∀ x, ∑ t, ‖z x t‖ ^ 2 = 1) ∧ Bound (d.spread (f p)) (K / D) ∧
        ∀ q, d.risk z (f p) (g q) ≤ ε := by
    obtain ⟨m,k,hm,hk,hmd,hb,hl⟩ := hh (weight (f p)) (weight (across (f p)))
      (edge (f p) (g p)) (weight_nonneg _) (weight_nonneg _) (edge_nonneg _ _)
      (weight_bound (hf p)) (weight_bound (across_thin (hf p))) (he p p).le
      (edge_zero _ (hg p)) (fun u x => edge_zero (across (f p)) (hg p) x u)
      (edge_row (hr p).1 (hg p) hs) (edge_row (hr p).2 (hg p) hs)
    obtain ⟨d,hd⟩ := make_split m hm hmd
    refine ⟨d, fun x => labels D (min (k x) D),
      fun x => labels_unit (le_min (hk x) hD) (min_le_right _ _), ?_, ?_⟩
    · refine d.spread_bound (hr p).1 ?_
      intro u t
      rw [hd, labels_sq]
      have hD' : (0:ℝ) < D := by exact_mod_cast hD
      have hm' : (0:ℝ) < m u := by exact_mod_cast hm u
      split
      · rw [← div_eq_mul_inv, div_le_div_iff₀ hm' hD']
        exact hb u
      · rw [mul_zero]
        unfold K
        positivity
    · intro q
      rw [Split.risk_eq _ _ _ hgc q p, Split.risk, hd]
      refine le_trans (sum_le_sum fun u _ => sum_le_sum fun x _ => ?_) hl
      by_cases h : m u = k x
      · have hmle : m u ≤ D := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
          (mem_univ u)).trans hmd
        simp [← h, min_eq_left hmle, agree]
      · simp only [h, ↓reduceIte]
        exact mul_le_of_le_one_left (edge_nonneg _ _ _ _) (disagree_range _ _).2
  choose d z hz hb hl using chooseOne
  exact ⟨D,hD,d,z,hz,hb,hl⟩

end
end QuantumCDS.Flat
