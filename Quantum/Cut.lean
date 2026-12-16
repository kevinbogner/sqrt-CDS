import Quantum.Stability

/-!
# Restricting both inputs to subspaces spanned by selected basis vectors

The norm lost by the joint projection is at most the sum of the two
marginal tails. Restricting both isometries to these basis vectors gives
the same output amplitudes as zeroing out all discarded coefficients.
-/
namespace QuantumCDS
namespace Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

variable (S : Finset L) (T : Finset R)

private theorem supported_sum {M : Type} [AddCommMonoid M] (f : L → M) (g : S → M)
    (h0 : ∀ l ∉ S, f l = 0) (h1 : ∀ l : S, f l = g l) :
    (∑ l, f l) = ∑ l, g l := by
  rw [← sum_subset (subset_univ S) (fun l _ hl => h0 l hl), ← sum_coe_sort]
  exact sum_congr rfl fun l _ => h1 l

def cutIso (a : Iso L A) : Iso S A where
  amp := fun i l => a.amp i l
  preserves v := by
    classical
    let u : L → ℂ := fun l => if hl : l ∈ S then v ⟨l,hl⟩ else 0
    have hu (i : A) : (∑ l : S, a.amp i l * v l) = ∑ l, a.amp i l * u l := by
      exact (supported_sum S _ _ (by intro l hl; simp [u,hl]) (by intro l; simp [u])).symm
    simp_rw [hu]
    rw [a.preserves]
    exact supported_sum S _ _ (by intro l hl; simp [u,hl]) (by intro l; simp [u])

def cutEncoders (e : Encoders n L R X Y U V) : Encoders n S T X Y U V where
  a x := cutIso S (e.a x)
  b y := cutIso T (e.b y)

def cut (v : L → R → ℂ) : S → T → ℂ := fun l r => v l r

variable [DecidableEq L] [DecidableEq R]

def mask (v : L → R → ℂ) (l : L) (r : R) : ℂ :=
  if l ∈ S then if r ∈ T then v l r else 0 else 0

theorem test_mask (e : Encoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) (v : L → R → ℂ) :
    test e x y d (mask S T v) = test (cutEncoders S T e) x y d (cut S T v) := by
  apply congrArg (fun w => score w d)
  funext s i j
  unfold raw pair
  refine supported_sum S _ _ (by intro l hl; simp [mask, hl]) ?_
  intro l
  change _ = (e.a x).amp (s,i.1,j.1) l * _
  apply congrArg ((e.a x).amp (s,i.1,j.1) l * ·)
  exact supported_sum T _ _ (by intro r hr; simp [mask, hr])
    (by intro r; simp [mask, cut, cutEncoders, cutIso])

theorem energy_mask (v : L → R → ℂ) :
    energy (mask S T v) = energy (cut S T v) := by
  refine supported_sum S _ _ (by intro l hl; simp [mask,hl]) ?_
  intro l
  exact supported_sum T _ _ (by intro r hr; simp [mask,hr]) (by intro r; simp [mask,cut])

theorem split_energy (v : L → R → ℂ) :
    energy (v - mask S T v) + energy (mask S T v) = energy v := by
  unfold energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hl : l ∈ S <;> by_cases hr : r ∈ T <;> simp [mask, hl, hr]

theorem tail_energy (v : L → R → ℂ) :
    energy (v - mask S T v) ≤
      (∑ l ∈ Sᶜ, ∑ r, ‖v l r‖ ^ 2) + (∑ r ∈ Tᶜ, ∑ l, ‖v l r‖ ^ 2) := by
  unfold energy
  have ss (l : L) :
      ∑ r, ‖(v - mask S T v) l r‖ ^ 2 =
        if l ∈ S then ∑ r ∈ Tᶜ, ‖v l r‖ ^ 2 else ∑ r, ‖v l r‖ ^ 2 := by
    by_cases h : l ∈ S
    · simp only [h, ↓reduceIte]
      rw [← sum_subset (subset_univ Tᶜ) (by intro r _ hr; simp [mask,h,show r ∈ T by simpa using hr])]
      exact sum_congr rfl fun r hr => by simp [mask,h,mem_compl.mp hr]
    · simp [mask,h]
  simp_rw [ss]
  rw [← sum_compl_add_sum S, sum_comm (s := Tᶜ)]
  refine add_le_add (le_of_eq ?_) ?_
  · exact sum_congr rfl fun l hl => ite_eq_right (mem_compl.mp hl)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity))
    exact le_of_eq (sum_congr rfl fun l hl => ite_eq_left hl)

/-- Average weight removed from the original ensemble. -/
def loss (w : Source L R) : ℝ :=
  ∑ i, w.p i * energy ((w.state i).amp - mask S T (w.state i).amp)

theorem loss_nonneg (w : Source L R) : 0 ≤ loss S T w :=
  sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (energy_nonneg _)

theorem kept_weight (w : Source L R) :
    (∑ i, w.p i * energy (cut S T (w.state i).amp)) = 1 - loss S T w := by
  rw [eq_sub_iff_add_eq, loss, ← sum_add_distrib, ← w.total]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← energy_mask, add_comm, split_energy,
    show energy (w.state i).amp = 1 from (w.state i).normalized, mul_one]

theorem loss_diagonalize (w : Source L R) {β : ℝ} (hb : 0 < β) :
    loss (retained (left_psd w) β) (retained (right_psd w) β) (diagonalize w) ≤ 2 * β := by
  let S := retained (left_psd w) β
  let T := retained (right_psd w) β
  let v := diagonalize w
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (tail_energy S T (v.state i).amp) (v.nonneg i)) ?_
  simp only [mul_add, sum_add_distrib]
  rw [two_mul]
  apply add_le_add
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    refine le_trans (le_of_eq ?_) (omitted_mass (left_psd w) (left_trace w) hb)
    exact sum_congr rfl fun l _ => diagonalize_left w l
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    refine le_trans (le_of_eq ?_) (omitted_mass (right_psd w) (right_trace w) hb)
    exact sum_congr rfl fun r _ => diagonalize_right w r

end
end Compression
end QuantumCDS
