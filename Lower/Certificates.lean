import Lower.Overlap
import Lower.Rectangles

/-! A certificate contains only successful positions and the index of the
repetition. Bounding the number of rectangles avoids encoding trial tapes. -/
namespace ExplicitCDS.Draw
open Finset Hit
open scoped Classical
noncomputable section

variable {X Y : Type} {p q : X → Y → ℝ} {m : ℕ}

private theorem next_flag (P : Prop) (k c : ℕ) :
    flag (k+1 ≤ c + if P then 1 else 0) =
      flag P * flag (k ≤ c) + (1-flag P) * flag (k+1 ≤ c) := by
  by_cases h : P <;> simp [h]

private theorem counts (hp : Draw 1 p) (t : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (ν : Law T) (c : T → X → Y → ℕ),
      ∀ k, (∀ i, Cover (t.choose k) (fun x y => k ≤ c i x y)) ∧
        ∀ x y, ν.avg (fun i => flag (k ≤ c i x y)) = cdf (p x y) k t := by
  obtain ⟨S,_,μ,f,hf,he⟩ := hp
  induction t with
  | zero =>
    refine ⟨Unit,inferInstance,Law.point,fun _ _ _ => 0,fun k => ?_⟩
    cases k with
    | zero => simp [Cover.full]
    | succ k => simp [Cover.empty]
  | succ t ih =>
    obtain ⟨T,_,ν,c,hc⟩ := ih
    refine ⟨S × T,inferInstance,μ.prod ν,
      fun ij x y => c ij.2 x y + if f ij.1 x y then 1 else 0, fun k => ?_⟩
    cases k with
    | zero => simp [Cover.full]
    | succ k =>
      constructor
      · intro ij
        have h1 := (hf ij.1).inter ((hc k).1 ij.2)
        rw [one_mul] at h1
        rw [Nat.choose_succ_succ]
        refine (h1.union ((hc (k+1)).1 ij.2)).congr (fun x y => ?_)
        by_cases h : f ij.1 x y <;> simp [h]
        omega
      · intro x y
        rw [Law.prod_avg, cdf]
        have h0 := (hc k).2 x y
        have h1 := (hc (k+1)).2 x y
        simp only [next_flag, Law.avg_add, Law.mul_avg, h0, h1, Law.avg_mul,
          Law.avg_sub, Law.avg_const, he]

theorem hits (hp : Draw 1 p) (k t : ℕ) :
    Draw (t.choose k) (fun x y => cdf (p x y) k t) := by
  obtain ⟨T,_,ν,c,hc⟩ := counts hp t
  exact ⟨T,inferInstance,ν,fun i x y => k ≤ c i x y,(hc k).1,(hc k).2⟩

private def deadline (k T : ℕ) : Law (Option (Fin T)) where
  mass i := match i with
    | none => estimate k T
    | some j => estimate k j - estimate k (j.val+1)
  nonneg i := by
    cases i with
    | none => exact estimate_nonneg _ _
    | some i => exact sub_nonneg.mpr (estimate_anti k (Nat.le_succ i.val))
  total := by
    rw [Fintype.sum_option]
    change estimate k T + (∑ i : Fin T, (estimate k i - estimate k (i.val+1))) = 1
    rw [Fin.sum_univ_eq_sum_range (fun j => estimate k j - estimate k (j+1)),
        sum_range_sub', estimate_zero]
    ring

private def time {T : ℕ} (i : Option (Fin T)) : ℕ := match i with
  | none => T
  | some j => j.val+1

private theorem deadline_avg (k T : ℕ) (f : ℕ → ℝ) :
    (deadline k T).avg (fun i => f (time i)) = layers (estimate k) T f := by
  rw [Law.avg, Fintype.sum_option, layers, add_comm]
  exact congrArg (· + estimate k T * f T)
    (Fin.sum_univ_eq_sum_range (fun j => (estimate k j - estimate k (j+1)) * f (j+1)) T)

theorem simultaneous (hp : Draw 1 p) (hq : Draw 1 q) (k L : ℕ) :
    Draw ((L+1)^(2*(k+3))) (fun x y => overlap k L (p x y) (q x y)) := by
  have hm (i : Option (Fin (L+1))) :
      (time i).choose (k+3) ≤ (L+1)^(k+3) := by
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    cases i with
    | none => exact le_rfl
    | some j => exact j.isLt
  have h (i : Option (Fin (L+1))) :=
    ((hp.hits (k+3) (time i)).mono (hm i)).mul ((hq.hits (k+3) (time i)).mono (hm i))
  rw [two_mul, pow_add]
  refine (mix (deadline (k+2) (L+1)) h).congr fun x y => ?_
  exact deadline_avg _ _ (fun j => cdf (p x y) (k+3) j * cdf (q x y) (k+3) j)

theorem repeated (hp : Draw m p) (D : ℕ) :
    Draw (D*m) (fun x y => 1 - (1 - p x y)^D) := by
  induction D with
  | zero => simpa using (zero (X:=X) (Y:=Y))
  | succ D ih =>
    rw [Nat.succ_mul]
    refine (ih.union hp).congr fun x y => ?_
    rw [pow_succ]
    ring

theorem repeated_bounds {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (D : ℕ) :
    (D:ℝ)*v-((D:ℝ)*v)^2/2 ≤ 1 - (1-v)^D ∧ 1 - (1-v)^D ≤ (D:ℝ)*v := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ (1-v) D, Nat.cast_succ]
    have hv' : (1-v)^D ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hv.2) (sub_le_self (1:ℝ) hv.1)
    constructor
    · nlinarith [ih.1, sq_nonneg v, mul_le_mul_of_nonneg_right ih.2 hv.1]
    · nlinarith [mul_le_mul_of_nonneg_right hv' hv.1]

end
end ExplicitCDS.Draw
