import Lower.Certificates

/-! Scale up a small overlap probability by trying independent proposals. -/
namespace ExplicitCDS
open Finset Hit
noncomputable section

/-- At fixed precision the number of rectangles is polynomial in D. -/
def budget (k M D : ℕ) := D * (M*D+1)^(2*(k+3))

structure Precision (δ : ℝ) (k M : ℕ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  hits : 1/((k:ℝ)+1) ≤ δ^2
  time : (1+δ)*((k:ℝ)+2) ≤ δ^2*M

theorem precision_exists {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ k M, Precision δ k M := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/δ^2)
  obtain ⟨M,hM⟩ := exists_nat_ge ((1+δ)*((k:ℝ)+2)/δ^2)
  refine ⟨k,M,hd,hu,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hk
    nlinarith
  · rw [div_le_iff₀ (by positivity)] at hM
    linarith

variable {k M D : ℕ} {δ : ℝ}

private theorem length_bound (hd : Precision δ k M) (hD : 0 < D) :
    (1+δ)*((k:ℝ)+2) ≤ δ*(δ/D)*(((M*D:ℕ):ℝ)+1) := by
  have hp := hd.pos
  refine hd.time.trans ?_
  push_cast
  field_simp
  nlinarith

private theorem scale_up {O v : ℝ} (hd : Precision δ k M)
    (hO : O ≤ 1) (h1 : (1-2*δ)*O - 2*δ ≤ (D:ℝ)*v)
    (h2 : (D:ℝ)*v ≤ O) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    δ*O - 5*δ^2 ≤ 1 - (1-δ*v)^D ∧ 1 - (1-δ*v)^D ≤ δ*O := by
  have hm := mul_nonneg hd.pos.le hv.1
  have hl := (mul_le_of_le_one_right hd.pos.le hv.2).trans hd.small
  obtain ⟨lo,hi⟩ := Draw.repeated_bounds ⟨hm,hl⟩ D
  have hu : (D:ℝ)*(δ*v) ≤ δ*O := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hd.pos.le]
  have hw := hu.trans (mul_le_of_le_one_right hd.pos.le hO)
  have he := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) hm) hw 2
  refine ⟨?_,hi.trans hu⟩
  have hx : δ*O - 4*δ^2 ≤ (D:ℝ)*(δ*v) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.pos.le,
      mul_le_mul_of_nonneg_left hO (sq_nonneg δ)]
  linarith [sq_nonneg δ]

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- At each proposed message pair, each trial is a random rectangle.
The scaled expected minimum of the two success probabilities is O. -/
theorem amplify (μ : X → Law A) (ν : Y → Law B)
    {p q : (X × A) → (Y × B) → ℝ} (hp : Draw 1 p) (hq : Draw 1 q)
    (hd : Precision δ k M) (hD : 0 < D) (O : X → Y → ℝ) (hO : ∀ x y, O x y ≤ 1)
    (he : ∀ x y, (D:ℝ) * ((μ x).prod (ν y)).avg
      (fun z => min (p (x,z.1) (y,z.2)) (q (x,z.1) (y,z.2))) = O x y) :
    ∃ u : X → Y → ℝ, Draw (budget k M D) u ∧
      ∀ x y, δ*O x y - 5*δ^2 ≤ u x y ∧ u x y ≤ δ*O x y := by
  let w := fun a b => overlap k (M*D) (p a b) (q a b)
  let v := fun x y => ((μ x).prod (ν y)).avg (fun z => w (x,z.1) (y,z.2))
  have hv : Draw ((M*D+1)^(2*(k+3))) v := by
    refine (Draw.proposals μ ν (hp.simultaneous hq k (M*D))).congr fun x y => ?_
    exact (Law.prod_avg (μ x) (ν y) (fun z => w (x,z.1) (y,z.2))).symm
  refine ⟨_,(hv.retain ⟨hd.pos.le,hd.small⟩).repeated D, fun x y => ?_⟩
  refine scale_up hd (hO x y) ?_ ?_ (hv.mem x y)
  · let r := fun z : A × B => min (p (x,z.1) (y,z.2)) (q (x,z.1) (y,z.2))
    let ξ := (μ x).prod (ν y)
    have hδ := hd.pos
    have low : (1-2*δ)*ξ.avg r - 2*(δ/D) ≤ v x y := by
      rw [← Law.mul_avg, ← ξ.avg_const (2*(δ/D)), ← Law.avg_sub]
      exact ξ.avg_mono fun z =>
        (overlap_bounds (hp.mem (x,z.1) (y,z.2)) (hq.mem (x,z.1) (y,z.2))
          hd.pos (by positivity) hd.hits (length_bound hd hD)).1
    rw [← he x y]
    change (1-2*δ)*((D:ℝ)*ξ.avg r) - 2*δ ≤ _
    have hdd : (D:ℝ)*(δ/D) = δ := mul_div_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  · rw [← he x y]
    refine mul_le_mul_of_nonneg_left (Law.avg_mono _ fun z => ?_) (Nat.cast_nonneg _)
    exact le_min (overlap_left (hp.mem _ _) (hq.mem _ _) _ _)
      ((overlap_symm _ _ _ _).trans_le (overlap_left (hq.mem _ _) (hp.mem _ _) _ _))

end
end ExplicitCDS
