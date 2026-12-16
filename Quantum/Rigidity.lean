import Quantum.GeometryCombine
import Quantum.GeometryVertical
import Quantum.GeometryEnergy
import Quantum.GeometryFinal

/-!
# The matrix Walsh bound with mean loss

Independent input blocks make the mean loss of a tensor product
factor. We control the cost of the vertical wire through the sum
of the block ranks, so a few blocks can have large rank.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS
open Real Matrix QuantumCDS.Geometry Finset
open scoped BigOperators
noncomputable section

namespace Geometry

variable {n t : ℕ}

private lemma independent_blocks (f : Fin t → Cells n → ℝ) :
    (𝔼 z : Cells (t*n), ∏ i : Fin t, f i (row z.1 i, row z.2 i)) =
    ∏ i : Fin t, 𝔼 z : Cells n, f i z := by
  let e : Cells (t*n) → Fin t → Cells n := fun z i => (row z.1 i, row z.2 i)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun z u h => Prod.ext (row_ext (t := t) (n := n) fun i =>
      congrArg Prod.fst (congrFun h i)) (row_ext (t := t) (n := n) fun i =>
      congrArg Prod.snd (congrFun h i)), ?_⟩
    rw [Fintype.card_fun, Fintype.card_fin, cells_card, cells_card,
      Nat.mul_comm t, pow_mul]
  let E := Equiv.ofBijective e he
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin, Fintype.prod_sum]
  have hc : Fintype.card (Cells (t*n)) = Fintype.card (Cells n) ^ t := by
    rw [cells_card,cells_card,Nat.mul_comm t,pow_mul]
  rw [hc,Nat.cast_pow]
  exact congrArg (· / (Fintype.card (Cells n) : ℝ)^t)
    (E.sum_comp (fun a => ∏ i, f i (a i)))

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private lemma mean_term {M R : Table n A B}
    (hl : (𝔼 z : Cells n, loss (M z.1 z.2)) ≤ 2)
    (hr : (𝔼 z : Cells n, loss (R z.1 z.2)) ≤ tolerance)
    {S : Finset (Fin t)} (hS : S ∉ keep t) :
    (𝔼 z : Cells (t*n), loss (term (factors M z.1 z.2) (factors R z.1 z.2) S)) ≤
      (2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t := by
  let f (i : Fin t) (z : Cells n) :=
    loss (if i ∈ S then R z.1 z.2 else M z.1 z.2)
  have hs : t ≤ 65536 * S.card := by simp [keep] at hS; omega
  have hd : tolerance^S.card ≤ ((2:ℝ)^64)⁻¹ ^ t := by
    rw [tolerance,← pow_mul]
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hs
  simp only [term,tensor_loss,factors]
  rw [independent_blocks f]
  calc
    _ ≤ ∏ i : Fin t, ((2:ℝ) * (if i ∈ S then tolerance else 1)) := by
      refine prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => loss_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [f, hi, ↓reduceIte]
        linarith [tol_pos]
      · simpa only [f,hi,↓reduceIte,mul_one] using hl
    _ = (2:ℝ)^t * tolerance^S.card := by
      rw [prod_mul_distrib,prod_ite_mem]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

variable [Nonempty A] [Nonempty B]

private lemma mean_accumulated {M : Table n A B}
    (hm : mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ tolerance) :
    mean (fun x y : Word (t*n) => loss ((walsh x y : ℂ) • 1 -
      mainPart M (target n A B-M) t x y)) ≤ ((2:ℝ)^62)⁻¹ ^ t := by
  let R := target n A B - M
  rw [mean_expect] at hm ⊢
  have he : (𝔼 z : Cells n, loss (R z.1 z.2)) ≤ tolerance := by
    apply le_trans _ hm
    refine expect_le_expect fun z _ => ?_
    have hg : R z.1 z.2 = (-1:ℂ) • (M z.1 z.2 - (walsh z.1 z.2 : ℂ) • 1) := by
      simp [R,target]
    rw [hg, loss_smul]
    simp
  have hl : (𝔼 z : Cells n, loss (M z.1 z.2)) ≤ 2 := by
    calc
      _ ≤ 𝔼 z : Cells n, (loss (M z.1 z.2 - (walsh z.1 z.2 : ℂ) • 1) + 1) := by
        refine expect_le_expect fun ⟨x,y⟩ _ => ?_
        have hw : ‖(walsh x y : ℂ)‖ = 1 := by unfold walsh; split <;> simp
        have hh := loss_add_le (M x y - (walsh x y : ℂ) • 1) ((walsh x y : ℂ) • 1)
        rw [sub_add_cancel, loss_smul,loss_one,hw,sqrt_one,one_mul] at hh
        exact hh
      _ ≤ 2 := by rw [expect_add_distrib,Fintype.expect_const]; linarith [tol_le]
  let D := (univ : Finset (Fin t)).powerset \ keep t
  have hh : keep t ⊆ (univ : Finset (Fin t)).powerset := filter_subset _ _
  have hk : (D.card : ℝ) ≤ (2:ℝ)^t := by
    exact_mod_cast (card_le_card (sdiff_subset (s := (univ : Finset (Fin t)).powerset)
      (t := keep t))).trans_eq (by simp)
  calc
    _ ≤ 𝔼 z : Cells (t*n), ∑ S ∈ D, loss (term (factors M z.1 z.2) (factors R z.1 z.2) S) := by
      refine expect_le_expect fun ⟨x,y⟩ _ => ?_
      have hs : (fun i => factors R x y i + factors M x y i) =
          factors (target n A B) x y := by funext i; simp [factors,R]
      dsimp only [mainPart,truncated]
      rw [← target_product (A := A) (B := B) (t := t) (n := n) x y,← hs,tensor_expand,
        ← sum_sdiff_eq_sub hh]
      exact Estimate.loss_sum_le _ _
    _ ≤ ∑ _ ∈ D, (2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t := by
      rw [expect_sum_comm]
      exact sum_le_sum fun _ h => mean_term hl he (mem_sdiff.mp h).2
    _ = D.card * ((2:ℝ)^t * ((2:ℝ)^64)⁻¹ ^ t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^t * (2^t * ((2:ℝ)^64)⁻¹ ^ t) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow]; congr 1; norm_num

/-- We truncate each block independently. Only the sum of their ranks
matters for the wire that carries the block label and rank index. -/
private lemma mean_split {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ht : 1 ≤ t) (M : MatrixTable m I)
    (h : mean (fun x y => loss (M x y)) ≤ ((2:ℝ)^62)⁻¹ ^ t) :
    ∃ J : MatrixTable m I,
      2^(10*t) * Fintype.card (Channel J) ≤ Fintype.card (Cells m) * Fintype.card I ∧
      ∀ x y, (∑ i, ∑ j, ‖(M x y - J x y) i j‖^2) ≤ (Fintype.card I : ℝ)*
        (((2:ℝ)^40)⁻¹)^2 := by
  choose J hr he using fun x y => truncate_loss (M x y) (show 0 < ((2:ℝ)^20)⁻¹ by positivity)
  refine ⟨J, ?_, fun x y => (he x y).trans_eq (by norm_num)⟩
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hj : ((2:ℝ)^20)⁻¹ * Fintype.card (Channel J) ≤
      (∑ z : Cells m, loss (M z.1 z.2)) * Fintype.card I := by
    unfold Channel
    rw [Fintype.card_sigma, Nat.cast_sum, mul_sum, sum_mul]
    simp only [Fintype.card_fin]
    refine sum_le_sum fun z _ => ?_
    rw [loss,div_mul_cancel₀ _ hn.ne']
    exact hr z.1 z.2
  rw [mean_expect, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at h
  have hp := hj.trans (mul_le_mul_of_nonneg_right h hn.le)
  rw [inv_pow,inv_mul_eq_div, mul_assoc, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)] at hp
  have ht' : (2:ℝ)^(10*t) * 2^20 ≤ (2^62)^t := by
    rw [← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hw : (2:ℝ)^(10*t) * Fintype.card (Channel J) ≤
      (Fintype.card (Cells m) : ℝ) * Fintype.card I := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^20)
    linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) (Fintype.card (Channel J)))]
  exact_mod_cast hw

private lemma mean_channel_size {m q : ℕ} {I : Type} [Fintype I] {J : MatrixTable m I}
    (hd : Fintype.card I < 2^(q+1))
    (hr : 2^(10*t) * Fintype.card (Channel J) ≤ Fintype.card (Cells m) * Fintype.card I)
    [Nonempty (Channel J)] :
    bits (Channel J) ≤ 2*m+q+1-10*t := by
  have hc : 2^(10*t)*Fintype.card (Channel J) ≤ 2^(m+m+(q+1)) := by
    apply hr.trans
    rw [cells_card,pow_add,pow_add,← mul_pow]
    exact Nat.mul_le_mul_left _ hd.le
  have h' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at h'
  have hg := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h'
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,logb_self_eq_one (by norm_num)] at hg
  rw [bits_eq]
  push_cast at hg
  linarith

private lemma mean_vertical_price {m q t : ℕ} {I : Type} [Fintype I] {w b : ℝ}
    (ht : 1 ≤ t) (hw : (m:ℝ)*w^2 ≤ t) (hb : 2 ≤ b)
    (hd : Fintype.card I < 2^(q+1))
    (e : Word q → I) (J : MatrixTable m I)
    (hr : 2^(10*t) * Fintype.card (Channel J) ≤ Fintype.card (Cells m) * Fintype.card I) :
    TP (tile m q w b) (labelled e J) (2*m+b*q) := by
  obtain ⟨u,v,h⟩ := channel_factors e J
  cases isEmpty_or_nonempty (Channel J) with
  | inl hem =>
    have he : labelled e J = 0 := by funext z; simp [h]
    rw [he]
    exact TP.zero _ _
  | inr hne =>
    let L := tile m q w b
    let o := pt 0 (1/4)
    let p := pt 0 (-1/4)
    have a : L.At (pt (-w/2) (1/2)) (fun x => x.1.1.1) := fun _ _ H => H.1.1.1 rfl
    have d : L.At (pt (w/2) (1/2)) (fun x => x.1.1.2) := fun _ _ H => H.1.1.2 rfl
    have c : L.At (pt (-w/2) (-1/2)) (fun x => x.1.2.1) := fun _ _ H => H.1.2.1 rfl
    have f : L.At (pt (w/2) (-1/2)) (fun x => x.1.2.2) := fun _ _ H => H.1.2.2 rfl
    have i : L.At (pt 0 (b/2)) (fun x => x.2.1) := fun _ _ H => H.2.1 rfl
    have j : L.At (pt 0 (-b/2)) (fun x => x.2.2) := fun _ _ H => H.2.2 rfl
    have hR := (((relocate o a).pair (relocate o d)).pair (relocate o i)).pair
      (((relocate p c).pair (relocate p f)).pair (relocate p j))
    have hP := hR.tp (connect o p (fun z => u z.1) (fun z => v z.2)
      (fun x y H => congrArg u (Prod.ext (Prod.ext (H.1.1.1 rfl) (H.1.1.2 rfl)) (H.1.2 rfl)))
      (fun x y H => congrArg v (Prod.ext (Prod.ext (H.2.1.1 rfl) (H.2.1.2 rfl)) (H.2.2 rfl))))
    apply (hP.congr (fun z => (h z).symm)).mono
    simp only [bits_word,o,p]
    rw [vertical (by norm_num : (-1/4:ℝ) ≤ 1/4), vertical (by linarith : 1/4 ≤ b/2),
      dist_comm (pt 0 (-b/2)), vertical (by linarith : -b/2 ≤ -1/4)]
    have ha := slope (w := w) (x := -w/2) (y := 1/2) (u := 1/4) (by ring) (by norm_num)
    have hd' := slope (w := w) (x := w/2) (y := 1/2) (u := 1/4) rfl (by norm_num)
    have he := slope (w := w) (x := -w/2) (y := -1/2) (u := -1/4) (by ring) (by norm_num)
    have hf := slope (w := w) (x := w/2) (y := -1/2) (u := -1/4) rfl (by norm_num)
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hd' hm,
      mul_le_mul_of_nonneg_right he hm,mul_le_mul_of_nonneg_right hf hm,
      mean_channel_size hd hr,show (1:ℝ) ≤ t by exact_mod_cast ht]

private lemma mean_contradiction {n r t : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [Nonempty A] [Nonempty B] {w b : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : (n:ℝ)*w^2 = 1) (hb : 2+1000*bits (A × B) ≤ b) (ht : 10000*b ≤ t)
    (M : Table n A B) (hr : HasRank M r)
    (hm : mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ tolerance)
    (hl : w*logb 2 (1+(r:ℝ)) ≤ 1/1000) : False := by
  let m := t*n
  let I := ArrayIndex t A B
  have hb' : 2 ≤ b := by linarith [bits_nonneg (A × B)]
  have ht' : 1 ≤ t := by exact_mod_cast (show (1:ℝ) ≤ t by linarith)
  have he : (m:ℝ)*w^2 = t := by unfold m; rw [Nat.cast_mul,mul_assoc,hn,mul_one]
  obtain ⟨q,e,hi,hd,hq⟩ := binary_index I
  have hq' : (t:ℝ)*bits (A × B) ≤ q+1 := by
    simpa only [I,ArrayIndex,bits_fun,Nat.card_fin] using hq
  let P := mainPart M (target n A B-M) t
  have hp : TP (tile m q w b) (labelled e P) (2*m+b*q+(t:ℝ)/50) := by
    have hc := (horizontal hr hw).mono
      (show 2*n+w*logb 2 (1+(r:ℝ)) ≤ 2*n+1/1000 by linarith)
    have h := retained t hw hw1 hc (middle_error hw hw1 hn hc)
    apply (extend (b := b) e _ h).mono
    unfold m
    rw [Nat.cast_mul]
    linarith [wire_budget (bits_nonneg _) hb hw hw1 hq' ht]
  let E : MatrixTable m I := fun x y => (walsh x y : ℂ) • 1 - P x y
  obtain ⟨J,hJ,hF⟩ := mean_split ht' E (mean_accumulated hm)
  let F := E - J
  have hj := mean_vertical_price ht' he.le hb' hd e J hJ
  let Z := labelled e P + labelled e J
  have hz : TP (tile m q w b) Z (2*m+b*q+(m:ℝ)*w^2/20) := by
    apply (hp.add hj (tile_width hw hw1 hb')).mono
    rw [he,max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) t] :
      2*(m:ℝ)+b*q ≤ 2*m+b*q+(t:ℝ)/50)]
    linarith
  apply unconditional hw hw1 hb' (ht.trans_eq he.symm) hz
  have herr : ideal m q - Z = labelled e F := by
    rw [← energy_on e hi m]
    funext z
    simp only [Z,labelled,Pi.sub_apply,Pi.add_apply]
    split
    · simp [F, E, sub_add_eq_sub_sub]
    · simp
  rw [herr]
  exact energy_bound e hi hd F hF

end Geometry
/-- The averaged matrix Walsh bound, with a harmless additive unit inside the logarithm. -/
theorem mean_operator_rigidity :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n r : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        [Nonempty A] [Nonempty B] (M : Table n A B), HasRank M r →
        mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ δ →
        c * Real.sqrt n ≤ Real.logb 2 (1 + (r : ℝ)) := by
  refine ⟨1/1000,tolerance,by norm_num,tol_pos,?_⟩
  intro n r A B _ _ _ _ _ _ M hr hm
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact logb_nonneg (by norm_num) (by simp)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hs : 1 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < √(n:ℝ) := by linarith
  let w := 1/√(n:ℝ)
  let b := 2+1000*bits (A × B)
  obtain ⟨t,ht⟩ := exists_nat_ge (10000*b)
  by_contra! h
  have hw : w ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have he : (n:ℝ)*w^2 = 1 := by
    rw [show w = 1/√(n:ℝ) from rfl,div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  apply Geometry.mean_contradiction (by unfold w; positivity) hw he le_rfl ht M hr hm
  rw [show w = 1/√(n:ℝ) from rfl,one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hp).mpr h.le

/-- The uniform version used in the entropy argument. -/
theorem operator_rigidity : OperatorRigidity := by
  obtain ⟨c, δ, hc, hδ, h⟩ := mean_operator_rigidity
  refine ⟨c, δ, hc, hδ, ?_⟩
  intro n r A B _ _ _ _ _ _ M hr hm
  apply h n r A B M hr
  rw [mean_expect]
  exact expect_le univ_nonempty fun z _ => hm z.1 z.2

end
end QuantumCDS
