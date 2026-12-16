import Quantum.GeometryPush

/-!
# An ordinary complex obstruction for amplifiable subgroup tensors

We need routing amplifiers only at unbounded ratios. This allows three
successive layers of controlled addition to be substituted for a swap.
The choice of ratio pays for precision. The independent tensor power
then pays for the alphabet size in the block obstruction.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {X : Type} [AddCommGroup X] {L : Layout Plane X}
  {Y : X → ℂ} {H : AddSubgroup X} {w : ℝ}

def Expands (L : Layout Plane X) (Y : X → ℂ) (H : AddSubgroup X) (w : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W : Wires Plane, ∀ N : ℕ, ∃ R : ℕ, N ≤ R ∧
    Nonempty (Amplifier L Y (fun x y => x-y ∈ H) w W ε R)

lemma large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))

private lemma target {W : Wires Plane} (z : W.Index) :
    ind (W.tensor ℂ z ≠ 0) = W.tensor ℂ z := by
  rcases W.isTarget.zero_or_one z with e | e <;> simp [e]

private lemma input (hy : Y = fun x => ind (x ∈ H)) {n : ℕ} (x : Fin n → X) :
    tpow Y n x ≠ 0 ↔ x ∈ many H (Fin n) := by
  rw [ind_pow H n hy]
  simp [ind]

variable [Fintype X]

theorem obstruction [BlockObstruction] (hb : Binary L) (hy : Y = fun x => ind (x ∈ H))
    (h : Expands L Y H w) {δ α : ℝ} (hd : 0 < δ) (ha : 0 ≤ α)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ T : Rows (L.pow n) (tpow Y n) Bool ((w-3*δ)*n) α,
      ∀ i, energy (T.z i) ≤ ((2:ℝ)^(-T.a i))^2 * Fintype.card (many H (Fin n))) : False := by
  obtain ⟨W, hW⟩ := h δ hd
  refine BlockObstruction.forbid W δ hd ?_
  intro p η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (large (α * (p + 2*η + bits W.Index)) δ hd))
  obtain ⟨R,hr,⟨a⟩⟩ := hW N
  obtain ⟨hR,hp⟩ := hN R hr
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hH : (0:ℝ) < Fintype.card a.H := by positivity
  obtain ⟨n,⟨T,he⟩,hn,hc⟩ := (ht.and ((eventually_gt_atTop (0:ℕ)).and
    (large (bits (a.U → Bool)) (η * Fintype.card a.H) (by positivity)))).exists
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  let K := many (many H (Fin n)) a.U
  let B := T.power a.place (by positivity) a.scale
  have hB : Binary (Layout.pi fun u => (L.pow n).map (a.place u)) :=
    Binary.array fun u => (Binary.array (fun _ : Fin n => hb)).map (a.place u)
  have hy' : (tpi fun _ : a.U => tpow Y n) = fun x => ind (x ∈ K) := by
    funext x
    change (∏ u, tpow Y n (x u)) = ind (∀ u, x u ∈ many H (Fin n))
    rw [ind_forall, ind_pow H n hy]
  have hk := a.pow_route n
  simp_rw [input hy] at hk
  let Q := fun z : Fin n × a.H → W.Index => ∀ j, W.tensor ℂ (z j) ≠ 0
  have hroute := B.route K hB hy' (T.power_energy he a.place (by positivity) a.scale)
    (Q := Q) hk
  have hz : (fun z => ind (Q z)) = (tpi fun _ : Fin n × a.H => W.tensor ℂ) := by
    funext z
    unfold Q
    rw [ind_forall]
    exact prod_congr rfl fun _ _ => target _
  rw [hz] at hroute
  obtain ⟨A,hA⟩ := hroute
  refine A.discount hA ?_ (by positivity) ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hc.trans_eq (by ring)
  · rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, mul_assoc (R:ℝ), inv_mul_cancel_left₀ hR'.ne']
    have hh := (inv_mul_le_iff₀ hR').mpr hp
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n:ℝ) * (Fintype.card a.H : ℝ)) * hh

end
end QuantumCDS.Geometry
