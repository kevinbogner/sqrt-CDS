import Quantum.GeometryBlock

/-!
# Routing an expansion with relative mean-square error

For each routed coefficient, the allowed input labels form a transversal
of the subgroup of ideal labels. The upstream signed-permutation estimate
therefore bounds the mean square without any loss in the dimension of
the original alphabet. One sample works for every output and every row.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace QuantumCDS.Geometry
open Finset
open scoped BigOperators Classical
noncomputable section

private lemma simultaneous {J S : Type} [Fintype J] [Nonempty J] [Fintype S] [Nonempty S]
    (g : J → S → ℂ) (a : J → ℝ)
    (h : ∀ i, (𝔼 s, ‖g i s‖ ^ 2) ≤ ((2:ℝ)^a i)^2) :
    ∃ s, ∀ i, ‖g i s‖ ≤ (2:ℝ)^(a i + bits J) := by
  let v (s : S) (i : J) := ‖g i s‖ ^ 2 / ((2:ℝ)^a i)^2
  have hv : (𝔼 s, ∑ i, v s i) ≤ Fintype.card J := by
    rw [expect_sum_comm]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro i _
    simp only [v, div_eq_mul_inv, ← expect_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (h i)
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty hv
  refine ⟨s, fun i => ?_⟩
  have ht := (single_le_sum (f := v s) (fun _ _ => by unfold v; positivity)
    (mem_univ i)).trans hs
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), rpow_bits]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← div_le_iff₀' (by positivity)]
  exact ht.trans (le_self_pow₀ (by exact_mod_cast Fintype.card_pos (α := J)) (by decide))

namespace Rows

variable {X I Z : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Nonempty I]
  {L : Layout Plane X} {Y : X → ℂ} {c α : ℝ}

omit [Nonempty I] in
lemma power_energy (T : Rows L Y I c α) {H : AddSubgroup X}
    (he : ∀ i, energy (T.z i) ≤ ((2:ℝ)^(-T.a i))^2 * Fintype.card H)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) (i : U → I) :
    energy ((T.power f hs hf).z i) ≤
      ((2:ℝ)^(-(T.power f hs hf).a i))^2 * Fintype.card (many H U) := by
  simp only [power, energy_pi, many_card]
  refine (prod_le_prod₀ (fun _ _ => energy_nonneg _) (fun u _ => he (i u))).trans_eq ?_
  rw [prod_mul_distrib, prod_pow, prod_const, card_univ, Nat.cast_pow, ← sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

variable [Fintype Z] [Nonempty Z] {M : Layout Plane Z}

lemma route (T : Rows L Y I c α) (H : AddSubgroup X) (hb : Binary L)
    (hy : Y = fun x => ind (x ∈ H))
    (he : ∀ i, energy (T.z i) ≤ ((2:ℝ)^(-T.a i))^2 * Fintype.card H)
    {Q : Z → Prop} {d : ℝ}
    (hk : CanRoute L (· ∈ H) (fun x y => x-y ∈ H) M Q d) :
    ∃ A : Rows M (fun z => ind (Q z)) I (c+d+α * (bits I + bits Z)) α,
      ∀ i z, ‖A.z i z‖ ≤ (2:ℝ)^(-A.a i) := by
  obtain ⟨ok, h⟩ := hk
  let f (i : I) (z : Z) (s : Twirl.Seed H) :=
    ∑ x, Twirl.run H s (T.z i) x * ind (ok (x,z))
  have hf (i : I) (z : Z) : (𝔼 s, ‖f i z s‖^2) ≤ ((2:ℝ)^(-T.a i))^2 := by
    let t := univ.filter (fun x => ok (x,z))
    have ht (s) : f i z s = ∑ x ∈ t, Twirl.run H s (T.z i) x := by
      simp [f, t, ind, sum_filter]
    simp_rw [ht]
    apply (Twirl.expect_sq_sum_le H (T.z i) t ?_).trans
    · exact (div_le_iff₀ (by positivity)).mpr (he i)
    · exact fun _ hx _ hy => h.sep z (mem_filter.mp hx).2 (mem_filter.mp hy).2
  obtain ⟨s, hs⟩ := simultaneous (fun p : I × Z => f p.1 p.2)
    (fun p => -T.a p.1) (fun p => hf p.1 p.2)
  refine ⟨{
    z := fun i z => f i z s
    a := fun i => T.a i - (bits I + bits Z)
    price := ?_
    total := ?_ }, ?_⟩
  · intro i
    have hu := (Twirl.tp H hb s (T.price i)).pull (M.local_snd L)
    have hv := h.tp.pull (M := M.prod L) (f := Prod.swap) (fun _ _ _ hp => ⟨hp.2,hp.1⟩)
    exact (hu.mul hv).contract.mono (by linarith)
  · intro z
    have ht : ∀ x, (∑ i, Twirl.run H s (T.z i) x) = ind (x ∈ H) := by
      intro x
      simp only [Twirl.run_apply, ← sum_mul, T.total, hy]
      exact congrFun (Twirl.run_ind H s) x
    unfold f
    rw [sum_comm]
    simp_rw [← sum_mul, ht, ← ind_and]
    have hu : ∀ x y, x ∈ H ∧ ok (x,z) → y ∈ H ∧ ok (y,z) → x = y :=
      fun x y hx hy => h.sep z hx.2 hy.2 (H.sub_mem hx.1 hy.1)
    rw [← ind_exists hu, ← h.support]
  · intro i z
    simpa only [bits_prod, sub_eq_add_neg, neg_add, neg_neg] using hs (i,z)

end Rows

end
end QuantumCDS.Geometry
