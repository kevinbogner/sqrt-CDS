import Quantum.Estimator
import Quantum.EstimateRank
import Quantum.EstimatePerturb
import Quantum.Signal

/-! # One list of local estimators for all input pairs -/
namespace QuantumCDS
open Real Matrix Finset
open scoped BigOperators
noncomputable section

namespace Estimate

lemma sizes {b c : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ m : ℕ, 1 ≤ m ∧ c*b ≤ m ∧ (m:ℝ) ≤ (c+1)*b ∧
      0 < 1 / (4*(m:ℝ)) ∧ 1 / (4*(m:ℝ)) < 1/2 ∧
      logb 2 (1 / (1 / (4*(m:ℝ)))) ≤ 4*(c+1)/log 2*b := by
  let m := ⌈c*b⌉₊
  have ha : c*b ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := by exact_mod_cast (one_le_mul_of_one_le_of_one_le hc hb).trans ha
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : (m:ℝ) ≤ (c+1)*b := by
    have hg : (m:ℝ) < c*b + 1 := Nat.ceil_lt_add_one (by nlinarith)
    linarith
  refine ⟨m,hm,ha,hu,by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [one_div_one_div,div_mul_eq_mul_div]
  exact (logb_linear _ (by positivity)).trans (div_le_div_of_nonneg_right
    (by linarith) (log_pos (by norm_num : (1:ℝ)<2)).le)

lemma common : DeficitModels 8 := by
  intro c hc
  obtain ⟨C,hC,H⟩ := finite_means (c := 3*(c+1)) (by linarith) (show (0:ℝ) < 1 by norm_num)
  let d := 4*(c+1)/log 2
  have hd : 0 < d := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold d
    have h : 0 < c := by linarith
    positivity
  refine ⟨C + 1 + (c+1) + c*(1+d),by nlinarith,?_⟩
  intro n b hb A B _ _ _ _ M hp
  obtain ⟨m,hm,ha,hu,hξ,hξ',hg⟩ := sizes hb.1 hc
  obtain ⟨⟨a,b'⟩⟩ := (hp.1 (fun _ => false) (fun _ => false)).1.nonempty
  have : Nonempty A := ⟨a⟩
  have : Nonempty B := ⟨b'⟩
  obtain ⟨N,hN,W,hW⟩ := estimator_exists A B m hm
  have : NeZero N := ⟨hN.ne'⟩
  let f (z : Cells n) (i : Fin N) := loss (error (W i) (M z.1 z.2))
  have hs (x y : Word n) := hW (M x y) (hp.1 x y).1 ((hp.1 x y).2.mono (hp.1 x y).1 ha)
  have hf (z : Cells n) (i : Fin N) : f z i ∈ Set.Icc (0:ℝ) (3*(c+1)*b) := by
    refine ⟨loss_nonneg _, ((hs z.1 z.2).2 i).trans ?_⟩
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hh : √(3*(m:ℝ)) ≤ 3*m := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    exact hh.trans (by linarith)
  obtain ⟨k,_,p,hlog,hp'⟩ := H n b hb (Fin N) f hf
  obtain ⟨R,r,hr,hl,he⟩ := hp.2 _ hξ hξ'
  let L : Fin k → Table n A B := fun i x y => Z (W (p i)) (scale (R x y))
  have hL (i : Fin k) : HasRank (L i) (cost m r) := rank_Z hr (W (p i))
  refine ⟨A,B × Fin k,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,stack L,_,rank_stack hL,?_,?_⟩
  · have hs' := rank_log_sum (K := Fin k) (r := fun _ => cost m r) (fun _ => log_cost m r)
    rw [Fintype.card_fin] at hs'
    apply hs'.trans
    have H' := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ c)
    unfold d
    linarith [hb.1]
  · intro x y
    rw [loss_stack]
    have hm' : (𝔼 i, f (x,y) i) ≤ 6 := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      exact (hs x y).1
    have hs' := (le_abs_self _).trans (hp' (x,y))
    calc
      _ ≤ 𝔼 i, (1 + f (x,y) (p i)) := expect_le_expect fun i _ =>
        perturb (W (p i)) (hp.1 x y).1 (he x y)
      _ ≤ 8 := by rw [expect_add_distrib,Fintype.expect_const]; linarith

end Estimate

theorem entropy_of_rigidity (hr : OperatorRigidity) : EntropyBound :=
  entropy_of_models hr Estimate.common

end
end QuantumCDS
