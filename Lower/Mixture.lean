import Lower.Information

/-! Conditional mutual information for a finite mixture, with limits
from both the mixing entropy and the size of the observed alphabet. -/
namespace ExplicitCDS.Law
open Finset Real
noncomputable section

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] (ρ : Law R) (u : R → Law A)

/-- A finite mixture. -/
def mix : Law A where
  mass a := ρ.avg fun r => (u r).mass a
  nonneg a := sum_nonneg fun r _ => mul_nonneg (ρ.nonneg _) ((u _).nonneg _)
  total := by
    rw [← avg_sum ρ (fun r a => (u r).mass a)]
    simp [total]

theorem mix_avg (f : A → ℝ) :
    (ρ.mix u).avg f = ρ.avg fun r => (u r).avg f := by
  simp only [mix, avg, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem mix_bound (r : R) (a : A) : ρ.mass r * (u r).mass a ≤ (ρ.mix u).mass a :=
  single_le_sum (f:=fun i => ρ.mass i * (u i).mass a)
    (fun i _ => mul_nonneg (ρ.nonneg _) ((u i).nonneg _)) (mem_univ r)

theorem mix_ac (r : R) (hr : 0 < ρ.mass r) : (u r).ac (ρ.mix u) :=
  fun a h => (mul_pos hr h).trans_le (ρ.mix_bound u r a)

theorem avg_mono_pos {f g : R → ℝ} (h : ∀ r, 0 < ρ.mass r → f r ≤ g r) :
    ρ.avg f ≤ ρ.avg g := by
  refine sum_le_sum fun r _ => ?_
  rcases (ρ.nonneg r).eq_or_lt with he|hr
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le

def infoCost := ρ.avg fun r => (u r).kl (ρ.mix u)

theorem infoCost_nn : 0 ≤ ρ.infoCost u :=
  (ρ.avg_const 0).symm.trans_le (ρ.avg_mono_pos fun r h =>
    kl_nonneg (u r) (ρ.mix u) (ρ.mix_ac u r h))

theorem infoCost_entropy : ρ.infoCost u ≤ ρ.avg (fun r => logb 2 (1 / ρ.mass r)) := by
  refine ρ.avg_mono_pos fun r hr => ?_
  refine le_trans (avg_mono_pos (u r) (g:=fun _ => logb 2 (1 / ρ.mass r))
    (fun a ha => ?_)) (avg_const _ _).le
  have he := ρ.mix_ac u r hr a ha
  apply logb_le_logb_of_le (by norm_num) (div_pos ha he)
  rw [div_le_div_iff₀ he hr, one_mul, mul_comm]
  exact ρ.mix_bound u r a

theorem infoCost_alphabet : ρ.infoCost u ≤ logb 2 (Fintype.card A) := by
  refine le_trans ?_ (ρ.mix u).entropy_bound
  rw [mix_avg]
  refine ρ.avg_mono_pos fun r hr => ?_
  refine (u r).avg_mono_pos fun a ha => ?_
  have he := ρ.mix_ac u r hr a ha
  exact logb_le_logb_of_le (by norm_num) (div_pos ha he)
    (div_le_div_of_nonneg_right ((u r).mass_le_one a) he.le)

def half (v w : Law A) : Law A where
  mass a := (v.mass a + w.mass a)/2
  nonneg a := div_nonneg (add_nonneg (v.nonneg _) (w.nonneg _)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, v.total, w.total]; norm_num

theorem half_bound (w : Bool → Law A) (s : Bool) (a : A) :
    (w s).mass a ≤ 2*(half (w false) (w true)).mass a := by
  cases s <;> simp only [half] <;> linarith [(w false).nonneg a, (w true).nonneg a]

/-- At each input we propose a local message from the law averaged
over both secrets and all shared states. -/
def proposal (v : Bool → R → Law A) : Law A :=
  half (ρ.mix (v false)) (ρ.mix (v true))

theorem proposal_le (v : Bool → R → Law A) (s : Bool) (a : A) :
    (ρ.mix (v s)).mass a ≤ 2*(ρ.proposal v).mass a :=
  half_bound (fun t => ρ.mix (v t)) s a

def joint (v : R → Law B) (r : R) := (u r).prod (v r)

theorem prod_left (v : Law A) (w : Law B) (f : A → ℝ) :
    (v.prod w).avg (fun z => f z.1) = v.avg f := by
  rw [prod_avg]
  simp

theorem prod_right (v : Law A) (w : Law B) (f : B → ℝ) :
    (v.prod w).avg (fun z => f z.2) = w.avg f := by
  rw [prod_avg]
  simp

theorem joint_left (v : R → Law B) (f : A → ℝ) :
    (ρ.mix (joint u v)).avg (fun z => f z.1) = (ρ.mix u).avg f := by
  rw [mix_avg, mix_avg]
  exact ρ.avg_congr fun _ => prod_left _ _ _

theorem joint_right (v : R → Law B) (f : B → ℝ) :
    (ρ.mix (joint u v)).avg (fun z => f z.2) = (ρ.mix v).avg f := by
  rw [mix_avg, mix_avg]
  exact ρ.avg_congr fun _ => prod_right _ _ _

end
end ExplicitCDS.Law
