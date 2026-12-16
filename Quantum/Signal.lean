import Quantum.Accuracy
import Quantum.Shifted

/-! # Extracting an approximate Walsh table from a signal -/
namespace QuantumCDS
open Real
noncomputable section

lemma loss_translate {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℂ) {a z μ w η : ℝ} (hμ : μ ≠ 0) (hη : 0 ≤ η)
    (h : loss (M - (a:ℂ) • 1) ≤ η) (he : |a - (z + μ*w)| ≤ η^2) :
    loss ((μ:ℂ)⁻¹ • (M + (-↑z : ℂ) • 1) - (w:ℂ) • 1) ≤ 2*η / √|μ| := by
  have H : (μ:ℂ)⁻¹ • (M + (-↑z : ℂ) • 1) - (w:ℂ) • 1 =
      (μ:ℂ)⁻¹ • ((M - (a:ℂ) • 1) + (↑(a - (z + μ*w)) : ℂ) • 1) := by
    apply_fun fun X : Matrix I I ℂ => (μ:ℂ) • X using
      (smul_right_injective _ (by exact_mod_cast hμ : (μ:ℂ) ≠ 0))
    dsimp only
    rw [smul_sub,smul_inv_smul₀ (by exact_mod_cast hμ : (μ:ℂ) ≠ 0),
      smul_inv_smul₀ (by exact_mod_cast hμ : (μ:ℂ) ≠ 0)]
    push_cast
    module
  rw [H, loss_smul, norm_inv, Complex.norm_real,Real.norm_eq_abs, Real.sqrt_inv,inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((loss_add_le _ _).trans ?_) (by positivity)
  rw [loss_smul,loss_one,mul_one,Complex.norm_real, Real.norm_eq_abs]
  linarith [(Real.sqrt_le_iff).mpr ⟨hη,he⟩]

theorem entropy_of_models (hrig : OperatorRigidity) (hmod : DeficitModels 8) :
    EntropyBound := by
  obtain ⟨k,δ,hk,hδ,H⟩ := hrig
  intro h c hh hc
  let η := δ * √(h/2) / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hs⟩ := shifted_signal hc (show 0 < η^2 by positivity)
  obtain ⟨D,hD,hm⟩ := hmod.improve hη C hC
  have hD' : 0 < D+1 := by linarith
  refine ⟨k/(D+1),by positivity,0,?_⟩
  intro n _ b hb A B _ _ _ _ M hp hM
  let f (x y : Word n) := deficit (M x y)
  let μ := bias f / 2
  have hm' : h/2 ≤ |μ| := by
    unfold μ
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right hM (by norm_num)
  have hμ : 0 < |μ| := lt_of_lt_of_le (by positivity) hm'
  have ht : 2*η / √|μ| ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold η
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm') hδ.le]
  obtain ⟨m,T,hT,ht'⟩ := hs n b hb A B M hp
  obtain ⟨X,Y,_,_,_,_,_,_,L,r,hr,hl,he⟩ := hm n b hb A (B × Fin m) T hT
  let z := mean f / 2
  have hr' := (hr.add (HasRank.one.scale (-↑z : ℂ))).scale (μ:ℂ)⁻¹
  have hx := H n (r+1) X Y _ hr' (fun x y =>
    (loss_translate (L x y) (abs_pos.mp hμ) hη.le (he x y) (ht' x y)).trans ht)
  have hlog : logb 2 (1+((r+1:ℕ):ℝ)) ≤ 1 + logb 2 (1+(r:ℝ)) := by
    have hh : logb 2 (2*(1+(r:ℝ))) = 1 + logb 2 (1+(r:ℝ)) := by
      rw [logb_mul (by positivity) (by positivity),logb_self_eq_one (by norm_num)]
    rw [← hh]
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [div_mul_eq_mul_div,div_le_iff₀ hD']
  linarith [hb.1]

end
end QuantumCDS
