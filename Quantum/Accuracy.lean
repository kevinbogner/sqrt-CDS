import Quantum.Square

/-! # Reducing any fixed loss tolerance by tensor squares -/
namespace QuantumCDS
noncomputable section
open Real

def ScalarModel {n : ℕ} (f : Word n → Word n → ℝ) (d η : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (_ : Nonempty A) (_ : Nonempty B) (M : Table n A B) (r : ℕ),
    HasRank M r ∧ logb 2 (1+(r:ℝ)) ≤ d ∧ ∀ x y, loss (M x y - (f x y : ℂ) • 1) ≤ η

def DeficitModels (η : ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n A B), Prepared M c b →
      ScalarModel (fun x y => deficit (M x y)) (C*b) η

lemma ScalarModel.halve {n : ℕ} {f : Word n → Word n → ℝ} {d η : ℝ}
    (h : ScalarModel (fun x y => 2 * f x y) d η) : ScalarModel f d (η / √2) := by
  obtain ⟨A,B,_,_,_,_,_,_,M,r,hr,hl,he⟩ := h
  refine ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,r,hr.scale (2:ℂ)⁻¹,hl,?_⟩
  intro x y
  have ha : (2:ℂ)⁻¹ • M x y - (f x y : ℂ) • 1 =
      (2:ℂ)⁻¹ • (M x y - (↑(2*f x y) : ℂ) • 1) := by
    rw [smul_sub,smul_smul]
    push_cast
    rw [inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [ha, loss_smul, norm_inv, Complex.norm_ofNat, Real.sqrt_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (he x y) (by positivity)

lemma DeficitModels.halve {η : ℝ} (h : DeficitModels η) : DeficitModels (η/√2) := by
  intro c hc
  obtain ⟨C,hC,H⟩ := h (6*c) (by linarith)
  refine ⟨C,hC,?_⟩
  intro n b hb A B _ _ _ _ M hm
  have hh := H n b hb _ _ _ (prepared_squared hc hb.1 hm)
  simp_rw [squared_deficit hm] at hh
  exact hh.halve

lemma DeficitModels.improve (h : DeficitModels 8) {η : ℝ} (hη : 0 < η) :
    DeficitModels η := by
  have hh (k : ℕ) : DeficitModels (8 / (√2)^k) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ,← div_div]; exact ih.halve
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8/η) (by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]; norm_num : (1:ℝ) < √2)
  have he : 8 / (√2)^k ≤ η := (div_le_iff₀ (by positivity)).mpr
    (by linarith [(div_lt_iff₀ hη).mp hk])
  intro c hc
  obtain ⟨C,hC,H⟩ := hh k c hc
  refine ⟨C,hC,?_⟩
  intro n b hb A B _ _ _ _ M hm
  obtain ⟨D,E,_,_,_,_,_,_,L,r,hr,hl,hf⟩ := H n b hb A B M hm
  exact ⟨D,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,L,r,hr,hl,fun x y => (hf x y).trans he⟩

end
end QuantumCDS
