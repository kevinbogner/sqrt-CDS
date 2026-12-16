import Quantum.FlatFrame

/-!
# Spectrum after flattening both local frames

Bound a quadratic form of the output by Cauchy–Schwarz over the shared
index and the reference qubit. For each fixed pair of indices we apply
the local estimates to the two retained registers in succession.
-/
namespace QuantumCDS.Flat
open Finset Matrix Output
open scoped ComplexOrder

variable {I S U V X Y : Type} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  [Fintype X] [Fintype Y]

private theorem gram_form (c z : I → ℂ) :
    star c ⬝ᵥ gram z *ᵥ c = ((‖star c ⬝ᵥ z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Output.gram, vecMulVec_mulVec, dotProduct_smul]
  change (star c ⬝ᵥ z) * (star z ⬝ᵥ c) = _
  rw [
    star_dotProduct z c, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem self_form (c : I → ℂ) :
    star c ⬝ᵥ c = ((∑ p, ‖c p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem present_bounded_of_form [DecidableEq U] [DecidableEq V]
    {v : Wave X (U × V)} {k : ℝ}
    (h : ∀ c : D U V → ℂ, (Fintype.card (D U V) : ℝ) *
      (∑ x, ‖unpack v x ⬝ᵥ c‖ ^ 2) ≤ (2:ℝ)^k * ∑ p, ‖c p‖ ^ 2) :
    boundedSpectrum (present v) k := by
  have hp : (present v).PosSemidef :=
    posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(PosSemidef.one.smul (by positivity : 0 ≤ (↑((2:ℝ)^k) : ℂ))).isHermitian.sub
    (hp.smul (by positivity : 0 ≤ (Fintype.card (D U V) : ℂ))).isHermitian, ?_⟩
  intro c
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, smul_mulVec, dotProduct_smul,
    dotProduct_smul, one_mulVec, self_form, present, sum_mulVec, dotProduct_sum]
  have hc := h (star c)
  simp only [Pi.star_apply, norm_star, dotProduct_comm _ (star c)] at hc
  simp only [gram_form, ← Complex.ofReal_sum, smul_eq_mul]
  exact_mod_cast hc

private theorem sq_sum (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖z i‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] using h

private theorem slice {f : Frame I S U X} {a : ℝ}
    (hf : ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤
      a * ∑ u, ‖c u‖ ^ 2) (i : I) (s : S) (c : U → ℂ) :
    (∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤ a * ∑ u, ‖c u‖ ^ 2 := by
  refine le_trans ?_ (hf c)
  refine le_trans ?_ (single_le_sum (f := fun i =>
    ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) (fun _ _ => by positivity) (mem_univ i))
  exact single_le_sum (f := fun s => ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ s)

private def term (f : Frame I Q U X) (g : Frame I Unit V Y) (c : D U V → ℂ)
    (p : I × Q) (q : X × Y) : ℂ :=
  ∑ v, g p.1 () v q.2 * ∑ u, f p.1 p.2 u q.1 * c ((p.2,u),v)

omit [Fintype X] [Fintype Y] in
private theorem unpack_join (f : Frame I Q U X) (g : Frame I Unit V Y)
    (c : D U V → ℂ) (q : X × Y) :
    unpack (join f g) q ⬝ᵥ c = ∑ p, term f g c p q := by
  simp only [unpack, join, dotProduct, D, Fintype.sum_prod_type, sum_mul, term, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring

private theorem term_sum {f : Frame I Q U X} {g : Frame I Unit V Y} {a b : ℝ}
    (hb : 0 ≤ b)
    (hf : ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤
      a * ∑ u, ‖c u‖ ^ 2)
    (hg : ∀ c : V → ℂ, (∑ i, ∑ s, ∑ y, ‖∑ v, g i s v y * c v‖ ^ 2) ≤
      b * ∑ v, ‖c v‖ ^ 2)
    (c : D U V → ℂ) (p : I × Q) :
    (∑ q, ‖term f g c p q‖ ^ 2) ≤ b * (a * ∑ u, ∑ v, ‖c ((p.2,u),v)‖ ^ 2) := by
  rw [Fintype.sum_prod_type]
  let z (x : X) (v : V) := ∑ u, f p.1 p.2 u x * c ((p.2,u),v)
  calc
    _ ≤ ∑ x, b * ∑ v, ‖z x v‖ ^ 2 := sum_le_sum fun x _ => slice hg p.1 () (z x)
    _ = b * (∑ v, ∑ x, ‖z x v‖ ^ 2) := by rw [← mul_sum, sum_comm]
    _ ≤ b * (∑ v, a * ∑ u, ‖c ((p.2,u),v)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => slice hf p.1 p.2 (fun u =>
        c ((p.2,u),v))) hb
    _ = _ := by rw [← mul_sum, sum_comm]

theorem present_bounded [DecidableEq U] [DecidableEq V]
    {f : Frame I Q U X} {g : Frame I Unit V Y} {a b k : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ c : U → ℂ, (∑ i, ∑ s, ∑ x, ‖∑ u, f i s u x * c u‖ ^ 2) ≤
      a * ∑ u, ‖c u‖ ^ 2)
    (hg : ∀ c : V → ℂ, (∑ i, ∑ s, ∑ y, ‖∑ v, g i s v y * c v‖ ^ 2) ≤
      b * ∑ v, ‖c v‖ ^ 2)
    (hk : 4 * (Fintype.card I : ℝ)^2 * Fintype.card U * Fintype.card V * a * b ≤ (2:ℝ)^k) :
    boundedSpectrum (present (join f g)) k := by
  apply present_bounded_of_form
  intro c
  have hsum : (∑ q, ‖unpack (join f g) q ⬝ᵥ c‖ ^ 2) ≤
      (Fintype.card (I × Q) : ℝ) * ∑ p : I × Q, b * (a * ∑ u, ∑ v, ‖c ((p.2,u),v)‖ ^ 2) := by
    simp_rw [unpack_join]
    refine le_trans (sum_le_sum fun q _ => sq_sum fun p => term f g c p q) ?_
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => term_sum hb hf hg c p)
      (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity))
  simp only [D, Q, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

end QuantumCDS.Flat
