import Quantum.BitChannels
import Quantum.Helstrom

/-!
# Weighted binary tests from a fair selector

The two encoders still share only a fair selector. Alice uses a local coin
to choose the reference bit conditional on the selector. She discards
copies of both bits, so the Bell test scores a weighted binary decision.
-/
namespace QuantumCDS.Tests.Weighted
noncomputable section
open Matrix Choi Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def weight (t : ℝ) (r s : Q) : ℝ :=
  let p := if r = 0 then (3-t)/4 else (1-t)/4
  if s = 0 then p else 1-p

variable {t : ℝ} (ht : 0 < t) (ht' : t < 1)

include ht ht' in
theorem weight_nonneg (r s : Q) : 0 ≤ weight t r s := by
  unfold weight
  dsimp only
  split_ifs <;> linarith

theorem weight_sum (t : ℝ) (r : Q) : ∑ s, weight t r s = 1 := by
  simp [Q, Fin.sum_univ_two, weight]

def coin (t : ℝ) (r s : Q) : ℂ := ↑(Real.sqrt (weight t r s))

include ht ht' in
theorem coin_norm (r s : Q) : ‖coin t r s‖ ^ 2 = weight t r s := by
  rw [coin, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (weight_nonneg ht ht' _ _)]

def flipReference (ht : 0 < t) (ht' : t < 1) (a : Iso L (Q × X × U)) :
    Iso L (Q × (Q × Q × X) × U) where
  amp j i := if j.1 = j.2.1.1 then
    coin t j.2.1.2.1 j.1 * a.amp (j.2.1.2.1,j.2.1.2.2,j.2.2) i else 0
  preserves v := by
    refine Eq.trans ?_ (a.preserves v)
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul, mul_assoc, ← mul_sum, ← ite_sum_zero,
      apply_ite (fun x : ℂ => ‖x‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      norm_mul, mul_pow, coin_norm ht ht']
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [← sum_mul, weight_sum, one_mul]

def enc (ht : 0 < t) (ht' : t < 1) (e : BitEncoders n L R X Y U V) :
    Encoders n (L × Q) (R × Q) (Q × Q × X) (Q × Y) U V where
  a x := flipReference ht ht' ((Selector.enc e).a x)
  b := (Selector.enc e).b

theorem wave (ht : 0 < t) (ht' : t < 1) (e : BitEncoders n L R X Y U V)
    (x y : Word n) (v : Pure L R) (s i r : Q) (a : X) (q : Q) (b : Y) (u : U × V) :
    (enc ht ht' e).wave (Selector.attach v) x y s ((i,r,a),q,b) u =
      if s = i then if r = q then
        coin t r i * (Selector.coeff * e.wave v x y r (a,b) u) else 0 else 0 := by
  by_cases hs : s = i
  · subst s
    have he : (enc ht ht' e).wave (Selector.attach v) x y i ((i,r,a),q,b) u =
        coin t r i * (Selector.enc e).wave (Selector.attach v) x y r (a,q,b) u := by
      simp only [Encoders.wave, encode, enc, flipReference, ↓reduceIte, mul_sum, mul_assoc]
    rw [he, Selector.wave_enc]
    simp [mul_ite]
  · simp [Encoders.wave, encode, enc, flipReference, hs]

variable (e : BitEncoders n L R X Y U V) (x y : Word n) (d : Decoder (U × V))

theorem contracted (ht : 0 < t) (ht' : t < 1) (v : Pure L R) (i r q : Q)
    (a : X) (b : Y) (j : d.Env) :
    ‖∑ s, ∑ u, d.op.amp (s,j) u *
      (enc ht ht' e).wave (Selector.attach v) x y s ((i,r,a),q,b) u‖ ^ 2 =
    if r = q then weight t r i * (1/2 *
      ‖∑ u, d.op.amp (i,j) u * e.wave v x y r (a,b) u‖ ^ 2) else 0 := by
  by_cases hr : r = q
  · have he : (∑ s, ∑ u, d.op.amp (s,j) u *
        (enc ht ht' e).wave (Selector.attach v) x y s ((i,r,a),q,b) u) =
      coin t r i * (Selector.coeff * ∑ u, d.op.amp (i,j) u * e.wave v x y r (a,b) u) := by
      simp only [wave, hr, ↓reduceIte, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq',
        mem_univ, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, ite_eq_left hr, norm_mul, mul_pow, coin_norm ht ht', norm_mul, mul_pow,
      Selector.coeff_norm]
  · simp [wave, hr]

theorem pure_score (ht : 0 < t) (ht' : t < 1) (v : Pure L R) :
    QuantumCDS.score ((enc ht ht' e).wave (Selector.attach v) x y) d =
      (∑ i, ∑ r, weight t r i * ∑ z : X × Y, ∑ j : d.Env,
        ‖∑ u, d.op.amp (i,j) u * e.wave v x y r z u‖ ^ 2) / 4 := by
  unfold QuantumCDS.score
  have hc := contracted e x y d ht ht' v
  simp only [Fintype.sum_prod_type] at hc
  simp only [Fintype.sum_prod_type, hc, ← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [mul_sum, sum_div, mul_div_assoc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

theorem recover_pair (ht : 0 < t) (ht' : t < 1) (w : Source L R) :
    recover (Selector.source w) (enc ht ht' e) x y d =
      (∑ i, ∑ r, weight t r i * pair (bitMessage w e x y r) (block (choi d) i i)) / 4 := by
  simp only [recover, Selector.source, pure_score, ← mul_div_assoc, ← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Helstrom.message_expand, pair, Matrix.sum_mul, trace_sum, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Matrix.sum_mul,
    trace_sum, Complex.re_sum, mul_left_comm]
  simp only [← mul_sum]
  exact congrArg (w.p h * ·) (congrArg (weight t r i * ·)
    (sum_congr rfl fun z _ => (Helstrom.gram_prob d i (e.wave (w.state h) x y r z)).symm))

end
end QuantumCDS.Tests.Weighted
