import Quantum.FlatFrame

/-!
# Absorbing the larger share of a mixed resource

Moving the ensemble label into the discarded register on the larger side
leaves a coherent sum indexed by the smaller side. The two local squared
norms of any fixed linear combination are independent of the inputs.
-/
namespace QuantumCDS.Flat
open Compression
noncomputable section
open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}
variable {I S T J H E : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype J] [Fintype H] [Fintype E]


def Full (f : Frame I S U X) := ∀ c, energy f c = ∑ i, ‖c i‖ ^ 2

theorem Full.thin {f : Frame I S U X} (hf : Full f) : Thin f := by
  classical
  intro i
  have h := hf (fun j => if j = i then 1 else 0)
  simpa [energy, apply_ite (fun x : ℂ => ‖x‖ ^ 2)] using h.le

def absorb (f : Frame L S U X) (w : Source I L) : Frame I S U (Fin w.count × X) :=
  fun i s u p => (Real.sqrt (w.p p.1) : ℂ) * ∑ l, f l s u p.2 * (w.state p.1).amp i l

theorem absorb_energy {f : Frame L S U X} (hf : Full f) (w : Source I L) (c : I → ℂ) :
    energy (absorb f w) c =
      ∑ h, w.p h * ∑ l, ‖∑ i, (w.state h).amp i l * c i‖ ^ 2 := by
  have he (s : S) (u : U) (h : Fin w.count) (x : X) :
      (∑ i, absorb f w i s u (h,x) * c i) =
        (Real.sqrt (w.p h) : ℂ) * ∑ l, f l s u x * ∑ i, (w.state h).amp i l * c i := by
    simp only [absorb, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [energy, Fintype.sum_prod_type, he, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (w.nonneg _)]
  conv_rhs =>
    arg 2; ext h
    rw [← hf (fun l => ∑ i, (w.state h).amp i l * c i), energy, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_sum]
  rw [sum_comm]

theorem absorb_thin {f : Frame L S U X} (hf : Full f) (w : Source I L) :
    Thin (absorb f w) := by
  classical
  intro i
  have h := absorb_energy hf w (fun j => if j = i then 1 else 0)
  simp [energy] at h
  rw [h, ← w.total]
  refine sum_le_sum fun t _ => mul_le_of_le_one_right (w.nonneg t) ?_
  rw [← (w.state t).normalized]
  exact single_le_sum (f := fun j => ∑ l, ‖(w.state t).amp j l‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ i)

abbrev backs (w : Source L R) : Source R L where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state h := ⟨fun r l => (w.state h).amp l r, sum_comm.trans (w.state h).normalized⟩

variable (w : Source L R) (e : Encoders n L R X Y U V)

def alice (x : Word n) : Frame L Q U X := fun l s u a => (e.a x).amp (s,a,u) l
def bob (y : Word n) : Frame R Unit V Y := fun r _ v b => (e.b y).amp (b,v) r

theorem alice_full (x : Word n) : Full (alice e x) := by
  intro c
  have h := (e.a x).preserves c
  simp only [Fintype.sum_prod_type] at h
  exact Eq.trans (sum_congr rfl fun s _ => sum_comm) h

theorem bob_full (y : Word n) : Full (bob e y) := by
  intro c
  have h := (e.b y).preserves c
  simp only [Fintype.sum_prod_type] at h
  rw [energy, Fintype.sum_unique]
  exact sum_comm.trans h

theorem alice_join (x y : Word n) :
    present (join (alice e x) (absorb (bob e y) w)) = output w e x y := by
  have he (s : Q) (a : X) (h : Fin w.count) (b : Y) (u : U × V) :
      join (alice e x) (absorb (bob e y) w) s (a,h,b) u =
        (Real.sqrt (w.p h) : ℂ) * e.wave (w.state h) x y s (a,b) u := by
    simp only [join, alice, absorb, bob, Encoders.wave, encode, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  ext i j
  simp only [present, Output.gram, Output.unpack, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, output, Fintype.sum_prod_type, he, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm _ (Real.sqrt _ : ℂ), mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (w.nonneg h)]

theorem bob_join (x y : Word n) :
    present (join (absorb (alice e x) (backs w)) (bob e y)) = output w e x y := by
  have he (s : Q) (a : X) (h : Fin w.count) (b : Y) (u : U × V) :
      join (absorb (alice e x) (backs w)) (bob e y) s ((h,a),b) u =
        (Real.sqrt (w.p h) : ℂ) * e.wave (w.state h) x y s (a,b) u := by
    simp only [join, alice, absorb, bob, Encoders.wave, encode, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  ext i j
  simp only [present, Output.gram, Output.unpack, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, output, Fintype.sum_prod_type, he, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm _ (Real.sqrt _ : ℂ), mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (w.nonneg h)]

theorem present_congr (x y : Word n) (v : Wave E (U × V)) (hv : present v = output w e x y) :
    mass v = 1 ∧ value v = optimal w e x y := by
  refine ⟨?_, by rw [← present_best, hv, best_eq]⟩
  apply Complex.ofReal_injective
  rw [← Output.gram_trace, ← present, hv, (output_density w e x y).2, Complex.ofReal_one]

theorem frame_split :
    ∃ (I A B : Type) (_ : Fintype I) (_ : Fintype A) (_ : Fintype B)
      (f : Word n → Frame I Q U A) (g : Word n → Frame I Unit V B),
      Real.logb 2 (Fintype.card I) = width L R ∧
      (∀ x, Thin (f x)) ∧ (∀ y, Thin (g y)) ∧ Consistent f ∧ Consistent g ∧
      ∀ x y, mass (join (f x) (g y)) = 1 ∧ value (join (f x) (g y)) = optimal w e x y := by
  rcases le_total (Real.logb 2 (Fintype.card L)) (Real.logb 2 (Fintype.card R)) with h|h
  · refine ⟨L, X, _, inferInstance, inferInstance, inferInstance, alice e,
      fun y => absorb (bob e y) w, (min_eq_left h).symm, fun x => (alice_full e x).thin,
      fun y => absorb_thin (bob_full e y) w, ?_, ?_,
      fun x y => present_congr w e x y _ (alice_join w e x y)⟩
    · exact fun p q c => (alice_full e p c).trans (alice_full e q c).symm
    · exact fun p q c => (absorb_energy (bob_full e p) w c).trans
        (absorb_energy (bob_full e q) w c).symm
  · refine ⟨R, _, Y, inferInstance, inferInstance, inferInstance,
      fun x => absorb (alice e x) (backs w), bob e, (min_eq_right h).symm,
      fun x => absorb_thin (alice_full e x) (backs w), fun y => (bob_full e y).thin,
      ?_, ?_, fun x y => present_congr w e x y _ (bob_join w e x y)⟩
    · exact fun p q c => (absorb_energy (alice_full e p) (backs w) c).trans
        (absorb_energy (alice_full e q) (backs w) c).symm
    · exact fun p q c => (bob_full e p c).trans (bob_full e q c).symm

end
end QuantumCDS.Flat
