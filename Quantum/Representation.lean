import Quantum.Blocks

/-!
# From local entropy differences to a decoder approximation

A pair uses the same finite output space for the two maps. They only
act on the qubit index, so the horizontal rank is unchanged or smaller.
The one-bit increase in the spectral bound comes from replacing a
factor 2 for the input qubit by the factor 4 in the representation.
-/
namespace QuantumCDS
noncomputable section
open Real Finset

/-- Two complex linear maps on the reference qubit, in matrix units. -/
structure QubitPair where
  J : Type
  [finite : Fintype J]
  [decEq : DecidableEq J]
  coeff : Bool → J → J → Q → Q → ℂ

attribute [instance] QubitPair.finite QubitPair.decEq

namespace QubitPair
variable {A B : Type} {n : ℕ}

def apply (p : QubitPair) (s : Bool)
    (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) :
    Matrix ((p.J × A) × B) ((p.J × A) × B) ℂ :=
  fun i j => ∑ q, ∑ t, p.coeff s i.1.1 j.1.1 q t * Z ((q,i.1.2),i.2) ((t,j.1.2),j.2)

def table (p : QubitPair) (s : Bool) (M : Table n (Q × A) B) : Table n (p.J × A) B :=
  fun x y => p.apply s (M x y)

theorem apply_sub (p : QubitPair) (s : Bool)
    (Z Y : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) :
    p.apply s (Z - Y) = p.apply s Z - p.apply s Y := by
  ext i j
  simp only [apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

theorem rank (p : QubitPair) (s : Bool) {M : Table n (Q × A) B} {r : ℕ} (hm : HasRank M r) :
    HasRank (p.table s M) r := by
  obtain ⟨u,v,h⟩ := hm
  refine ⟨fun x i j a => ∑ q, ∑ t, p.coeff s i.1 j.1 q t * u x (q,i.2) (t,j.2) a, v, ?_⟩
  intro x y i j k l
  simp only [table, apply, h, mul_sum, sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The trace norm estimate also applies to non-Hermitian inputs. -/
structure Valid (p : QubitPair) (L : ℝ) : Prop where
  preserves : ∀ (s : Bool) {A B : Type} [Fintype A] [Fintype B]
    (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ), density Z → density (p.apply s Z)
  spectrum : ∀ (s : Bool) {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) (b : ℝ), density Z →
      boundedSpectrum Z b → boundedSpectrum (p.apply s Z) (b+1)
  amplification : ∀ (s : Bool) {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ),
      nuclear (p.apply s Z) ≤ L * nuclear Z

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem prepared {p : QubitPair} {c b L : ℝ} (hp : p.Valid L) (hL : 1 ≤ L)
    (hc : 1 ≤ c) (hb : 1 ≤ b) (s : Bool) {M : Table n (Q × A) B} (hm : Prepared M c b) :
    Prepared (p.table s M) (c+1+c*logb 2 L) b := by
  have hL' : 0 < L := by linarith
  have hC : 0 ≤ c*logb 2 L :=
    mul_nonneg (by linarith) (logb_nonneg (by norm_num) hL)
  constructor
  · intro x y
    obtain ⟨hd,hs⟩ := hm.1 x y
    have hd' := hp.preserves s _ hd
    exact ⟨hd', (hp.spectrum s _ _ hd hs).mono hd' (by nlinarith)⟩
  intro ξ hξ hξ'
  have hsmall : ξ/L < 1/2 := (div_lt_iff₀ hL').mpr (by linarith)
  obtain ⟨R,r,hR,hr,he⟩ := hm.2 (ξ/L) (by positivity) hsmall
  refine ⟨p.table s R, r, p.rank s hR, ?_, ?_⟩
  · have hlog := logb_nonneg (by norm_num : (1:ℝ) < 2)
      ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
    rw [show 1/(ξ/L) = L*(1/ξ) by field_simp, logb_mul (by positivity) (by positivity)] at hr
    linarith [mul_nonneg hC hlog, mul_le_mul_of_nonneg_left hb hC]
  · intro x y
    unfold table
    rw [← apply_sub]
    exact (hp.amplification s _).trans ((mul_le_mul_of_nonneg_left (he x y) hL'.le).trans_eq
      (by field_simp))

def difference (p : QubitPair) (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) : ℝ :=
  deficit (p.apply true Z) - deficit (p.apply false Z)

end QubitPair

/-- Uniform representation on every finite ancillary space, written in the
same order of qubit and message indices used by the decoder. -/
def Representation : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (a : Fin m → ℝ) (p : Fin m → QubitPair) (L : ℝ),
      1 ≤ L ∧ (∀ i, (p i).Valid L) ∧
      ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ), density Z →
        |best Z - ∑ i, a i * (p i).difference Z| ≤ η

theorem decoder_of_representation (hr : Representation) : DecoderApproximation := by
  intro η c hη _ hc
  obtain ⟨m,a,p,L,hL,hp,ha⟩ := hr η hη
  let w : Fin m ⊕ Fin m → ℝ := Sum.elim a (fun i => -a i)
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  have hcL : 0 ≤ c*logb 2 L := mul_nonneg (by linarith) (logb_nonneg (by norm_num) hL)
  refine ⟨c+1+c*logb 2 L, 1 + ∑ i, |w i|, by linarith, by positivity, ?_⟩
  intro n b hb A B _ _ _ _ M hm
  let f : Fin m ⊕ Fin m → Word n → Word n → ℝ := Sum.elim
    (fun i x y => deficit ((p i).apply true (M x y)))
    (fun i x y => deficit ((p i).apply false (M x y)))
  refine ⟨m+m, fun j => w (e.symm j), fun j => f (e.symm j), ?_, ?_, ?_⟩
  · rw [e.symm.sum_comp (fun j => |w j|)]
    exact le_add_of_nonneg_left zero_le_one
  · intro j
    change Entropic n (f (e.symm j)) _ b
    cases e.symm j with
    | inl i =>
      exact ⟨(p i).J × A, B, inferInstance, inferInstance, inferInstance, inferInstance,
        (p i).table true M, QubitPair.prepared (hp i) hL hc hb.1 true hm, rfl⟩
    | inr i =>
      exact ⟨(p i).J × A, B, inferInstance, inferInstance, inferInstance, inferInstance,
        (p i).table false M, QubitPair.prepared (hp i) hL hc hb.1 false hm, rfl⟩
  · intro x y
    rw [e.symm.sum_comp (fun j => w j * f j x y), Fintype.sum_sum_type]
    simpa only [w, f, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib,
      QubitPair.difference, mul_add, mul_neg, sum_add_distrib, sum_sub_distrib, sub_eq_add_neg] using
      ha A B (M x y) (hm.1 x y).1

end
end QuantumCDS
