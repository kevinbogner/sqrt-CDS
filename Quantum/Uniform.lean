import Quantum.Representation
import Quantum.ChoiPolynomial
import Quantum.ChoiLift

/-!
# Uniform approximation by local entropy differences

Coefficients and maps are independent of every register and input. For
intermediate integrals we use finite cutoffs. The cutoff needed for
each inequality may depend on the input. The final target is independent
of the cutoff.
-/
namespace QuantumCDS.Uniform
noncomputable section
open Matrix Choi Filter Finset MeasureTheory Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]


structure Input where
  A : Type
  B : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [da : DecidableEq A]
  [db : DecidableEq B]
  Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ
  hd : density Z

attribute [instance] Input.fa Input.fb Input.da Input.db

abbrev Input.K (x : Input) := x.A × x.B

def Input.state (x : Input) : Op x.K := blocks x.Z

theorem Input.nonneg (x : Input) : 0 ≤ x.state := blocks_nonneg x.hd.1.nonneg

theorem Input.unit (x : Input) : x.state.trace = 1 := by
  exact (Fintype.sum_equiv (Equiv.prodAssoc Q x.A x.B).symm _ (fun i => x.Z i i) (fun _ => rfl)).trans x.hd.2

abbrev Family := Input → ℝ → ℝ

def avg (f : ℝ → ℝ) (T : ℝ) := ∫ u in (T+1)⁻¹..(T+1), f u

def Exact (f : Input → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (p : I → QubitPair) (L : ℝ),
    1 ≤ L ∧ (∀ i, (p i).Valid L) ∧ ∀ x : Input, f x = ∑ i, a i * (p i).difference x.Z

def Approx (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : Input → ℝ, Exact f ∧
    ∀ x, ∀ᶠ T in atTop, |F x T - f x| ≤ ε

theorem valid_mono {p : QubitPair} {L R : ℝ} (h : p.Valid L) (hl : L ≤ R) : p.Valid R :=
  ⟨h.preserves, h.spectrum, fun s {_ _} _ _ _ _ Z =>
    (h.amplification s Z).trans (mul_le_mul_of_nonneg_right hl (nuclear_nonneg _))⟩

theorem Exact.add {f g : Input → ℝ} (hf : Exact f) (hg : Exact g) :
    Exact (fun x => f x + g x) := by
  obtain ⟨I,_,a,p,L,hL,hp,he⟩ := hf
  obtain ⟨J,_,b,q,R,hR,hq,hk⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim p q,max L R,hL.trans (le_max_left _ _),
    ?_,?_⟩
  · rintro (i|j)
    · exact valid_mono (hp i) (le_max_left _ _)
    · exact valid_mono (hq j) (le_max_right _ _)
  · intro x
    simp only [he, hk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem Exact.mul {f : Input → ℝ} (hf : Exact f) (c : ℝ) : Exact (fun x => c * f x) := by
  obtain ⟨I,_,a,p,L,hL,hp,he⟩ := hf
  refine ⟨I,inferInstance,fun i => c * a i,p,L,hL,hp,?_⟩
  intro x
  simp only [he, mul_sum, mul_assoc]

theorem Exact.approx {f : Input → ℝ} (hf : Exact f) : Approx (fun x _ => f x) :=
  fun _ h => ⟨_,hf,fun _ => Eventually.of_forall fun _ => by simpa using h.le⟩

theorem approx_pair (p : QubitPair) {L : ℝ} (hL : 1 ≤ L) (hp : p.Valid L) :
    Approx (fun x _ => p.difference x.Z) := by
  apply Exact.approx
  exact ⟨Unit,inferInstance,fun _ => 1,fun _ => p,L,hL,fun _ => hp,fun _ => by simp⟩

theorem approx_zero : Approx (fun _ _ => 0) := by
  apply Exact.approx
  exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,1,le_rfl,fun i => i.elim,fun _ => by simp⟩

theorem Approx.add {F G : Family} (hf : Approx F) (hg : Approx G) :
    Approx (fun x t => F x t + G x t) := by
  intro ε hε
  obtain ⟨f,hef,hf'⟩ := hf _ (half_pos hε)
  obtain ⟨g,heg,hg'⟩ := hg _ (half_pos hε)
  refine ⟨_,hef.add heg,fun x => ?_⟩
  filter_upwards [hf' x,hg' x] with t h1 h2
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

theorem Approx.mul {F : Family} (hf : Approx F) (c : ℝ) :
    Approx (fun x t => c * F x t) := by
  intro ε hε
  obtain ⟨f,hef,hf'⟩ := hf (ε/(|c|+1)) (by positivity)
  refine ⟨_,hef.mul c,fun x => ?_⟩
  filter_upwards [hf' x] with t h
  rw [← mul_sub, abs_mul]
  have hh := (le_div_iff₀ (by positivity : 0 < |c|+1)).mp h
  nlinarith only [hh, abs_nonneg (F x t - f x)]

omit [Fintype I] in
theorem approx_sum {F : I → Family} (s : Finset I) (h : ∀ i, Approx (F i)) :
    Approx (fun x t => ∑ i ∈ s, F i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem approx_limit {F : Family} (h : ∀ ε : ℝ, 0 < ε →
    ∃ G : Family, Approx G ∧ ∀ x, ∀ᶠ t in atTop, |F x t - G x t| ≤ ε) : Approx F := by
  intro ε hε
  obtain ⟨G,hG,hg⟩ := h _ (half_pos hε)
  obtain ⟨f,hf,he⟩ := hG _ (half_pos hε)
  refine ⟨_,hf,fun x => ?_⟩
  filter_upwards [hg x,he x] with t h1 h2
  exact (abs_sub_le (F x t) (G x t) (f x)).trans (by linarith)

theorem approx_of_eventuallyEq {F G : Family} (h : ∀ x, F x =ᶠ[atTop] G x)
    (hg : Approx G) : Approx F := by
  refine approx_limit fun ε hε => ⟨_,hg,fun x => ?_⟩
  filter_upwards [h x] with t ht
  simpa [ht] using hε.le

theorem finish (h : Approx (fun x _ => opt x.state)) : Representation := by
  intro η hη
  obtain ⟨f,⟨I,_,a,p,L,hL,hp,he⟩,hf⟩ := h η hη
  let e := (Fintype.equivFin I).symm
  refine ⟨_,a ∘ e,p ∘ e,L,hL,fun i => hp _,?_⟩
  intro A B _ _ _ _ Z hz
  let x : Input := ⟨A,B,Z,hz⟩
  obtain ⟨t,ht⟩ := (hf x).exists
  rw [best_eq_opt hz.1.nonneg]
  rw [he x, ← Equiv.sum_comp e] at ht
  exact ht

end
end QuantumCDS.Uniform
