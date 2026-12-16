import Quantum.Interfaces

/-!
# Independence of the source ensemble

The decoder acts on the transmitted and retained registers, without
access to the source label. Each final amplitude is a linear function of
the source amplitudes. Its mean squared norm depends only on the density.
-/
namespace QuantumCDS
open Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] {n : ℕ}

private def LinearAmp (f : Pure L R → ℂ) : Prop :=
  ∃ c : L × R → ℂ, ∀ v, f v = ∑ i, c i * v.amp i.1 i.2

private theorem amp_linear (l : L) (r : R) :
    LinearAmp (fun v : Pure L R => v.amp l r) := by
  classical
  refine ⟨fun i => if (l,r) = i then 1 else 0, fun v => ?_⟩
  simp [ite_mul]

private theorem linear_scale (a : ℂ) {f : Pure L R → ℂ} (hf : LinearAmp f) :
    LinearAmp (fun v => a * f v) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => a * c i, fun v => ?_⟩
  simp only [hc, mul_sum, mul_assoc]

private theorem linear_sum {I : Type} [Fintype I] {f : I → Pure L R → ℂ}
    (hf : ∀ i, LinearAmp (f i)) : LinearAmp (fun v => ∑ i, f i v) := by
  unfold LinearAmp at hf
  choose c hc using hf
  refine ⟨fun j => ∑ i, c i j, fun v => ?_⟩
  simp only [hc, sum_mul]
  exact sum_comm

private theorem wave_linear (e : Encoders n L R X Y U V) (x y : Word n)
    (s : Q) (t : X × Y) (u : U × V) :
    LinearAmp (fun v => e.wave v x y s t u) := by
  unfold Encoders.wave encode
  apply linear_sum
  intro l
  apply linear_scale
  apply linear_sum
  intro r
  exact linear_scale _ (amp_linear l r)

private theorem expectation_sq (w : Source L R) (f : Pure L R → ℂ)
    (c : L × R → ℂ) (hc : ∀ v, f v = ∑ i, c i * v.amp i.1 i.2) :
    ((∑ k, w.p k * ‖f (w.state k)‖ ^ 2 : ℝ) : ℂ) =
    ∑ i, ∑ j, c i * star (c j) * w.density i j := by
  have hex (v : Pure L R) : ((‖f v‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * star (c j) * (v.amp i.1 i.2 * star (v.amp j.1 j.2)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, hc v, star_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star_mul]
    ring
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hex, Source.density, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

variable {w w' : Source L R}

private def Agree (w w' : Source L R) (f : Pure L R → ℝ) : Prop :=
  (∑ k, w.p k * f (w.state k)) = ∑ k, w'.p k * f (w'.state k)

private theorem agree_sq (h : w.density = w'.density) {f : Pure L R → ℂ}
    (hf : LinearAmp f) : Agree w w' (fun v => ‖f v‖ ^ 2) := by
  obtain ⟨c,hc⟩ := hf
  unfold Agree
  apply Complex.ofReal_injective
  rw [expectation_sq w f c hc, expectation_sq w' f c hc, h]

private theorem agree_div (a : ℝ) {f : Pure L R → ℝ} (hf : Agree w w' f) :
    Agree w w' (fun v => f v / a) := by
  unfold Agree at *
  simp only [← mul_div_assoc, ← sum_div, hf]

private theorem agree_sum {I : Type} [Fintype I] {f : I → Pure L R → ℝ}
    (hf : ∀ i, Agree w w' (f i)) : Agree w w' (fun v => ∑ i, f i v) := by
  unfold Agree
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => hf i

private theorem agree_score (h : w.density = w'.density) (d : Decoder Y)
    (v : Pure L R → Wave X Y) (hv : ∀ s x y, LinearAmp (fun t => v t s x y)) :
    Agree w w' (fun t => score (v t) d) := by
  unfold score
  apply agree_div
  apply agree_sum
  intro x
  apply agree_sum
  intro j
  apply agree_sq h
  apply linear_sum
  intro s
  apply linear_sum
  intro y
  exact linear_scale _ (hv s x y)

theorem recover_eq (e : Encoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) (h : w.density = w'.density) :
    recover w e x y d = recover w' e x y d :=
  agree_score h d (fun v => e.wave v x y) (wave_linear e x y)

theorem success_eq (e : Encoders n L R X Y U V) (d : Decoders n X Y U V)
    (h : w.density = w'.density) : success w e d = success w' e d := by
  change Agree w w' (fun v => mean (win v e d))
  unfold mean
  apply agree_div
  apply agree_sum
  intro x
  apply agree_sum
  intro y
  unfold win
  cases ip x y with
  | true =>
    exact agree_score h (d.b x y) (fun v => e.wave v x y) (wave_linear e x y)
  | false =>
    exact agree_score h (d.a x y) (fun v => swap (e.wave v x y))
      (fun s u t => wave_linear e x y s t u)

end QuantumCDS
