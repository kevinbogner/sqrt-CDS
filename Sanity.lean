import Lower.Upper
import Lower.Errors
import Quantum.Resource
import Quantum.MixedDiamond
import Quantum.DensitySource
import Quantum.Channels
import Quantum.TraceDuality

/-!
# Checks on the protocol definitions

The opening example passes both tests with zero error. Two extreme
transcripts show why each test matters. The quantum checks relate the
encodings of states, channels, resources and errors to their matrix definitions.
-/

namespace SqrtCDS.Sanity

section Classical
open ExplicitCDS ExplicitCDS.Perfect Finset Real

/-- Alice sends the uniform mask shifted by the secret times her input.
Bob sends the inner product of the mask with his input. -/
theorem opening_protocol (n : ℕ) :
    (∀ r, (Perfect.scheme n).prior.mass r = (Fintype.card (Word n) : ℝ)⁻¹) ∧
    (Perfect.scheme n).Errors 0 0 ∧
    (Perfect.scheme n).communication = (n : ℝ) + 1 ∧
    (Perfect.scheme n).tapeEntropy = (n : ℝ) := by
  have hl : logb 2 (Fintype.card (Word n)) = n := by
    simp [Word, logb_pow, logb_self_eq_one]
  refine ⟨fun _ => rfl, Perfect.errors n, ?_, ?_⟩
  · rw [Scheme.communication, hl]
    simp [logb_self_eq_one]
  · change (∑ r, (uniform n).mass r * logb 2 (1 / (Fintype.card (Word n) : ℝ)⁻¹)) = _
    rw [← sum_mul, (uniform n).total, one_mul, one_div, inv_inv, hl]

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
  (p : Scheme n R A B) (x y : Word n) {e d : ℝ}

/-- On a one input, identical transcript laws force a decoding error of at least half. -/
theorem silent_rejected (hxy : ip x y = true)
    (hs : p.transcript x y false = p.transcript x y true) (hp : p.Errors e d) :
    1 / 2 ≤ e := by
  obtain ⟨_, _, hd⟩ := hp.1
  obtain ⟨h₀, h₁⟩ := hd x y hxy
  rw [hs] at h₀
  linarith

/-- On a zero input, a transcript revealing the secret forces a simulator
error of at least half. No transcript can have positive mass for both secrets. -/
theorem cleartext_rejected (hxy : ip x y = false) (read : A × B → Bool)
    (hleak : ∀ s z, p.transcript x y s z ≠ 0 → read z = s) (hp : p.Errors e d) :
    1 / 2 ≤ d := by
  obtain ⟨sim, hs⟩ := hp.2 x y hxy
  have h : p.common x y ≤ 0 := by
    refine sum_nonpos fun z _ => ?_
    by_contra! hz
    obtain ⟨h₀, h₁⟩ := lt_min_iff.mp hz
    have := (hleak false z h₀.ne').symm.trans (hleak true z h₁.ne')
    contradiction
  rw [p.common_eq] at h
  linarith [p.distance_of_simulator x y sim hs]

end Classical

open QuantumCDS

/-- Every density matrix has a representation as a hidden ensemble. -/
theorem all_states : AllStates := by
  intro L R _ _ ρ h ht
  exact source_of_density h ht

/-- Every channel given by its Choi matrix has an isometric implementation. -/
theorem all_channels : AllChannels := by
  intro I O _ _ _ J h ht
  exact isometry_of_choi h ht

/-- Entanglement of formation is bounded by the smaller marginal entropy,
which is bounded by the logarithm of the smaller support dimension. -/
theorem resources : ResourceOrder := by
  intro L R _ _ _ _ w
  exact resource_order w

/-- The effect tests agree with the trace pairing and the routing error
agrees with the diamond norm convention for mixed inputs. -/
theorem error_conventions : TraceDuality ∧ EffectEvaluation ∧ DiamondEquivalence :=
  ⟨trace_duality, effect_evaluation, diamond_equivalence⟩

end SqrtCDS.Sanity
