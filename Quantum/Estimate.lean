import Quantum.Operator

/-!
# Entropy-deficit estimators built from local unitaries

The random choice is a single uniform finite sample, independent of the
density matrix. At each scale the operator is averaged over 2^j local
unitary conjugations.
-/

namespace QuantumCDS
open Matrix
open scoped Kronecker
noncomputable section

namespace Estimate

structure Family (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ) where
  a : (j : Fin m) → Fin (2 ^ j.val) → Matrix A A ℂ
  b : (j : Fin m) → Fin (2 ^ j.val) → Matrix B B ℂ
  ha : ∀ j k, (a j k)ᴴ * a j k = 1
  hb : ∀ j k, (b j k)ᴴ * b j k = 1

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}

def Z (W : Family A B m) (T : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (m : ℂ) • 1 - ∑ j : Fin m, ((2:ℂ)^j.val)⁻¹ • ∑ k,
    (W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ

def error (W : Family A B m) (P : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Z W ((Fintype.card (A × B) : ℂ) • P) - (deficit P : ℂ) • 1

end Estimate

def Estimator : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (m : ℕ), 1 ≤ m →
    ∃ (N : ℕ) (_ : 0 < N) (W : Fin N → Estimate.Family A B m),
      ∀ P : Matrix (A × B) (A × B) ℂ, density P → boundedSpectrum P m →
      (∑ w, loss (Estimate.error (W w) P)) / N ≤ 6 ∧
        ∀ w, loss (Estimate.error (W w) P) ≤ Real.sqrt (3 * m)

end
end QuantumCDS
