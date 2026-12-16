import Statement

/-! Auxiliary definitions for the proof by optimal Bell recovery. -/
namespace QuantumCDS
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Joint amplitudes on reference qubit, Alice's registers and Bob's registers. -/
abbrev Wave (X Y : Type) := Q → X → Y → ℂ

def mass (v : Wave X Y) : ℝ := ∑ s, ∑ x, ∑ y, ‖v s x y‖ ^ 2

/-- Bell-test probability after Bob decodes. -/
def score (v : Wave X Y) (d : Decoder Y) : ℝ :=
  (∑ x, ∑ j : d.Env, ‖∑ s, ∑ y, d.op.amp (s,j) y * v s x y‖ ^ 2) / 2

def swap (v : Wave X Y) : Wave Y X := fun s y x => v s x y

def classMean {n : ℕ} (b : Bool) (f : Word n → Word n → ℝ) : ℝ :=
  let cells := Finset.univ.filter fun z : Word n × Word n => ip z.1 z.2 = b
  (∑ z ∈ cells, f z.1 z.2) / cells.card

def bias {n : ℕ} (f : Word n → Word n → ℝ) : ℝ :=
  mean fun x y => if ip x y then -f x y else f x y

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

/-- Alice outputs the reference, X and U. Bob outputs Y and V.
In disclosure X and Y are discarded. In routing Alice keeps X, sends U,
and Bob sends Y and keeps V. -/
structure Encoders (n : ℕ) (L R X Y U V : Type)
    [Fintype L] [Fintype R] [Fintype X] [Fintype Y] [Fintype U] [Fintype V] where
  a : Word n → Iso L (Q × X × U)
  b : Word n → Iso R (Y × V)

def encode (v : Pure L R) (a : Iso L (Q × X × U)) (b : Iso R (Y × V)) :
    Wave (X × Y) (U × V) :=
  fun s x u => ∑ l, a.amp (s,x.1,u.1) l * ∑ r, b.amp (x.2,u.2) r * v.amp l r

def Encoders.wave (e : Encoders n L R X Y U V) (v : Pure L R) (x y : Word n) :
    Wave (X × Y) (U × V) := encode v (e.a x) (e.b y)

def recover (w : Source L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : ℝ :=
  ∑ i, w.p i * score (e.wave (w.state i) x y) d

def optimal (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n) : ℝ :=
  sSup (Set.range (recover w e x y))

def win (v : Pure L R) (e : Encoders n L R X Y U V) (d : Decoders n X Y U V)
    (x y : Word n) : ℝ :=
  if ip x y then score (e.wave v x y) (d.b x y) else score (swap (e.wave v x y)) (d.a x y)

def success (w : Source L R) (e : Encoders n L R X Y U V) (d : Decoders n X Y U V) : ℝ :=
  ∑ i, w.p i * mean (win (w.state i) e d)

/-- A nonzero Walsh coefficient of the *optimal* Bell score is the
common analytic target. The two resource lower bounds are separate. -/
def LocalBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ |bias (optimal w e)| →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- A constant gap in optimal recovery on the two classes of inputs
forces both resources to grow. The referee knows x and y. -/
def DisclosureBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ classMean true (optimal w e) - classMean false (optimal w e) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- The selected receiver is Alice on zero and Bob on one. We allow
Alice to prepare the reference jointly with her outputs, which includes
applying her isometry to half of a Bell pair. All register sizes are free. -/
def RoutingBound : Prop :=
  ∀ a : ℝ, a < 1 / 4 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V) (d : Decoders n X Y U V),
      1 - success w e d ≤ a → c * Real.sqrt n ≤ formation w

def bitGuess (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : ℝ :=
  (∑ s, bitCorrect w e x y d s) / 2

/-- Twice the optimal probability of guessing a fair secret minus one.
The decoder can depend on both inputs but receives only the messages. -/
def bitDistance (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) : ℝ :=
  2 * sSup (Set.range (bitGuess w e x y)) - 1

def BitBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : BitEncoders n L R X Y U V),
      g ≤ classMean true (bitDistance w e) - classMean false (bitDistance w e) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V


/-- The version charging the smaller register in log dimension. -/
def DimensionBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ |bias (optimal w e)| →
      c * Real.sqrt n ≤ min (Real.logb 2 (Fintype.card L)) (Real.logb 2 (Fintype.card R)) ∧ c * Real.sqrt n ≤ communication U V

variable {Z : Type} [Fintype Z]

/-- The probability of a binary outcome is the squared norm after
applying a contraction. -/
structure Effect (Z Y : Type) [Fintype Z] [Fintype Y] where
  K : Type
  [finiteK : Fintype K]
  amp : K → Z → Y → ℂ
  contraction : ∀ v : Z → Y → ℂ,
    (∑ k, ‖∑ z, ∑ y, amp k z y * v z y‖ ^ 2) ≤ ∑ z, ∑ y, ‖v z y‖ ^ 2

attribute [instance] Effect.finiteK

def Effect.prob (h : Effect Z Y) (v : Z → Y → ℂ) : ℝ :=
  ∑ k, ‖∑ z, ∑ y, h.amp k z y * v z y‖ ^ 2

def decoded (v : Z → X → Y → ℂ) (d : Decoder Y) (h : Effect Z Q) : ℝ :=
  ∑ t, ∑ j : d.Env, h.prob fun z s => ∑ y, d.op.amp (s,j) y * v z t y

def delivered (w : Source L R) (p : Operations n L R X Y U V) (d : Decoders n X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) (h : Effect Z Q) : ℝ :=
  ∑ i, w.p i * (if ip x y then decoded (p.out x y (w.state i) ξ) (d.b x y) h
    else decoded (fun z u t => p.out x y (w.state i) ξ z t u) (d.a x y) h)

def rawErrorAtMost (w : Source L R) (p : Operations n L R X Y U V)
    (d : Decoders n X Y U V) (x y : Word n) (ε : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z] (ξ : Z → Q → ℂ), (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1 →
    ∀ h : Effect Z Q, 2 * |delivered w p d x y ξ h - h.prob ξ| ≤ ε

/-- Raw diamond error averaged over the classical inputs. -/
def DiamondRoutingBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (p : Operations n L R X Y U V) (d : Decoders n X Y U V)
      (err : Word n → Word n → ℝ),
      (∀ x y, rawErrorAtMost w p d x y (err x y)) → mean err ≤ ε →
      c * Real.sqrt n ≤ formation w

/-- On one-inputs a decoder must approximate the identity. On zero-inputs
a state prepared independently of the secret must simulate both messages.
The matrix of amplitudes m purifies this state with environment K. -/
def QubitErrors (w : Source L R) (p : Operations n L R X Y U V) (u v : ℝ) : Prop :=
  (∀ x y, ip x y = true → ∃ d : Decoder (U × V),
    ∀ (Z : Type) [Fintype Z] (ξ : Z → Q → ℂ), (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1 →
    ∀ h : Effect Z Q, 2 * |(∑ i, w.p i * decoded (p.out x y (w.state i) ξ) d h)
                            - h.prob ξ| ≤ u) ∧
  (∀ x y, ip x y = false → ∃ (K : Type) (_ : Fintype K) (m : K → U × V → ℂ),
    (∑ k, ∑ t, ‖m k t‖ ^ 2) = 1 ∧
    ∀ (Z : Type) [Fintype Z] (ξ : Z → Q → ℂ), (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1 →
    ∀ h : Effect Z (U × V), 2 * |(∑ i, w.p i * ∑ t, h.prob (fun z b =>
      p.out x y (w.state i) ξ z t b)) -
      (∑ i, ∑ k, h.prob (fun z b => ξ z i * m k b))| ≤ v)

def QubitBound : Prop :=
  ∀ u v : ℝ, u + v < 3 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (p : Operations n L R X Y U V),
      QubitErrors w p u v →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- For each one-input a single decoder must recover either bit.
For each zero-input one simulated state, purified with environment K,
must pass every binary test within p of the real probability at either
secret. This uses the half trace distance convention. -/
def BitErrors (w : Source L R) (e : BitEncoders n L R X Y U V) (u p : ℝ) : Prop :=
  (∀ x y, ip x y = true → ∃ d : Decoder (U × V), ∀ s,
    1 - u ≤ bitCorrect w e x y d s) ∧
  (∀ x y, ip x y = false → ∃ (K : Type) (_ : Fintype K) (m : K → U × V → ℂ),
    (∑ k, ∑ t, ‖m k t‖ ^ 2) = 1 ∧
    ∀ (s : Q) (h : Effect Unit (U × V)),
      |(∑ i, w.p i * ∑ t, h.prob (fun _ b => e.wave (w.state i) x y s t b)) -
        (∑ k, h.prob (fun _ b => m k b))| ≤ p)

def BitImperfectBound : Prop :=
  ∀ u p : ℝ, u + p < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : BitEncoders n L R X Y U V),
      BitErrors w e u p →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- Formation is bounded by the smaller marginal entropy, which in turn is
bounded by the logarithm of the smaller support dimension. -/
def ResourceOrder : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (w : Source L R), formation w ≤ shared w ∧
      shared w ≤ Real.logb 2 (min (left w).rank (right w).rank)

/-- The pointwise consequence of the matrix Walsh bound used for recovery. -/
def OperatorRigidity : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ (n r : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      [Nonempty A] [Nonempty B] (M : Table n A B), HasRank M r →
      (∀ x y, loss (M x y - (walsh x y : ℂ) • 1) ≤ δ) →
      c * Real.sqrt n ≤ Real.logb 2 (1 + (r : ℝ))

def bitTraceDistance [DecidableEq U] [DecidableEq V] (w : Source L R)
    (e : BitEncoders n L R X Y U V) (x y : Word n) : ℝ :=
  nuclear (bitMessage w e x y 0 - bitMessage w e x y 1) / 2

def BitTraceBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
      (w : Source L R) (e : BitEncoders n L R X Y U V),
      g ≤ classMean true (bitTraceDistance w e) - classMean false (bitTraceDistance w e) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- An outcome with amplitude matrix A has effect A†A. -/
def Effect.matrix (h : Effect Z Y) : Matrix (Z × Y) (Z × Y) ℂ :=
  fun i j => ∑ k, star (h.amp k i.1 i.2) * h.amp k j.1 j.2

/-- For any two output states, measuring all binary effects is equivalent to
testing the unhalved trace norm of their difference. The reference Z is arbitrary. -/
def TraceDuality : Prop :=
  ∀ (Z Y : Type) [Fintype Z] [Fintype Y] [DecidableEq Z] [DecidableEq Y]
    (ρ σ : Matrix (Z × Y) (Z × Y) ℂ), ρ.IsHermitian → σ.IsHermitian →
    ρ.trace = σ.trace → ∀ ε : ℝ, nuclear (ρ - σ) ≤ ε ↔
      ∀ h : Effect Z Y, 2 * |((ρ - σ) * h.matrix).trace.re| ≤ ε

/-- The probability formula agrees with the trace pairing on a pure input. -/
def EffectEvaluation : Prop :=
  ∀ (Z Y : Type) [Fintype Z] [Fintype Y] (h : Effect Z Y) (v : Z → Y → ℂ),
    let ρ : Matrix (Z × Y) (Z × Y) ℂ := fun i j => v i.1 i.2 * star (v j.1 j.2)
    h.prob v = (ρ * h.matrix).trace.re

def DiamondEquivalence : Prop :=
  ∀ (n : ℕ) (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (w : Source L R) (p : Operations n L R X Y U V),
    (∀ d x y ε, routingError w p d x y ε ↔ rawErrorAtMost w p d x y ε) ∧
    (∀ u v, recoveryErrors w p u v ↔ QubitErrors w p u v)

open scoped ComplexOrder in
/-- Every positive trace-one matrix admits a hidden pure ensemble. -/
def AllStates : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] (ρ : Matrix (L × R) (L × R) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → ∃ w : Source L R, w.density = ρ

open scoped ComplexOrder in
/-- Every channel given by a positive Choi matrix of identity output
partial trace is represented by an isometry and a finite environment. -/
def AllChannels : Prop :=
  ∀ (I O : Type) [Fintype I] [Fintype O] [DecidableEq I]
    (J : Matrix (O × I) (O × I) ℂ), J.PosSemidef →
    (∀ i j, ∑ o, J (o,i) (o,j) = if i = j then 1 else 0) →
      ∃ (E : Type) (_ : Fintype E) (a : Iso I (O × E)), ∀ z z' : O × I,
        J z z' = ∑ e, a.amp (z.1,e) z.2 * star (a.amp (z'.1,e) z'.2)

end
end QuantumCDS
