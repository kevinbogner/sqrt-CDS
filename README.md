# sqrt-CDS

Lean 4 formalization of *Square-root lower bounds for classical and quantum conditional disclosure of secrets and f-routing*.

[Statement.lean](Statement.lean) defines the models and states the results using only Mathlib. [Proofs.lean](Proofs.lean) proves all three numbered results.

| Paper | Lean theorem |
| --- | --- |
| Theorem 1 | `SqrtCDS.theorem1` |
| Lemma 2 | `SqrtCDS.holevo` |
| Lemma 3 | `SqrtCDS.matrixWalsh` |

## Build and audit

[Elan](https://github.com/leanprover/elan) selects the pinned Lean version. Run `lake exe cache get` for a faster first build, then `lake build` to compile the proofs and run [Audit.lean](Audit.lean). The audit checks the theorem statements and allows only Lean's three standard axioms. Run `lake env lean --run audit/Kernel.lean` to replay the proofs in Lean's kernel.
