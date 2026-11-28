# oeis-a340526

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a340526) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/efbd21471124c272a9a92fd6d9127f88bae61a6f)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a340526.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

Omar E. Pol stated the two conjectures in [OEIS A340526](https://oeis.org/A340526). The matching convolution is recorded in [OEIS A284870](https://oeis.org/A284870). This proof reindexes the block sums and uses the partition-deletion bijection from the [A339258 formalization](https://github.com/lefttosolve2/open-math-agents/pull/30244).
