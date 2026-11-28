# oeis-a014701

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a014701) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/63cc43689b38f366f01b0b46897685a2f362a143)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a014701.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

The Chandah-sutra multiplication count is recorded in [OEIS A014701](https://oeis.org/A014701). The Lean proof derives the minimum for the exact valid step lists by keeping one or two initial ones and halving the remaining steps.
