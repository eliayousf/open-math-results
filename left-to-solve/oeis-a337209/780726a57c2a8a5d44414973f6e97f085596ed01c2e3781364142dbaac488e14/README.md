# oeis-a337209

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a337209) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/9b05a80054da6fc8c8930a51ed346dae2c2a48a1)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a337209.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

Omar E. Pol's row-sum conjecture appears in [OEIS A337209](https://oeis.org/A337209). The equivalent weighted partition identity is recorded in [A066186](https://oeis.org/A066186) and in the divisor-sum recurrence for [A000041](https://oeis.org/A000041). The Lean proof weights the same deletion bijection used for the unweighted [A339258 formalization](https://github.com/lefttosolve2/open-math-agents/pull/30244) by the size of the deleted part.
