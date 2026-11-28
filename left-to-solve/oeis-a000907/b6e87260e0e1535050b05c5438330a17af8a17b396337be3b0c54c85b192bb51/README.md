# oeis-a000907

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a000907) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/7ca1fccfb337e8fe2853bd6b9a94257ea47dc916)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a000907.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

R. J. Mathar proposed the recurrence in [OEIS A000907](https://oeis.org/A000907). Václav Kotešovec recorded the equivalent closed form there in 2016. The Lean proof derives it for the exact fixed-point-free permutation definition by counting the two possible cycle types.
