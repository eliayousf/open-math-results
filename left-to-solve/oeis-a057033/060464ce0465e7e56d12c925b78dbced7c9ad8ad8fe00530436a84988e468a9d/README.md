# oeis-a057033

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a057033) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/d2143c54492e2e3c8d194b517aef2a2ecee8e8d8)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a057033.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

Mikhail Kurkov stated the shift relation in [OEIS A057063](https://oeis.org/A057063) on March 10, 2022. The Lean proof relates the exact finite-stage permutations defining [A057033](https://oeis.org/A057033) and A057063 by shifting the fixed prefix and the queried position together.
