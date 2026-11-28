# oeis-a055170

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a055170) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/dd98a0c9b6d9594837c77ff489bed97d84fc698e)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a055170.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This formalizes Clark Kimberling’s permutation claim for the order of first occurrences in A055168, with noun–adjective ordering and zero-based indices. The zero-frequency argument is attributed to Rémy Sigrist in the merged statement. Each stage appends one zero and then records the preceding prefix’s number of zeros, so every nonnegative integer eventually occurs.

- https://oeis.org/A055170
- https://oeis.org/A055168
