# oeis-a066897

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a066897) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/17cf4739bba69a44aa5b401e737f7a12793de449)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a066897.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

The alternating-sum identity for partitions is recorded at [OEIS A066897](https://oeis.org/A066897). Emeric Deutsch describes the conjugation argument in [OEIS A103919](https://oeis.org/A103919). This Lean proof implements it with Mathlib's Young-diagram transposition.
