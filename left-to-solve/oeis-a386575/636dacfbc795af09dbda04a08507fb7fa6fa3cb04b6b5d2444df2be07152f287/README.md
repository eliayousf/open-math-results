# oeis-a386575

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a386575) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/d9cae0c4ec8be3656bde7b22a7783fe943fc7f23)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a386575.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

Gus Wiseman stated the equivalence in [OEIS A386575](https://oeis.org/A386575). The Lean proof uses the constant runs of a prime-factor permutation and the converse construction by concatenating the chosen constant blocks.
