# oeis-a007901

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a007901) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/26ca13b5e6145a0b5d54b97452f99620371efc8a)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a007901.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This proves R. J. Mathar’s recurrence for the coefficient sequence in OEIS A007901. Joerg Arndt records its generating function from Richard P. Stanley’s *Enumerative Combinatorics*, Volume 2, Problem 6.50. The Lean proof uses the Catalan ratio and the defining coefficient recurrences.

- https://oeis.org/A007901
