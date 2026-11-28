# oeis-a385478

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a385478) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/eb07b0dd9e4bbc63edf553e8ee35a036ccb6fb4a)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a385478.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This refutes the divisibility conjecture in Felix Huber’s [OEIS A385478](https://oeis.org/A385478). Both 447 and 596 first occur as divisors of a divisor sum at index 1787. Their greatest common divisor is 149, which already divides the divisor sum at 1489. The smallest fresh divisor therefore cannot divide both of them. Lean checks the finite range of earlier indices.
