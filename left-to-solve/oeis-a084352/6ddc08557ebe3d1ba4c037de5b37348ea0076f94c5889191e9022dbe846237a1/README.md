# oeis-a084352

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a084352) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/f0d0383e59edc045a2262b14b993d593896f5b35)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a084352.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This proves Jason Earls’s conjecture in OEIS A084352. If both prime factors of the same digit length had all digits at least four, their product would have exactly twice that digit length. An even-length decimal palindrome is divisible by 11, so one of the prime factors would be 11 and contain the digit 1.

- https://oeis.org/A084352
