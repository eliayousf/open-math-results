# mo-462095

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/mo-462095) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/d97dfb20bbeb46cc75e86540d4409b90690b3e28)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_mo_462095.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This formalizes the 12-colouring proof in domotorp’s accepted MathOverflow answer, which identifies the argument as AI-generated. The proof uses fractional-part buckets, telescoping differences, and the integer norm in the quadratic field of √2. The answer cites Boshernitzan and Damanik’s work on pinned repetitions as related prior work.

- https://mathoverflow.net/a/516794
- https://mathoverflow.net/questions/462095/nonrepetitive-nonhomogenous-partition-regularity
