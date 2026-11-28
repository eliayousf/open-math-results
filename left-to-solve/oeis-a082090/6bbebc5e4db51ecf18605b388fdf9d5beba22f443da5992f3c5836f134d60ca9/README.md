# oeis-a082090

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a082090) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/d0b193f4d39e2a3853c4853aca384e0be52d52da)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a082090.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

The tower extremum is stated in [OEIS A082090](https://oeis.org/A082090). Henry Bottomley records the one-step extremum for the prime-index sum in [OEIS A056239](https://oeis.org/A056239). This Lean proof derives that bound from Bertrand's postulate and verifies it under the exact fuel-based iteration.
