# oeis-a087304

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a087304) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/8cea0fd158113ad6efadfed05975e66357ca99f4)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a087304.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This proves Amarnath Murthy’s [OEIS A087304 conjecture](https://oeis.org/A087304). The related [OEIS A340204 entry](https://oeis.org/A340204) gives a repunit concatenation for numbers coprime to 10. Here, two repunits with equal residues modulo the given positive integer yield a nonzero multiple with digits only 0 and 1, for any modulus. Appending this block preserves the nonzero digit product and gives a number strictly between two successive decimal shifts of the original integer.
