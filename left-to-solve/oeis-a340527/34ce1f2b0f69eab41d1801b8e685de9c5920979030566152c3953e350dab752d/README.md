# oeis-a340527

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a340527) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/bacc918234848b4de19e4718efa3a958b9df6b57)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a340527.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

Omar E. Pol stated the two identities formalized here in [OEIS A340527](https://oeis.org/A340527). The matching divisor-sum convolution is recorded in [OEIS A182738](https://oeis.org/A182738). The Lean proof uses the weighted partition bijection from [A337209](https://github.com/lefttosolve2/open-math-agents/pull/30389) and the triangular reindexing used for [A340526](https://github.com/lefttosolve2/open-math-agents/pull/30521).
