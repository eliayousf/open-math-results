# oeis-a091916

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a091916) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/a9f5413c23e85b434e880f237d5d7141d302729b)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a091916.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This Lean proof formalizes the recurrence for Ralf Stephan’s OEIS A091916 conjecture. Tomislav Došlić proved the stronger explicit formula in Theorem 4.1 of *Maximum Product Over Partitions Into Distinct Parts*, Journal of Integer Sequences 8 (2005), Article 05.5.8. The Lean proof uses direct replacements of odd parts and adjoins or removes a part equal to 3.

- https://cs.uwaterloo.ca/journals/JIS/VOL8/Doslic/doslic33.pdf
- https://oeis.org/A091916
