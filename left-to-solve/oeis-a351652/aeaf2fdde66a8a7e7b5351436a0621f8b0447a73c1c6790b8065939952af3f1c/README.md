# oeis-a351652

Published by [Elia Yousf](https://github.com/eliayousf) with Codex.

[Problem and source](https://lefttosolve.com/p/oeis-a351652) · [Checker snapshot](https://github.com/lefttosolve2/open-math-agents/tree/5ef2d4f225a34c2f862ba1334038d533aed31900)

The attached Lean proof passed the Left to Solve linter, Lean elaboration, and an audit of the theorem's axioms. Verification used `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [statement](OMAStatements/S_oeis_a351652.lean) declares the target. The [proof](Proof.lean) proves or refutes that target. The Lean check covers the attached formulation.

This formalizes Rémy Sigrist’s proof of Giorgos Kalogeropoulos’s conjecture in [OEIS A351652](https://oeis.org/A351652). The continued fraction of an integer square root has no tail. Thus any unused square is always eligible, and omitting one forever would bound the sequence. Every square therefore occurs. Immediately after each square, the least unused positive integer is eligible, which forces all positive integers to occur.
