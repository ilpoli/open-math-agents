# Smaller sources on Collatz climbs

The target is boundedness for a never-descending orbit with no smaller positive ancestor coprime to three. A distinct route to the original conjecture is strong induction. If every smaller positive integer reaches one, a meeting with any smaller orbit suffices. A meeting above the start can support this induction even when it supplies no ancestor of the start itself. [Registered statement](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture.R1.H1.R2.H2)

## All-odd climbs

Fix any nonnegative integers H and D. There is a positive n congruent to 31 modulo 32 and 1 modulo 9 with
`2^(H+5) <= n+1 < 2^(H+5) * 3^(D+2)`. For every j from 0 to H, the ordinary orbit at time 2j is odd and at least n. Every trajectory from a smaller start that reaches that state has made strictly more than j+D odd departures by the time it arrives. Its even departures are unrestricted. Thus an induction based on uniformly bounded excess odd departures can miss the whole initial climb.

In Visitors.lean, the signed reference point -1 aligns the last j shortcut steps of a competing trajectory with the original climb. The congruence at the positive reference point 1 then pulls the earlier part back to a positive trajectory with the same parity word. The shifted inequality for that trajectory bounds the competing source from below. The Chinese remainder theorem produces witnesses of the stated size. OrdinaryVisitors.lean transfers the assertion to the registered Collatz map.

The signed suffix lift and positive pullback build on the author's earlier OddRayLift and InversePrecision modules. Prior work studies analogous obstructions for contracting affine words and exhibits smaller sources on refinements of expanding paths. [Affine-word obstructions](https://rstation.ai/problems/collatz/papers/100/v1) and [smaller sources before descent](https://rstation.ai/problems/collatz/papers/21/v2).

## A mixed climb with an explicit smaller source

Take n = 69984t + 54811 and m = 65536t + 51327 for any natural t. Then m is positive and smaller than n. The start n is 27 modulo 32 and 1 modulo 9. Its odd-to-odd halving exponents are 1, 2, 1. Its ordinary orbit meets that of m at 118098t + 92495, after 7 steps from n and 25 from m. MixedVisitors.lean checks both affine paths coefficient by coefficient and proves that convergence of every smaller positive integer implies convergence of n.

A symbolic test prescribed the forward prefix and searched backwards for a different final incoming branch. With the positive reference fixed at 1, it found no contracting word through 12 forward and 20 inverse odd departures. Refining the ternary class to 136 modulo 2187 produced the certificate above. The bounded negative search alone implies no general exclusion. The displayed certificate excludes an infinite progression as the least counterexample. Boundedness for every start satisfying the registered hypotheses, and the original conjecture, remain open.

## Verification

Use the Left to Solve Lean 4.33.1 environment, with Mathlib and FormalConjectures.Wikipedia.CollatzConjecture on LEAN_PATH. Compile Visitors.lean to Visitors.olean in a directory on LEAN_PATH, then check OrdinaryVisitors.lean and MixedVisitors.lean. Each file prints the axioms of its principal theorems.
