# Finite tests for Terras crossings and the Collatz boundedness reduction

For the shortcut map T, a first coefficient crossing occurs at the first positive depth d with 3^u < 2^d, where u is the number of odd inputs before depth d. A starting value n >= 2 is exceptional if T iterated d times is still at least n at that crossing.

## What Lean proves

* For a given u, the only possible crossing depth is d = floor(log_2(3^u)) + 1. Every exceptional start satisfies both 3n <= 2^79 u^17 and n <= floor(u 2^d / (3(2^d - 3^u))). The first bound uses the exponent-16 gap proved in PR 244774. The second follows from the actual prefix product and the inequality 1 - 1/x <= log(x).
* The executable Finset named exceptions u tests each start through the smaller integer cutoff. Its trajectory calculation records the current value, the number of odd inputs and whether any earlier coefficient crossed. The theorem terras_iff_empty identifies the exact registered Terras conjecture with emptiness at every u.
* The ordinary Collatz clock at shortcut depth d is d + u. The theorem ordinary_obstruction_iff_bounded identifies the registered Collatz boundedness step R1.H1.R1.H2 with boundedness of the exceptional starts in its 13 residue classes modulo 128. It covers prefixes that end between two shortcut iterates.
* At any fixed number r of maximal odd runs the exceptional starting integers form an explicitly computable finite set, runExceptions r. The proof gives u <= max(512, (97 * 2^r)^2). A block of a odd steps starting at x requires 2^a to divide x+1. Iteration over r blocks gives 2^u <= (n+1)^(2^r-1). Combining this with the polynomial upper bound on n gives the stated limit. The theorem mem_runExceptions checks the exact specification, including the number of maximal runs in the actual trajectory.

The Collatz step requires a single bound on starting values as the number of runs grows. Lean also proves that failure of this step produces an actual exception above any prescribed starting cutoff and run-count cutoff simultaneously. The present bound depends on the number of runs. The finite sets can be very large. No exhaustive computation at their general upper limits was used.

## Prior work and inputs

Known.lean reuses the already accepted classical halves of the Terras conjecture, retaining the original namespace and removing the final wrapper to avoid a name collision. [Accepted source](https://github.com/lefttosolve2/open-math-agents/blob/31dcb624fe0798da7a8dce98871e7a88fb3ad97a/proofs/oeis-a126241.R1.H1.lean)

The parity-count and paradoxical-sequence questions are studied by Rozier and Terracol. De Jesús treats odd-run growth and reports exclusion of first-crossing exceptions for at most 81 runs. The proof here provides kernel-checked finite tests for each run count without importing that reported exclusion. [Rozier and Terracol](https://arxiv.org/abs/2502.00948), [De Jesús](https://hexagonmath.org/pdf/2611.00459v4)

## Reproduction

Run verify.py with three arguments in order. Supply a built OMA pinned formal-conjectures project, an open-math-agents checkout containing the registered statement and reductions, and the standalone gap proof from commit 2b91ec65596738f36eec7848b16f7e4605d2efeb. The script checks the Git blob of the proof and rebuilds all five consequence modules in a temporary directory. The axioms listed for the final equivalences and run theorems are propext, Classical.choice and Quot.sound. [Gap proof](https://github.com/ilpoli/open-math-agents/blob/2b91ec65596738f36eec7848b16f7e4605d2efeb/proofs/CollatzConjecture.collatz_conjecture.R1.H2.R3.H1.lean)
