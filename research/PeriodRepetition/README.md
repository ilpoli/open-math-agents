# A polynomial size condition under repeated Collatz periods

The cycle criterion quantifies over every positive return time k. Its additional assumption is that the cycle minimum n is at most 2^100 times the 21st power of the number of odd departures in those k steps. A positive cycle minimum is odd, since an even minimum would decrease immediately. Repeat a return of length k exactly n times. The distinct times 0, k, ..., (n-1)k all begin at n, so the new odd count is at least n. The numerical criterion now holds for this return time using only integer arithmetic.

Period.lean proves in both directions that the registered polynomial criterion is equivalent to the entire parent no-nontrivial-cycles statement, independently of the companion bound on a linear form in logarithms. A condition involving the least period or the number of distinct odd states would require a separate argument. The global cycle-exclusion problem remains open.

The proof uses the minima, orbit-of-one and period-reduction lemmas from the registered module, Mathlib's IsPeriodicPt.const_mul, and a finite-set injection. Check with Lean 4.33.1 in the Left to Solve environment containing the registered module. The two axiom audits list propext, Classical.choice and Quot.sound.

[Criterion](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture.R1.H2.R3.H2) and [parent](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture.R1.H2).
