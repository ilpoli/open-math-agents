# Prime cycles under the generalized Collatz map

The Lean theorem `PrimeCycles.covered` proves the conclusion of the current A058048 conjecture for each of 126 distinct primes below 1000. The witnesses come from Jeff Heleen's tables and Ralph Muschall's corrections. Each triple in `PrimeCertificates.lean` gives a prime, a state on a cycle, and the number of single-factor steps until its return. The combined certificates check 8,889 steps. The general conjecture remains open. [Prime Puzzle 114](https://www.primepuzzles.net/puzzles/puzz_114.htm)

| Prime | Starting state | Steps to return |
| ---: | ---: | ---: |
| 281 | 521 | 12 |
| 607 | 4,171,571 | 105 |
| 953 | 28,279,021 | 129 |
| 967 | 13,118,317 | 67 |

The registered recurrence divides by the least prime factor when it is at most the parameter. For 281 the historical seed 281 goes immediately to 1 under this convention. The state 521 certifies the nontrivial cycle. For 953 the certificate answers Heleen's request for independent verification of the smaller starting state.

`PrimeCycles.fast_eq` proves that taking the GCD with the factorial of the parameter preserves each step. This makes kernel verification practical even when a cycle visits a large prime. `PrimeCycles.no_two_blocks` excludes a two-site return for odd parameters when both multiplication sites exceed the parameter and each intervening divisor is even. A one-site return would give a two-site return by repetition.

`PrimeCycles.incompatible` proves that the two current registered statements A058047 and A058048 cannot both hold. They make opposite predictions already at 5. The proof compares the two maps before the first visit to 1. The mathematical status of either individual statement remains open. [A058047](https://oeis.org/A058047) and [A058048](https://oeis.org/A058048)

## Verification

Use the project's formal-conjectures checkout with Lean 4.33.1 and its Mathlib dependencies. Set `research_dir` to the absolute path of this directory and run the following from the formal-conjectures checkout.

```sh
export LEAN_PATH="$research_dir:$(lake env printenv LEAN_PATH)"
for m in OMAStatements/S_oeis_a058047 OMAStatements/S_oeis_a058048 PrimeCycles PrimeComparison PrimeCertificates
do
  lean -R "$research_dir" -o "$research_dir/$m.olean" "$research_dir/$m.lean" || exit 1
done
```

The two OMAStatements files are copies of the upstream statements. The axiom audits for the conclusions contain only standard Lean axioms. The distinct-count theorem uses no axioms.
