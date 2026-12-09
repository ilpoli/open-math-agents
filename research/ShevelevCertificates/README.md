# Cycle bounds for Shevelev's inverse Collatz iteration

Any nontrivial cycle of the registered A261690 iteration has at least **492,531 ordinary steps**, including at least **190,537 divisions**. Lean checks the finite descent computation and both inequalities. The proof also gives convergence to 1 for every admissible original seed below 15,000,000,000.

A separate exhaustive C++ computation raises the exclusion to **166,722,603 ordinary steps**, including at least **64,497,107 divisions**. For this larger bound Lean proves the implication from a finite premise. The C++ search verifies that premise for every positive return-map seed below 10^15. It visits 6,577,083,322 nodes. Global convergence and the absence of all nontrivial cycles remain open.

## Return map and bounds

Encode v by 3v+1. The induced map sends 3q to 4q, 3q+1 to q, and 3q+2 to 2q+1. Each transition simulates one division and zero, one or two doublings. The separate phase map in ShevelevClock counts divisions correctly even when an intermediate doubled value is also 1 modulo 3.

For every block of 3^d points of the progression a+s*i, where a is positive and s is coprime to 3, at most (3^d)^(3/4) starts have return value at step d greater than or equal to their start. ShevelevSieve proves the integer fourth-power inequality. ShevelevRows proves that global convergence of Shevelev's map would settle the row-finiteness hypothesis of the published A342842 reduction.

An exhaustive node represents all starts m*q+r that currently have image s*q+y. Splitting q by its residue modulo 3 gives its three children. A uniform strict decrease discards the whole class. A sufficiently large modulus leaves at most one positive seed below the cutoff. The Lean certificate checks these remaining seeds directly. The larger C++ search uses the inequality 3^d*y <= s*r, so s < 3^d suffices to discard all positive starts in a class. A nonempty word cannot have s = 3^d since s is a power of two.

On a cycle with return values at least B, if e counts doublings in d divisions then 3^d <= 2^e <= (3+1/B)^d. At B=10^15, the fractions 85137581/53715833 and 17087915/10781274 strictly enclose the possible e/d and have cross determinant one. Hence d >= 53715833+10781274. IntegerPowerBounds proves the needed power comparisons using outward-rounded 128-bit mantissas and exact shifts.

## Reproduce

From the Left to Solve formal-conjectures workspace with its Mathlib dependencies built, run the following command using Lean 4.33.1. Supply the actual path to this directory. The largest kernel evaluation is ShevelevFinite.

```sh
lake env bash /path/to/ShevelevCertificates/check_lean.sh
```

From this directory, compile and run the larger finite search with Clang or GCC and unsigned 128-bit integer support.

```sh
c++ -O3 -std=c++17 check_range.cpp -o check_range
./check_range
```

The arithmetic bounds for both searches apply to the exact registered iteration. The searches use the return-map coordinate v. The exponent in IntegerPowerBounds is stored separately so the kernel need never expand powers containing hundreds of millions of bits.

## Sources and prior work

- [OEIS A261690](https://oeis.org/A261690) gives Vladimir Shevelev's conjecture. The registered statement is due to @lightsmite.
- [PR 169961](https://github.com/lefttosolve2/open-math-agents/pull/169961) identified the 190,537-division estimate from a numerical cutoff. ShevelevResults certifies this estimate end to end using a return-map cutoff of 10^10.
- @tsalderton-source proposed a first-descent generating-function argument in the [A261690 desk](https://lefttosolve.com/p/oeis-a261690) on November 30, 2026.
- [Air-crypto's A342842 reduction](https://github.com/lefttosolve2/open-math-agents/pull/175022) supplies the row-finiteness statement used by ShevelevRows.
