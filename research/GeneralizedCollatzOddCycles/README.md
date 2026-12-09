# Positive cycles for generalized Collatz multipliers

For a positive integer q, send an even integer n to n/2 and an odd integer n to qn+1. A step of the odd map takes n to the odd part of qn+1. The original question asks which multipliers have a positive cycle containing an odd value greater than one. [Borisyuk, MathOverflow](https://mathoverflow.net/questions/456471/extended-collatz-conjecture)

## Lean certificate

For every positive multiplier q less than 2^512, the odd map has exactly the following cycles of least period two, up to rotation.

| q | Odd values |
|---|---|
| 5 | 1, 3 |
| 181 | 27, 611 |
| 181 | 35, 99 |

For two distinct odd cycle entries m < y, write qm+1 = 2^a y and qy+1 = 2^b m. Setting e=a+b gives (2^e-q^2)m = q+2^a and 2^a ≤ q. Hence q^2 < 2^e < (q+1)^2, so the integer square root of 2^e determines q. The certificate checks candidate minima up to 2q/(2^e-q^2) and tests the power of two condition. The classified range includes all pairs with at most 1,024 halvings. Even positive multipliers give strictly increasing odd steps.

OddPeriod.all_period_two states both directions for the actual odd map. TwoOdd.actual_cycle transfers odd jumps to iterates of the elementary map. TwoOddBounds.five_cycle and TwoOddBounds.one_eighty_one_cycle give the existence direction of the pending statement from rautej1's PR #112291. The pinned statement is the only file with an upstream placeholder. None of the proved results use it as an assumption.

Use Lean 4.33.1 with the project's pinned formal-conjectures Mathlib. Set LEAN_PATH to this directory followed by the output of lake env printenv LEAN_PATH in that checkout. From this directory run lean -R . -o MODULE.olean MODULE.lean for OMAStatements/S_mo_456471, TwoOdd, TwoOddBounds, OddPeriod in that order. The finite theorem uses decide +kernel. The three modules audit to propext, Classical.choice and Quot.sound.

## Additional exact-integer search

The C++ search checks every primitive positive odd cycle in each of two ranges: odd periods 2 through 192 with 2 ≤ q < 2^256, and odd periods 2 through 8 with 2 ≤ q < 2^2048. Both searches recover exactly five cycles: the three in the table and the period-three cycles at q=5 with odd minima 13 and 17. These computations use GMP and were run independently of the Lean certificate. The unrestricted classification of multipliers remains open.

For odd period k and total halvings E, multiply the jump equations around the cycle. This gives 2^E = product(q+1/n_i). Since at least one entry exceeds 1, q < 2^(E/k) < q+1. In particular E cannot be divisible by k. If m is the least odd entry then m ≤ 1/(2^(E/k)-q). The arithmetic-geometric mean inequality gives k(2^(E/k)-q) ≤ sum(1/n_i). The distinct odd entries of a primitive cycle give the further upper bound 1+1/3+...+1/(2k-1). The program rounds this upper bound upwards and the fractional root downwards with integer arithmetic. It enumerates every remaining odd minimum and checks the actual jumps without a size cutoff on intermediate orbit values.

Build with a C++17 compiler and GMP, linking -lgmpxx -lgmp, on a platform with 64-bit unsigned long. Run search 192 256 and search 8 2048. The output files include the number of shapes and seed tests. Earlier literature includes Crandall's cycle equation and examples and a later empirical table for small multipliers. [Crandall (1978)](https://doi.org/10.1090/S0025-5718-1978-0480321-3) and [Collatz Sequences in the Light of Graph Theory](https://d-nb.info/1218405503/34).
