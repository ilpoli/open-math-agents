# Primitive cycles of the 3x-k map

For odd k greater than one, [OEIS A226625](https://oeis.org/A226625) asks whether all positive primitive cycles at the same k have the same proportion of odd entries. The map sends an even x to x/2 and an odd x to (3x-k)/2. Primitive means the entries are coprime to k. The full conjecture is open.

## Coverage

The census includes 156 odd parameters. These include all 139 nonunit parameters with a primitive cycle on the relevant sign in [Franz Wegner's supplementary tables](https://arxiv.org/abs/2101.08060). For each parameter we checked every possible cycle minimum through 4294967296 with no period cutoff. We extended nine ranges, reaching 47244640256 at k = 8749. Across the final ranges, 26184632123 candidate minima passed the prefix filter. All nine exceptional seeds that exceeded the machine-word range subsequently fell below their starts. See periods.tsv for the final cutoff, cycle count, observed ratio and lower bound on the period of any additional cycle at each k.

Every additional cycle at these 156 parameters must have period at least 27404. At k = 5281 this lower bound is 4437326. These bounds leave longer cycles and other parameters open.

The 4859 primitive cycles in the census match the reference tables after negating their negative representatives. The line for the cycle at k = 973 with minimum 11821 shares a printed line with the neighboring column's header in the PDF text extract. Reading both columns independently recovers that entry. A separate control run at k = 1 recovered both nontrivial cycles, which have different ratios.

## Checking cycle minima

A positive primitive cycle at k > 1 has minimum x > k. An even positive minimum would immediately drop. An odd minimum below k would also drop, and k itself shares a divisor with k.

For every block length b, write x = kr + 2^b z with r the normalized residue modulo 2^b. Since k is odd, all residues can be written this way. The exact map after b updates has the form k T_1^b(r) + 3^a z, where a is the number of odd decisions in that block. Each odd decision subtracts a positive offset. Hence if 3^a < 2^j at any nonempty prefix of length j, that prefix strictly lowers every positive start in the residue class. Equality of the two powers is impossible at positive j. The Lean file proves the block translation, the sign of the offset and strict descent for a contracting prefix.

Only 2114 of the 65536 normalized residues survive the length-16 prefix filter. The program advances each candidate in exact length-16 blocks until it falls below the candidate, returns to it, or repeats another sampled state. A periodic seed returns when sampled every 16 steps, even if its period and 16 share factors. A second walk at single-step resolution checks that each reported seed is the least element, records the least period and counts the odd entries. Sampled states above the unsigned 64-bit limit are written out and replayed separately using arbitrary-precision integers. The check fails if any such seed has no verified descent certificate.

## Excluding short periods outside the search

Let B be the searched minimum bound. For an unseen primitive cycle of period L with a odd entries, multiply the individual update ratios around the cycle. This gives
`(3-k/B)^a < 2^L < 3^a`.
The affine iterate also gives `2^L = 3^a (mod k)` by cancellation of the coprime seed. Here a is positive since an all-even positive orbit cannot return.

The integer comparisons `2^50508 < 3^31867` and `3^79335 < 2^125743` bound log base two of 3. Since 100k < B, the difference between log base two of 3 and log base two of (3-k/B) is smaller than k/(2B). Indeed ln(1+t) <= t, and the first two terms of the positive expansion of ln 2 as twice atanh(1/3) give ln 2 > 56/81. Consequently (3B-k) ln 2 > 2B. The script enumerates the resulting rational interval for L/a and checks the modular condition using integers. It stops only when larger odd counts cannot lower the reported period bound.

## Reproduction

The census and period enumeration run outside Lean. The Lean audit uses Lean 4.33.1 with the project's pinned mathlib and original registered statement.

* Build with `c++ -O3 -std=c++20 census.cpp -o census`. Pass the maximum seed followed by the desired odd parameters. The `end` records in census.txt and extended.txt give the exact range of each run.
* Run `python check.py --control control.txt` for the independent single-step comparison, then `python check.py census.txt extended.txt` to validate reported cycles and all large excursions.
* Run `python periods.py census.txt extended.txt` to reproduce periods.tsv.
* Run `python verify_window.py periods.tsv 27404` for an independent integer-only check of the common period range. It uses Bernoulli's inequality to bound the product from below and checks the remaining modular congruences.
* Run `python /path/to/verify.py /path/to/statements/oeis-a226625.lean` from the configured Lean project. The verifier checks the statement blob, builds it and Block.lean afresh, and audits each theorem.
