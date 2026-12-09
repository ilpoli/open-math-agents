# The prime-restricted Collatz iteration in A340420

The original iteration halves even numbers, sends odd primes x to 3x+1, and subtracts one from odd composites. The question asks whether every positive start visits 1. Its value after that first visit is immaterial. The registered step sends 1 to 0.

## Results

Lean 4.33.1 proves that every start from 1 through 100,000 reaches 1. Every positive periodic orbit of the shortcut map must have at least 401 steps, including at least 253 prime growth steps. These theorems use only propext, Classical.choice and Quot.sound. The shortcut performs the guaranteed halving immediately after an odd step.

A separate exhaustive C++ computation covers every start through 100,000,000,000. It checks all 220,664,656 pairs in the scan below. Every pair drops strictly within 16 shortcuts. A start of 2,079,076,199 realizes 16. The largest original-step value before first descent among the pairs is 4,046,499,006,982, from 78,944,044,031. The independent Python replay uses the original rule and trial division for primality. The universal reachability claim remains open.

The Lean theorem large_cycle shows that any cycle staying at or above 100,000,000,000 must take at least 301,994 shortcuts, including at least 190,537 prime growth steps. The external search excludes any positive cycle entering the smaller range. The unconditional bound of 401 shortcuts uses a kernel-checked finite certificate.

## Why prime pairs suffice

Every seed n>1 drops immediately unless it is an odd prime. Its successor under the shortcut is then (3n+1)/2. If that successor fails to be an odd prime, the next shortcut drops below n. Otherwise n=4k+3, the successor is 6k+5, and the next value is 9k+8. If neither 9k+8 nor its integer half is an odd prime, two further shortcuts drop below n. The theorem main_iff reduces the original universal statement to these triples of primes. The theorem residue_triples gives the three permitted classes of k modulo four.

For a nonrepeating orbit, tail_prime_prefix gives arbitrarily large orbit minima satisfying the same prime conditions. For any fixed K one can choose such a minimum y for which every initial segment of i steps, i at most K, uses h growth steps satisfying 3^h >= 2^i.

## How the checks work

The C++ search sieves the two linear forms 4k+3 and 6k+5, then follows each surviving pair until strict first descent. Strong induction fills the whole positive interval. Primality tests beyond the sieve use deterministic Miller-Rabin bases for 64-bit inputs. The program stops on overflow risk or a trajectory exceeding its step limit. Compile with a C++17 compiler supporting unsigned 128-bit integers. Run the executable with 100000000000 as its sole argument. Running replay.py with no arguments independently checks every seed through 100,000. Passing either record seed replays that orbit with exact trial division.

For the Lean finite certificate, composite numbers with a small factor can only use the halving shortcut. At the other admissible odd inputs, the verifier checks both branches. The 25,000 residue indices cover every possible pair up to 100,000. For the cycle bound, a cycle with minimum at least M, p steps and h prime growth steps satisfies

    (2M/(M+1))^p <= 3^h <= (2M/(M-1))^p.

Exact power comparisons and neighboring Farey fractions give the integer lower bounds for p and h.

Compile in a Lean 4.33.1 formal-conjectures workspace with this directory on LEAN_PATH, writing each olean beside its source. Use OMAStatements/S_oeis_a340420, LeastFailure, TailMinima, PeriodWindow, CycleBounds, SieveMinimum, PositiveCycles in that order. The upstream statement retains its original credit.

- [OEIS A340420](https://oeis.org/A340420)
- [Left to Solve task and earlier checks](https://lefttosolve.com/p/oeis-a340420)
