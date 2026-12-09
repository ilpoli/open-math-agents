# Signed Collatz reachability and a period bound

For the original map in [A386885](https://oeis.org/A386885), every nonzero integer x with |x| <= 366,503,875,925 reaches 1. Every positive x congruent to 1 modulo 3 through 824,633,720,833 also reaches 1. Any cycle avoiding both zero and one has at least 19,291,084 steps of the original map.

These statements combine an exhaustive C++ descent calculation with Lean proofs of the coordinate conversion and the conditional period bound. The unbounded convergence conjecture is open.

## Finite calculation

Write S for the shortcut that applies one original step at an even input and two at an odd input. It reverses sign on every nonzero input. Write F for two shortcut steps on positive inputs. In order of the four residues, F(4q+r) equals q, 3q+1, 3q+1, or 9q+7. For x=3m+1 this gives F(x)=3g(m)+1, where g(4q+r) equals 3q, q, 9q+5, or 3q+2.

The calculation proves every m from 1 through 274,877,906,944 reaches 0 under g. For B=4^9, the j-th image of Bq+r is an affine function with slope a_j 4^(9-j) and intercept g^j(r). For q>=1 an iterate with slope at most B and endpoint below B+r at q=1 drops below the seed for every q. A residue also needs no further work if a smaller residue has the same ninth-step slope and intercept. It merges with a strictly smaller start in the same block.

Exactly 8,320 of the 262,144 residues survive these two tests. For each survivor the program takes exact nine-step jumps until it drops below the original start. It checks unsigned 128-bit overflow before performing the jump. Initial seeds below B are all checked explicitly. Strong induction on the seed proves convergence. The following consecutive runs returned success.

| First m | Last m | Explicit seeds | Nine-step jumps | Longest in jumps |
|---:|---:|---:|---:|---:|
| 1 | 4,294,967,296 | 136,568,703 | 358,900,777 | 24 |
| 4,294,967,297 | 68,719,476,736 | 2,044,723,200 | 5,379,487,120 | 30 |
| 68,719,476,737 | 274,877,906,944 | 6,543,114,240 | 17,214,445,371 | 31 |

The Lean theorem signed_range lifts the finite result to both signs. The independent Python check reconstructs the sieve from original signed steps, tests its affine formulas on 5,000 deterministic 70-bit samples, and checks all original starts of either sign through absolute value 500,000.

## Why the period bound applies beyond the scan

Every nonzero original cycle contains an odd input. Compress its odd steps together with the compulsory following even steps. Immediately after an odd shortcut the result is 1 modulo 3. Even shortcuts preserve that residue, so every vertex of the compressed cycle is 1 modulo 3. Shortcut signs alternate. There are therefore 2t shortcut steps, with t positive vertices forming a cycle of F. If a denotes the number of odd shortcut inputs the original cycle has 2t+a steps.

A cycle avoiding 1 has all its positive vertices at least M=824633720836 by the finite check. Multiplying the local affine inequalities around it yields

    (3M-2)^t 3^a <= (12M)^t <= (3M+1)^t 3^a.

The Lean kernel checks both endpoint power comparisons using short certificates and 97-bit mantissas with outward rounding. They force

    190537/150997 < a/t < 7272273/5763140.

The endpoints have determinant one. Every integer pair between them has t >= 5914137 and a >= 7462810. The theorem long_cycle gives 2t+a >= 19291084 for any such F-return using only the lower bound on its positive vertices. The optional Python script independently derives the Farey endpoints using rational logarithm bounds. The kernel proof uses integer arithmetic throughout.

## Reproduction

Compile and run the descent in ascending order if splitting it into chunks. The pinned project must contain the module OMAStatements.S_oeis_a386885. The four displayed Lean declarations audit to propext, Classical.choice and Quot.sound.

```sh
c++ -O3 -std=c++17 -Wall -Wextra descent.cpp -o descent
./descent 1 274877906944
python3 check.py
python3 period.py 274877906944
lake env lean /path/to/Shadow.lean
```
