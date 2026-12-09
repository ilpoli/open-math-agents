# Collatz maxima from powers of two plus one

Chai Wah Wu conjectured a recurrence for the largest value reached by the ordinary Collatz trajectory starting at `2^n+1`. Its first upward step reaches `3*2^n+4`. For `n ≥ 12`, the recurrence is equivalent to that step giving the global maximum. [OEIS A087970](https://oeis.org/A087970) · [Earlier Lean reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a087970.R1.lean)

The Lean kernel checks this exact maximum for every exponent from 12 to 2,047. An independent, exact GMP calculation checks every exponent from 12 to 32,001. No counterexample was found. The unbounded conjecture remains open.

## A necessary condition at every exponent

Write `n = 2k + u`, where `u` is 0 or 1. The earlier reduction shows that the first phase stays below the proposed maximum and leads to `y = 2^u * 3^k + 1`. Follow the half-step map from y, dividing even inputs by two and taking `(3x+1)/2` at odd inputs. Let a and e count the odd and even inputs along a prefix of t half-steps ending at x. The raw peak immediately following an odd x is `3x+1`.

At a positive even input, the new value plus one is at most two thirds of the old value plus one. At an odd input the ratio is exactly three halves. It follows that

    2^a * 3^e * (x+1) ≤ 3^a * 2^e * (y+1).

Grouping the exponent k in blocks of ten and using `3^17 < 2^27` shows that a raw peak above `3*2^n+4` requires

    a - e > 7 * floor((k-2)/10).

This applies to arbitrarily long prefixes. Lean's `remaining_iff` gives the equivalence between the original root and checking the odd peaks on these prefixes for `k ≥ 1024`. The finite range theorem handles the smaller exponents. A prefix passing the odd-step threshold is a candidate for a peak violation. For instance, 46 tested tails passed the threshold at some time yet respected the maximum. All 46 had `k ≤ 89`.

## Finite checks

`WuWindows.lean` proves that an eight-step jump indexed by the residue modulo 256 has the claimed affine endpoint and stays within the stated bound. Both packed lookup tables are compared to their recursive definitions for every entry inside the kernel. `WuRange.lean` applies this certificate and the earlier first-phase theorem to obtain the exact finite maxima. `WuPrefix.lean` proves the odd-step inequality and the budget. The raw-to-half-step induction adapts the method in [PR 178336](https://github.com/lefttosolve2/open-math-agents/pull/178336). The main declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

The C++ checker uses 16 half-steps per jump. For `x=2^16*q+r`, all inputs in the block have the branch choices of r, so the endpoint is affine in q. Evaluating at q=0 and q=1 supplies its intercept and slope. If the bit lengths allow a skipped raw peak to approach the budget, the checker replays all 16 steps. It separately checks the complete trajectories of every positive seed below 65,536. The greatest value reached in those small trajectories was 593,279,152.

The run for `6 ≤ k ≤ 16000` used 121,829,303 jumps and replayed 138 blocks. The largest observed surplus of odd over even inputs was 1,260, from the tail `2*3^15626+1`. The independent Python check follows every raw step from each of the 990 starts for `6 ≤ k ≤ 500` and follows 48 more tails at larger exponents.

## Reproduction

Use GMP and GMPXX for the C++ scan.

```sh
c++ -O3 -std=c++17 scan.cpp -lgmpxx -lgmp -o scan
./scan 6 16000
python3 check.py
```

For Lean, use the pinned Left to Solve project with the reviewed statement `OMAStatements.S_oeis_a087970` and the merged reduction `OMAReductions.R_oeis_a087970_R1` compiled. Copy the four Lean files to the project root and run the following there.

```sh
lake env lean -o .lake/build/lib/lean/WuWindows.olean WuWindows.lean
lake env lean -o .lake/build/lib/lean/WuRange.olean WuRange.lean
lake env lean -o .lake/build/lib/lean/WuPrefix.olean WuPrefix.lean
lake env lean Remaining.lean
```
