# A066861 at a prescribed iteration depth

Let f be the shortcut Collatz map, and let N(X) count positive x at most X for which some k satisfies f^(k-1)(x) = k. The root asks for a(n) ~ n log n, equivalently N(X) ~ X/log X.

## Results checked in Lean

Suppose the same start has hits at clocks k and k+h, with h positive. Then f^h(k) = k+h, which forces k <= 4^h. Indeed, 2^h f^h(k) = b k + c with b odd and 0 <= c <= 3^h - 2^h. Since b differs from 2^h, comparison in the two possible orders gives k <= max(c, h 2^h) <= 4^h. Thus all the hit sets for clocks in [K,K+H] are disjoint whenever 4^H < K.

If all selected clocks are greater than 2 and themselves reach 1 within M steps, hits at clocks separated by at least M are also incompatible. Once the first clock has reached 1 its only subsequent values are 1 and 2. The theorem rapid_count counts disjoint clock blocks using these two facts.

There is also a test using only slices with a prescribed number of odd inputs. On any trajectory the rational value 2^j f^j(x)/3^u, with u the odd count through time j, is nondecreasing. Thus selected slices at increasing clocks k are disjoint whenever their scales k 2^(k-1)/3^u strictly decrease. This is the theorem sliced_count.

The three counting theorems use the catalogue definition of f and T and depend only on the usual three Mathlib axioms. The analytic statements below are separate mathematical deductions from a cited preprint.

## An analytic lower estimate for all cutoffs

Use Theorem 2, Lemma 3.1 and the central local bound (L2) from [A uniform linear lower bound for Collatz predecessor counts, version 3](https://rstation.ai/problems/collatz/papers/10/v3). Theorem 2 uses the preprint's joint mixing estimate (J). No kernel verification of that estimate is claimed here.

For odd k prime to 3, put s=k-1. For an integer u >= 1 with |s-2u| <= C sqrt(u), the paper counts positive odd x with exactly u Syracuse steps ending at k and total valuation s. Each such x satisfies f^s(x)=k and x < k 2^s/3^u. For sufficiently large u there are at least c_C 2^s/(3^u sqrt(u)) such x. This uses the fixed-valuation estimate. Knowing the total predecessor density of k alone would leave the iteration time undetermined.

Write B(K)=K(2/sqrt(3))^K. Given large X choose the integer K with B(K) <= X < B(K+1), so K is comparable to log X. For any odd unit k between K and K+sqrt(K), choose u=ceil(log_3(k 2^(k-1)/X)). Then X/3 < k 2^(k-1)/3^u <= X, u=K/2+O(sqrt(K)), and |k-1-2u|=O(sqrt(u)), uniformly. There are consequently at least c X/K^(3/2) members of A066861 at this one clock.

Taking H=floor(log_4 K)-1 gives order log K odd units in [K,K+H]. Their sets of starts are disjoint by window_count. With the cited analytic input this gives, for all large X,

    N(X) >= c X log(log X)/(log X)^(3/2).

## Recovering the conjectured order along a subsequence

A positive proportion of clocks in a long interval can be chosen to be odd units with fast termination. To see the time restriction explicitly, apply the proof of Proposition 3.3, specifically Remark 3.3', of the same preprint to the fixed odd target 5. Its Syracuse successor is 1, so it is nonperiodic. The proof counts at least cY positive odd starts x <= Y using only depths u=O(log Y) and total valuations s=O(log Y). All reach 1 in O(log Y) shortcut steps.

Discard x < cY/4, then discard x with v2(3x+1)>E. For fixed E the latter class has at most Y/2^E+1 elements, so E can be chosen once to retain at least cY/2-O(1) starts. Map each survivor to k=(3x+1)/2^v2(3x+1). The image consists of odd integers coprime to 3 in [c'Y,2Y] with stopping time O(log Y), and each has at most E preimages. This gives at least c''Y distinct such clocks.

Partition [c'Y,2Y] into consecutive blocks of length floor(sqrt(c'Y)), extending the last block as needed. Some block [K,K+O(sqrt K)] then contains at least c''' sqrt(K) good clocks. Use X=floor(B(K)); the one-clock estimate above still applies since X/B(K) tends to 1. Put H=floor(log_4 K)-1 and M=ceil(C log K) with C adequate for all these clocks. Partition the block into subintervals of H+1 integers, coloring the subintervals periodically with 2+ceil(M/(H+1)) colors. Within a given color two clocks either differ by at most H or by at least M. The number of colors is bounded independently of K. A largest color contains a positive multiple of sqrt(K) good clocks. The Lean theorem rapid_count makes these contributions disjoint. We obtain along unbounded X

    N(X) >= c X/log X.

Equivalently limsup N(X) log(X)/X is strictly positive under the cited analytic input. Neither argument controls the leading constant. The subsequence argument finds dense clock windows by averaging, and gives no such window at every prescribed cutoff.

## Reproduction

From the repository's pinned Lean project run `lake env lean /path/to/ClockSeparation.lean`. The finite check in `check.py` compares the odd inverse-word enumeration against forward shortcut iteration and checks the clock separation on the specified finite boxes.
