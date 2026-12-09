# Fractional Collatz descent and periodic orbits

For each real x, use x/2 when its fractional part is below 1/2 and (3x+1)/2 otherwise. The question asks whether every orbit converges to zero or eventually follows a specified cycle of 29 integer parts. [Original paper](https://arxiv.org/abs/2006.11634) and [registered problem](https://lefttosolve.com/p/arxiv-2006.11634).

## Results

* Every real seed in [-113000,113000) enters [-5,5) after at most 103809 updates. This is a conservative sum of upper bounds from an outward-rounded interval computation. The merged reduction by @thehalvo verifies the required outcomes inside [-5,5). An earlier exact interval computation reached [-10000,10000). [Central basin proof](https://github.com/lefttosolve2/open-math-agents/pull/146458)
* Any periodic counterexample has least period at least 1054. The new interval result confines its entire orbit to magnitudes of at least 113000. Periods.lean proves the period bound under exactly that magnitude hypothesis. It reuses the previously published multiplication of the signed one-step inequalities and brackets the ratio of period to upper-step count between the Farey neighbors 569/359 and 485/306.
* No periodic counterexample has both least period at most 10000 and reduced denominator at most 20000000. An independent exact residue-graph search used the weaker magnitude threshold 40000, examined 481 possible period/count pairs, and obtained 3394 possible denominators. None of their residue cycles had a qualifying word. The 29-step orbit of 7494339892/407730749 exercises the exact rational reconstruction as a positive control.
* Lean proves a uniform descent estimate. Fix any positive integer l and any real x. Consider the 2^(5l) seeds x+j/2 for 0 <= j < 2^(5l). If all have magnitude at least 3^(5l), at most a fraction (3125/3456)^l can fail to lose at least one unit of magnitude at step 5l. The hypotheses allow either sign. This estimate leaves open the possibility of an individual exceptional seed.

## How the checks work

Words.lean proves that every length-n branch word is realized exactly once among 2^n successive half-integer translations of any real seed. An offset of 2^(n-1) leaves the first n branch decisions unchanged and flips the next one (for n >= 1). The induction pairs half-integer neighbors at n=0. Descent.lean assigns weight 3 to upper decisions and 2 to lower decisions. The sum of the product weights in a length-n block is 5^n. Each word with at least 3l upper branches out of 5l has weight at least 108^l. The affine upper bound for the orbit gives a unit of descent when there are at most 3l upper branches and the initial magnitude satisfies the stated bound.

The interval computation keeps a sorted union of half-open intervals on a grid with spacing 2^(-32). Each interval is split at every multiple of 1/2. For each affine branch the program rounds the left endpoint down and the excluded right endpoint up, then merges the images and removes the certified inner interval. This encloses every surviving real orbit, including orbits of grid endpoints. Zero surviving intervals certifies the whole shell. GMP integers allow excursions of arbitrary size. The final range uses 43 shells.

For a p-step cycle with h upper branches outside (-B,B), multiplying the stepwise inequalities gives (3B-1)^h <= 2^p B^h <= (3B+1)^h. The affine return equation requires its reduced denominator d to divide 2^p-3^h. For each admissible pair, denominators.cpp enumerates every divisor up to the supplied limit by extracting the prime factors up to that limit with a primorial gcd. A periodic seed of reduced denominator d has the same denominator throughout its orbit: powers of two introduced by a halving could never disappear, and d is prime to six for a nonzero cycle. On the numerators modulo d, the branch is determined by the residue. The next residue divides r or 3r by 2 modulo d. A real periodic point cannot traverse a shorter residue cycle multiple times before its first return, since the affine return map of the residue word is strictly increasing. This makes the finite residue graphs sufficient. The denominator-one case includes the zero orbit.

## Reproduction

Run verify.py from a configured Lean 4.33.1 mathlib project. It checks the statement blob, builds the three modules in a fresh directory, and checks their printed axiom sets. Run the two searches with GMP and a C++20 compiler. The commands below assume this directory is the current directory for the C++ builds. With Homebrew, add compiler and linker search paths from pkg-config for gmpxx if needed.

```sh
python3 /path/to/verify.py /path/to/statements/arxiv-2006.11634.lean
c++ -O3 -std=c++20 intervals.cpp -lgmpxx -lgmp -o intervals
c++ -O3 -std=c++20 denominators.cpp -lgmpxx -lgmp -o denominators
python3 cover.py ./intervals
./denominators 40000 10000 20000000
```

The interval and residue enumerations run outside Lean. The parity-word, descent-count and conditional period theorems use only propext, Classical.choice and Quot.sound. Neither computation settles the unrestricted conjecture.
