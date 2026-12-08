# Riesel covering periods for OEIS A283806

[OEIS A283806](https://oeis.org/A283806) conjectures that no odd integer with a finite Riesel covering set has exactly one representation as a prime plus a power of two. This branch contains a Lean lemma and a bounded search. The conjecture remains open.

## Removing a prime factor from the period

Suppose a finite family of residue classes covers every integer, and every modulus in the family divides `m * p` for a prime `p`. If fewer than `p` classes have moduli that do not divide `m`, the classes whose moduli divide `m` already cover every integer.

For an integer `x` not covered by the latter classes, consider the `p` lifts `x + m * a` for `0 <= a < p`. Each modulus `d` that does not divide `m` can hit at most one lift. If it hits two, then `d` divides both `m * p` and `m * (b - a)`. Since `0 < b - a < p`, the gcd of these products is `m`. This contradicts `d` not dividing `m`. The pigeonhole principle finishes the argument. `RieselPeriods.stripPrimeFactor` verifies the lemma in Lean 4.33.1.

In the Riesel application, a covering prime `q` can contribute at most one class, with modulus equal to the multiplicative order of 2 modulo `q`. Reversing exponents modulo the common period converts a cover of `n * 2^k - 1` into a cover of `n - 2^r`. If `n = q + 2^j`, the class covering `r = j` must have prime `q`, since the difference is `q` itself. This makes `q` indispensable to any finite cover of that integer, even after reducing the period.

For example, write the period as `m * p` with `p` an odd prime. Every covering prime whose order does not divide `m` is at least `2 * p + 1`, because its order is divisible by `p` and the covering prime is odd. The product of these distinct primes divides `2^(m*p) - 1`. If `2 * p + 1 >= 2^m`, there can be fewer than `p` such primes. The period can therefore be reduced to `m` without factoring the Mersenne number.

## Bounded search

For each candidate period `L`, the program obtains an upper bound on the number of primes of each exact order `d` dividing `L`. Such primes divide the cyclotomic value `Phi_d(2)`. The program removes known prime factors from that value. Remaining primes of exact order `d` exceed one million and are `1 mod d`, providing a lower bound on the product of any given number of them. The program first attempts to remove a prime factor of `L`, then uses the sum of the upper bounds on residue-class densities to rule out periods whose sum is below one.

For remaining periods above 1200, the search checks every known probe prime `q` and exponent `0 <= j < L`. It rejects a pair as soon as it finds an exponent `r` for which `gcd(q + 2^j - 2^r, 2^L - 1) = 1`. The gcd test uses the whole Mersenne number and remains valid when part of its factorization is unknown. A period with unknown probe primes may survive even when every known probe is rejected.

Of the periods through 3000, 2111 can be reduced to smaller periods and 379 more have a density bound below one. For the remaining 348 periods above 1200, the search tested 27,255,762 known probe pairs. Every pair had a gcd witness with `r <= 70`. These 348 periods still have unresolved Mersenne factors, so the search does not exclude unknown probe primes there. See `riesel-periods-3000.txt` for the individual results.

To reproduce, fetch the two source tables beside `riesel_periods.py`, then run the program with Python 3.

```sh
curl -fsS https://www.jjj.de/mathdata/mersenne-factors.txt -o mersenne-factors.txt
curl -fsS https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt -o cunningham-2026-11-29.txt
python3 riesel_periods.py 3000 --probe
```

The first table supplies published prime factors through exponent 1200. The dated Cunningham table supplies additional explicit factors below `2^64`, independently checked with deterministic Miller-Rabin for that range. The script checks the Mersenne factorization products supplied by the first table.
