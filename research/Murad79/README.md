# Coefficient 79 in A058047

Every positive start through 25,321,568,646 reaches 1 in the specified generalized Collatz map. Any cycle avoiding 1 for coefficient 79 has at least 18 multiplication steps. If such a cycle has at most 65,536 multiplications, it must either use three or more distinct stripped divisors or use a stripped divisor above 100,000. These are exhaustive computational results outside Lean.

## Direct descent

A rough integer here has no prime divisor at most 79. From a rough integer x, compute 79x+1 and divide out every prime at most 79. Call the resulting rough integer y and the product removed d. The intermediate steps are exactly those of the original map. Every starting integer at least 2 that is not rough has a smaller immediate successor. We checked strict descent for all 3,151,304,163 rough starts in the range, using 12,648,534,701 accelerated steps. Strong induction gives arrival at 1 for all starts in that range.

The implementation switches from 64-bit arithmetic to GMP before multiplication can overflow. It reports an unresolved start if the iteration cap is reached. The run had no unresolved starts. As a control, the same search recovered the coefficient-11 cycle with minimum 17 and three multiplication steps.

## Bounding a cycle minimum

In a cycle of length L in accelerated steps, write dx' = 79x+1 and let m be the minimum. Multiplying around the cycle gives D = product(79+1/x), where D is the product of the stripped divisors. Thus 79^L < D <= (79+1/m)^L. D is divisible by 2^L and its prime factors are at most 73, since 79 never divides 79x+1. We compute the smallest possible smooth product strictly above 79^L. The largest m allowed by that product bounds the minimum of every cycle of length L. For 1 <= L <= 17 the largest ceiling is 25,321,568,646, attained at L=15. At L=18 the bound rises to 397,191,049,049.

The smooth-product search partitions the allowed primes into two disjoint groups. Every product below the next power-of-two bound has at least one group factor at most the square root of that bound. Both choices of smaller group are searched. Results for lengths 1 through 11 were separately reproduced by direct enumeration of both group lists.

## Two distinct stripped divisors

With minimum above the scan range, a two-divisor cycle has a small divisor d < 79 and a large divisor e > 79. If q of its L multiplications use e then its geometric mean is d^(1-q/L) e^(q/L). The product inequality restricts q/L to an explicit interval. Directed integer bounds on logarithms and exact integer floor sums find every candidate with denominator up to 65,536. Among 365,820 possible pairs we obtain 48 candidate reduced fractions. Reducing the fraction preserves the geometric mean.

For each surviving pair and fraction, a positive lower bound on log(D)-L log(79) gives an upper bound on the minimum by log(1+t) <= t. For a prescribed prefix of divisions, a prospective seed ranges over a residue class E*t+r, and its iterate has the form A*t+B. Appending f in {d,e} imposes the single congruence 79*(A*t+B)+1 = 0 modulo f. Empty classes and classes already strictly below the starting value are discarded. Narrow classes are replayed with exact integer division and roughness checks. The search visits 1,099 classes and checks 1,011 candidate seeds, including repetitions across classes. As a positive control for this procedure, the odd map stripping twos from 5x+1 recovers the cycle through 13, 33 and 83 with division factors 2 and 32.

## Reproduction

Use a C++17 compiler with an unsigned 128-bit integer type, GMP, pkg-config, and Python 3. The scanner uses GMP's unsigned-long interface and requires a 64-bit unsigned long. In the directory containing these sources run the following commands. The Python program uses only the standard library.

```sh
c++ -O3 -std=c++17 descent.cpp $(pkg-config --cflags --libs gmpxx) -o descent
c++ -O3 -std=c++17 nearest_smooth.cpp -o nearest_smooth
./descent 79 2 25321568646
python3 -m venv .venv
.venv/bin/python check_cycles.py --nearest ./nearest_smooth
```

The recorded run split the descent interval into six adjacent ranges. Their summaries follow.

```text
p 79 range 2 267278005 rough 33263166 moves 133530369 big 1864677 longest 445 start 265456843
p 79 range 267278006 1000000000 rough 91190324 moves 366005712 big 6714970 longest 403 start 310022137
p 79 range 1000000001 3367592992 rough 294650465 moves 1182658592 big 26407891 longest 440 start 1336766867
p 79 range 3367592993 10000000000 rough 825410641 moves 3312924344 big 88189006 longest 547 start 7834449277
p 79 range 10000000001 17660784323 rough 953394441 moves 3826502997 big 114666566 longest 490 start 13679484331
p 79 range 17660784324 25321568646 rough 953395126 moves 3826912687 big 123035346 longest 561 start 22337688701
```
