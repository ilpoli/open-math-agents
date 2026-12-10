# Escape from an octave of odd Collatz states

Let B be an integer greater than one and let B ≤ 3^d. A Syracuse path must leave [B,2B) by odd step 2d+1. For the ordinary Collatz map, an odd start n>1 with n ≤ 3^d either descends below n or reaches an odd value at least 2n within 6d+4 ordinary steps. An upward exit therefore remains possible for a hypothetical never-descending orbit. This is a partial result toward the boundedness branch of the original conjecture.

## Counting and excluding repeats

The only possible divisors for a confined odd step are two and four. The numerator 3x+1 crosses the cut at 4B. Count a winding at every division by four. If two traces start in increasing order, at each date the winding of the larger start lies between the winding of the smaller start and that winding plus one. The sum of the first d winding counts therefore has at most d+1 different values. Equal sums force identical division choices at each date. Endpoints of traces with the same choices agree modulo 3^d, so they coincide inside a band of width at most 3^d. Among d+2 overlapping windows a repeated endpoint is unavoidable.

For a periodic orbit rotate two copies to start at its largest and smallest states. The order of the lifted paths implies that the first copy exceeds the second exactly once per primitive lap. Measure a gap from p to q by q-p when p≤q and by 2q-p when p>q. Under an exact step the new gap, multiplied by the divisor of the first copy, equals three times the old gap plus one only on that single crossing. Hence (2^E-3^L)g=3^(L-1) for the crossing gap g, total halving count E and odd period L. The difference divides both 2^E and 3^L, so it equals one. Reduction modulo eight gives L≤1. A fixed state under an exact confined step is one.

## Scope and verification

The earlier finite Lean search proved a sharp maximum of 43 odd steps confined to the specific band with floor 2^71. This argument covers every floor. It uses no numerical search or logarithmic-form estimate. Independent prior work relates octave confinement to mechanical words, describes first exits using a 2-adic valuation, and bounds the length of mechanical prefixes. The Lean proof here uses ordered pairs and integer divisibility directly. [First-exit and order results](https://rstation.ai/problems/collatz/papers/222), [prior finite-prefix bounds](https://rstation.ai/problems/collatz/papers/84/v1), [Knight on high cycles](https://www.sciencedirect.com/science/article/pii/S0012365X25004200).

Octave.lean imports Mathlib. Ordinary.lean imports it as the module Octave, along with the registered R3.H1.R1.H2.R2 reduction for the ordinary Collatz step and the power-of-two factorization lemma. Compile Octave.lean to Octave.olean and put the directory containing it and the compiled OMA modules on LEAN_PATH. Both files passed Lean 4.33.1. The six axiom audits list only propext, Classical.choice and Quot.sound, or a subset of those axioms.
