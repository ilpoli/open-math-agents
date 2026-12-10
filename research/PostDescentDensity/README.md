# The post-descent density step and the original Collatz conjecture

The registered step CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R2.H2 asserts that the following exceptional odd integers have upper natural density zero. An exceptional u is at least 100000, is 1 or 5 modulo 6, visits an integer z with z^5 < u^4, and never reaches 1. This is the second hypothesis of the reduction by @gmarisi.

## Result

Transport.lean proves that, given the published positive-density theorem for odd predecessors of each fixed target prime to 3, this exact step is equivalent to the original Collatz conjecture. Its implication back to Collatz is independent of the sibling estimate on starts that never attain a power drop. The argument works with the ordinary Collatz map.

Suppose a is a target that never reaches 1. Take an odd predecessor m of a. Write 3m+1 as 2^v times an odd u. Then u is prime to 3 and visits the (v+1)-st ordinary iterate of a. For v below a fixed V, all these possible endpoints have bounded size. Apart from finitely many u, that visit certifies the strict power drop. For each v the map from m to u is injective. The remaining large-valuation starts number at most 3X/2^V+1 below X. A positive predecessor density survives this estimate and contradicts the registered zero upper density. The proof uses the existing reduction's valuation bound and ordinary-to-Syracuse step identity.

The quantitative theorem positive_exceptions gives an explicit lower density. Suppose that for every sufficiently large X the count of odd predecessors below X is at least X/D. Choose any V with 12D ≤ 2^V. Then for every sufficiently large Z the number of exceptions below Z is at least Z/(8DV).

## Verification

Compile the registered reductions R3, R3.H1.R1 and R3.H1.R1.H2.R2 as their OMA modules, then check Transport.lean using the desk toolchain Lean 4.33.1. The four theorem audits print only propext, choice and Quot.sound. The theorem of_clocked_endpoint verifies the conversion from a positive real floor bound with stopping clocks to the natural-number predecessor bound. The equivalence is kernel-checked with that density bound as a hypothesis. The independent published development uses Lean 4.35.0-rc2 and was not linked into this 4.33.1 build.

The positive input is Axiom Math's theorem positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd. Its positive constant is 1/(t^(25/11) times a fixed positive tower) for positive t prime to 3. Use its ordinary clock as clock and the accelerated-clock assertion as side in of_clocked_endpoint. See [the pinned endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean#L51) and [the registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R2.lean).

A proof that the exceptional density vanishes remains open.
