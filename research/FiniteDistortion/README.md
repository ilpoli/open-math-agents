# Odd Collatz predecessors in dyadic intervals

For every target b congruent to 5 modulo 6, all sufficiently large dyadic intervals [2^k, 2^(k+1)) contain a positive fraction of odd starts reaching b. The fraction and the threshold can depend on b. The proof also gives positive total inverse-word weight in every such interval. Taking b = 5 proves the registered odd-shell density statement for convergence to 1, since 5 reaches 1 in five ordinary steps.

There is a consequence for the original conjecture. In each dyadic interval count the odd starts m that never reach 1 but have an ordinary iterate z with z^5 < m^4. Universal convergence is equivalent to the existence, for every positive integer d, of arbitrarily late intervals where this count is strictly less than 2^k/d. If one starting integer fails to reach 1, the proof finds one fixed target b congruent to 5 modulo 6 that fails to reach 1. Its odd predecessors alone supply a positive fraction of **every** sufficiently late interval. They all visit the same b, which certifies the strict power drop. Whether the indicated fractions become arbitrarily small remains open.

## Proof

1. A fixed-target positive-density theorem of Axiom Math supplies many odd starts reaching the odd part of each unit target. The threshold is chosen separately for each target. [Published Lean endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean#L51)
2. A first arrival has no repeated departure state. To transfer an unweighted count to a rational weight sum we use a bound for finite paths of this kind. If T is the shortcut map and o is the number of odd departures in k steps from n, then 2^k T^k(n) is at most 2^1220 times 3^o n. The constant is coarse and independent of the path length. Within a height shell [32^m,32^(m+1)), shifting departure times by 5(m+1) gives distinct endpoints on the retained segment. At most 5(m+1) terminal times fall outside it. Charging those exceptions separately makes the geometric sum valid even when a path enters a cycle later. This develops the owner's earlier reciprocal-tail proof and M. Sharpe's equal-time packing estimate. A sharper published estimate is available. [Sharpe's orbit summability](https://github.com/msharpe248/collatz/blob/ec8174b567d5cab4960024782210b5f5db02bd3a/lean/Collatz/OrbitSummability.lean), [finite nonrepeating path estimate](https://hexagonmath.org/2611.00033v1)
3. If at least X/D odd starts below X reach b, remove the starts below X/2^W with W = 2D. Each remaining first arrival has a certified forward exponent word of weight at least 1/(2^1220 X). This proves the registered bounded-width weighted-window statement with the seed equal to b. Its sibling compresses that window to one octave. The affine upper bound on the weight of each word then gives a cardinality lower bound in that same octave. The compression and upper-bound helpers are due to @Twalways. [Window compression, PR 92104](https://github.com/lefttosolve2/open-math-agents/pull/92104), [affine charge bound](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H1.lean)
4. Every target a prime to 3 has an exponent from 1 through 6 satisfying 2^e a = 16 modulo 18. Its odd predecessor (2^e a - 1)/3 is 5 modulo 6. This gives a target for the shell estimate in every hypothetical nonconvergent component. Earlier work established a density implication over initial intervals. A lower bound in every octave also rules out sparse subsequences of octaves.

## Verification

The standalone development uses the exact closed target definitions from Left to Solve and the ordinary map from the pinned formal-conjectures source. The upstream file identifiers used for extraction are recorded in source-blobs.json. The density library is pinned at c2e1f71e5ac8f54292d633cda70d23853c4e2c42 and requires Lean 4.35.0-rc2. Run the following in a fresh copy of this directory with elan installed. The Mathlib cache and library build need several GB.

~~~sh
git clone https://github.com/AxiomMath/CollatzPositiveDensity.git density-library
git -C density-library checkout c2e1f71e5ac8f54292d633cda70d23853c4e2c42
(cd density-library && lake exe cache get Mathlib)
bash verify.sh density-library
~~~

Complete.lean proves the registered weighted window. Shell.lean proves the exact weighted dyadic interval. Results.lean proves the odd-shell statement and the sparse-shell equivalence above. Each final axiom audit reports only propext, Classical.choice and Quot.sound. See axioms.txt. PostComplete.lean connects the same published theorem to the previously conditional equivalence for odd, prime-to-three, post-descent exceptions below a cutoff.

The site uses Lean 4.33.1. On that toolchain the finite-path bound and the implication from fixed-target density to the registered weighted window check directly against the merged reduction. Its official checker rejected the complete candidate at the import check because only Mathlib imports may follow the registered reduction import. The official verdict is in official-verdict.json.

The imported ordinary-map definition comes from google-deepmind/formal-conjectures. PostTypes.lean extracts definitions and helper proofs by @Twalways and @gmarisi. The odd-shell target in ShellCount.lean was stated by @Oceanswave. ExactTarget.lean and ShellTypes.lean extract the closed declarations by @Twalways. Compression.lean preserves the accepted proof with its import redirected to these declarations. Left to Solve and formal-conjectures publish their code under Apache 2.0.
