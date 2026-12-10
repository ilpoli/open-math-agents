# First visits to a prescribed Collatz target by consecutive integers

Fix a positive integer $b$ coprime to 3 and a block length $L+1$. Every sufficiently large interval $(X,2X]$ contains a block of $L+1$ consecutive integers that all first reach $b$ at the same ordinary Collatz step. Every intermediate value on every path is strictly greater than $b$. The threshold can depend on $b$ and $L$. The condition on $b$ is sharp. If 3 divides $b$, every positive predecessor is divisible by 3, so even two consecutive starts cannot both reach it. See `every_octave` in Octave.lean and `consecutive_iff` in GapCriterion.lean.

## Consequence for the original conjecture

Collatz is equivalent to the following coverage condition. There is a fixed $L$ and there are arbitrarily large $X$ for which every block of $L+1$ consecutive integers inside $(X,2X]$ has at least one member reaching 1. If a target $b$ prime to 3 fails to converge, its simultaneous first-visit blocks violate this coverage condition in every sufficiently large octave. Convergence of all targets prime to 3 implies the full conjecture by halving even starts and applying the odd step to odd starts. Root.lean checks `octave_gap_criterion` against the map in the registered statement. The coverage condition remains open.

One way to prove coverage would be descent on whole blocks. For each block starting above 1, find a smaller positive block of the same length such that each of its members meets some orbit from the larger block. One convergent member in the smaller block then gives a convergent member in the larger block. This criterion is equivalent to Collatz for each fixed length. Ordinary.lean proves both this equivalence and a limitation. For any proposed forward deadline $K$, there are arbitrarily large, entirely convergent blocks for which **every** smaller positive block has a member whose orbit misses **all** the larger block's orbits through their first $K$ ordinary steps. The time available to the smaller visitor is unlimited. The proof leaves the choice of which larger member to meet unrestricted. Descent by this method would need dates that depend on the block.

## Proof of the interval result

Start with Omar Javier Said Duran's Lean proof of Garner's conjecture. It gives arbitrarily long runs first reaching 1 in the same number $h$ of ordinary steps with the same number $d$ of halvings. Write $M=3^{h-d}$. Translating all starts by $2^d z$ translates their common endpoint from 1 to $1+Mz$. The last step into 1 is even and supplies the parity needed for odd values of $z$. The `first_lift` lemma proves this identity for each run member. [Said Duran's paper](https://doi.org/10.5281/zenodo.23003526) and [Lean source](https://doi.org/10.5281/zenodo.23003500).

Choose $1+Mz=2^m b$ using the fact that 2 generates the units modulo powers of 3. Large $m$ makes the entire prefix stay above $b$, since a single ordinary step can decrease a value by at most a factor of two. Exactly $m$ halvings then lead to $b$. For the octave result, apply this construction first to a longer run $[V,V+4M]$ reaching $b$. At each dyadic scale $2^e$, choose one target $v$ near each end of that run satisfying $2^ev=1\bmod M$. In order of size the high choice at one scale and the low choice at the next leave enough room for the lifted block to fit entirely in $(X,2X]$. This argument uses no predecessor-density estimate.

## Why a fixed deadline fails

For fixed $L$, Scales.lean gives constants $C,J$, independent of the unit target $m$, such that some block ending at most at $Cm$ reaches $m$ by ordinary time $J$. Choose a power of two $y$ near 1 modulo a high power of 3 with an odd unit ancestor $m$ satisfying $Cm<y$. SmallSource.lean obtains the size saving by extending an inverse odd run. Hence some entire block below $y$ reaches it. Choose the least positive start of any such length block reaching $y$, allowing each member its own time. Positive ternary replay forces every member to use more than the proposed number of shortcut steps before reaching $y$. Any smaller block reaching these prefixes from all of its members would itself reach $y$ from every member, contradicting minimality. Ordinary.lean transfers the deadline to the ordinary map, including the intermediate even state just after a tripling step. [Earlier positive replay proof](https://github.com/ilpoli/open-math-agents/tree/8ed4fd783dc86bb9ea8bccb28f2d39934de60ba8/research/TernaryAncestors).

CostFloor.lean gives a second size constraint. For a block of length $L+1$ and an odd-departure budget $K$, choose $3^r>L+1$ and $y=1+3^{K+r}t$. If the whole block reaches $y$ under the shortcut map within the odd budget, its last member is at least $$L+1$y$. The total visitor times can differ and can be arbitrarily large. Replay puts the members' positive reference ancestors in the same respective classes modulo $3^r$. At least one reference ancestor is at least $L+1$, forcing the stated size factor.

## Reproduction

Use the built formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1, and Said Duran's original ZIP from Zenodo record 23003500. The script checks the ZIP checksum, applies the three local compatibility edits, and compiles the dependencies and all ten new modules into a fresh temporary directory.

```sh
.venv/bin/python verify.py /path/to/formal-conjectures /path/to/said-duran-collatz-lean-1.0.0.zip
```

The prior directory contains the earlier positive replay and power-target modules, their two-run clock dependencies, and Ilakk Manoharan's orbit-intersection sieve. The pinned project and prior source are available at [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), [TwoRunClock](https://github.com/ilpoli/open-math-agents/tree/0db7408d90faba4416a20ef44e45ab755d6e1078/research/TwoRunClock), and [Manoharan's sieve](https://github.com/ilakkmanoharan/open-math-agents/tree/6090887bb610625a82901e3498ab79ace88a5f53/research/collatz-orbit-intersection).
