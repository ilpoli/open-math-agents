# A uniform tail bound for Collatz reciprocal sums

For every finite nonrepeating shortcut Collatz path and every integer K ≥ 0, the sum of the reciprocals of its inputs at least 32^K is at most

    (23040 / 13) * (243 / 256)^K.

This estimate includes even and odd inputs. It holds uniformly in the initial value and the length of the path. The shortcut takes an even integer to half its value and an odd integer x to (3x+1)/2. The theorem concerns the portion of the path before a repeat. It applies to every prefix ending at the first arrival at 1.

## Proof

Over the 2^j starting residues, the sum of 2 raised to the count of odd steps in the next j iterations is exactly 3^j. Lifting a start by 2^j interchanges the parity of the j-th image and leaves the earlier parities fixed. This proves the moment identity by induction.

Take j = 5k. Starting below 32^k, a path taking at most 3k odd steps ends below 2 times 27^k. In a nonrepeating path these images are distinct whenever they are still on the observed path. The remaining starts each contribute at least 8^k to the moment. At most 5k states lie too close to the end of the observation to use this argument. Summing the resulting bounds over geometric intervals gives the stated tail estimate.

The proof uses the classical parity-vector approach also used in Korec-type descent estimates. PR 195953, which credits @Twalways, contains a four-fifths descent argument for the central Collatz problem. Nikzad, Frinkle and Bagherzadeh give substantially sharper bounds on full odd reciprocal sums and residues. [Earlier Lean descent proof](https://github.com/lefttosolve2/open-math-agents/pull/195953) and [reciprocal-sum preprint](https://hexagonmath.org/2611.00033v1).

## Application to A304174

Write B(K) for the bound above. For an orbit prefix whose inputs all exceed or equal 32^K, its inverse residue is at least 1−B(K)/3. The file ResidueComparison.lean proves the inequality using the registered ordinary Collatz operation and its halving counts. First arrival from 993 takes 61 halvings and 32 tripling steps. From 891793 it takes 93 halvings and 46 tripling steps. At K=295 the bound still permits a high prefix to erase the gap between these two residues. At K=296 the bound is smaller than that gap, and the cutoff 32^296 has 446 decimal digits. Other terminating suffixes would also need control to establish the conjecture. [Registered problem](https://lefttosolve.com/p/oeis-a304174)

## Verification

With the project's Lean 4.33.1 formal-conjectures checkout and its installed Mathlib dependencies, set research_dir to the absolute path of this directory and run the following in the formal-conjectures checkout.

```sh
export LEAN_PATH="$research_dir:$(lake env printenv LEAN_PATH)"
for m in OMAStatements/S_oeis_a304174 OrbitBlocks OrbitSparsity OrbitReciprocals UniformTail ResidueCutoff ResidueComparison
do
  lean -R "$research_dir" -o "$research_dir/$m.olean" "$research_dir/$m.lean" || exit 1
done
```

The statement copy contains the upstream conjecture declaration. The printed axiom audits for the proved results contain only standard Lean axioms.
