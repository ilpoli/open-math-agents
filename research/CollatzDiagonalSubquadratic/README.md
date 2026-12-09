# A subquadratic bound for OEIS A066861

For every positive integer c, all sufficiently large n satisfy

    c * a(n)^125 <= n^219.

Thus a(n) = o(n^(219/125)), where 219/125 = 1.752. The stated conjecture a(n) ~ n log n remains open. The proof uses the shortcut Collatz map and needs no assumption about termination.

## Inverse paths

Work backward from a positive target y coprime to three. Every y has even predecessor 2y. If y is 2 modulo 3, it also has odd predecessor (2y-1)/3. A reverse path of length k with at least s odd moves has source at most 2^k y / 3^s. Sources at equal depth on different branches are distinct because forward iteration is deterministic.

The certificate computes lower bounds for the path counts by target residue modulo 243. At an odd inverse step it takes the minimum over the three possible residues of the predecessor. Each row is checked on every target residue modulo 729. The checks use Lean's kernel. Python generates the proposed integer tables and is unnecessary for verification.

At depth 25, every target coprime to three has at least 250 distinct sources coprime to three with at least six odd moves. At depth 40 the corresponding count is at least 14,168 with at least ten odd moves. Each source in the second count is at most 18,620,326 times the target.

## The diagonal condition

Put d = ceiling(log base 14168 of n). After d blocks there are at least n sources at depth 40d. Choose target 40d+1 when this is coprime to three. Otherwise choose 80d+4 and take one additional forward halving step to 40d+2. Both choices give genuine A066861 terms. In particular

    a(n) <= (80d+4) * 18620326^d.

The comparison 2 * 18620326^125 <= 14168^219 absorbs the logarithmic factor and proves the stated little-o bound. The proof of the exact natural-number formulation appears in Subquadratic.lean.

## Reproduction and sources

Compile the modules in order with Lean 4.33.1 and the Left to Solve formal-conjectures Mathlib dependency. Add this directory to LEAN_PATH. Compile OMAStatements/S_oeis_a066861, PrunedPaths, PackedCounts, UniformBounds, DiagonalQuantiles, then Subquadratic, writing an olean alongside each source file. The formal statement is reproduced from the upstream project with its original credit. The mathematical dependency chain uses only its definitions.

The method uses the pruned inverse trees studied by David Applegate and Jeffrey Lagarias and extends the four-step construction previously recorded on the A066861 desk.

- [Applegate and Lagarias, The Distribution of 3x+1 Trees](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf)
- [OEIS A066861](https://oeis.org/A066861)
- [Left to Solve task and earlier four-step proof](https://lefttosolve.com/p/oeis-a066861)
