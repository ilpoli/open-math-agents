# Short cycles of the Fibonacci-Collatz return map

The [A078466 problem](https://lefttosolve.com/p/oeis-a078466) asks whether every start (1,n), with n positive, reaches (1,1,0) or (1,2,3,5). A pair (a,b) advances to (b,a+b) when its entries have opposite parity, and to (b,|a-b|/2) otherwise. See the [OEIS entry](https://oeis.org/A078466).

At an odd pair encode the state as (b,d), where d = |a-b|/2. For positive odd d and b different from d, write |b-d| = qD with D odd and q a power of two. The next encoded odd-gap state is (B,D), where B = d+(2q-4)D. This transition counts as one compressed return. In desk note 839978 and its nine accompanying source notes, @anywheredoor checked the link to the original recurrence, the even count of q=2 in a closed word, and the classification through four returns. The primitive standard state (5,1) enters the four-term cycle. The exceptional equality b=d enters the three-term cycle.

## Results

* Lean classifies every positive five-return cycle. Its first state satisfies b=5d. At a coprime odd pair this implies b=5 and the next term is 1. The proof covers powers of two of arbitrary size. The modulus 4096 groups large powers together for a necessary determinant test.
* Lean proves that a closed positive word of t returns with h scales of at least four satisfies 2^t <= 9^h. For Q(b,d) = max(b^2,2d^2), twice the next Q is at most Q for a scale-two step and at most 9Q for a higher step. Multiply these inequalities around the cycle.
* A separate exact-integer program exhausts mixed words through ten returns, with zero unresolved branches and no additional primitive cycle. It examines 22,354,357 search nodes at length ten. Lengths six through ten have computational verification only. The classification of arbitrary cycles and convergence of all starts remain open.

## Why the enumeration terminates for the reported lengths

For a fixed sign s of b-d, the inverse step is the matrix with rows (1,4+(s-2)q) and (1,4-2q). A product P for a closed word must have F = det(P-I) = 0. The polynomial F is affine in each scale when the others are fixed, since F = 1-tr(P)+det(P) and each single-step determinant is -sq.

Fix the positions of all scale-two steps. Their count is even by the earlier energy argument. All-low words decrease energy strictly. In an all-high cycle every step has scale four by the energy identity, and the standard ray is the only periodic ray. Indeed the scale-four matrix has rows (1,0) and (1,-4), so the linear form b-5d is multiplied by -4. A negative sign can occur only immediately after a low step.

In a mixed word, set all unassigned scales to zero to get a constant c. The smallest remaining power of two divides c. Assign unknowns in order of increasing exponent, breaking ties by position. When c is zero, the code tries to exclude a box of sufficiently large scales. After dividing F by the product of those scales, the result is affine in each reciprocal. If every corner has the same weak sign, and the all-finite corner has strict sign, the interior and all finite scale choices have strict sign. Any branch this test cannot bound is explicitly counted as unresolved. A final scale is solved by a linear equation. For each algebraic root, the code reconstructs its candidate primitive eigenvector and replays the word with positive odd coordinates and the indicated signs.

## Reproduction

From an existing mathlib project configured for Lean 4.33.1, run the following with the appropriate paths. The verifier checks the registered statement's Git blob and builds all modules in a fresh temporary directory. Result.lean prints the axiom sets of the five-return classification, the raw transition and the frequency inequality.

```sh
python3 /path/to/research/CloitreCollatzCycles/verify.py /path/to/statements/oeis-a078466.lean
python3 /path/to/research/CloitreCollatzCycles/search.py 3 10
```

The root problem and its three currently open reduction leaves ask for stronger results. No target proof or points claim is attached to these computations.
