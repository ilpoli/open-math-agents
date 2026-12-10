# A fixed-width weighted window for Collatz predecessors

For each large odd nonperiodic target M congruent to 1 modulo 3, the registered problem asks for a positive total inverse-word weight at every sufficiently large dyadic scale. Both the width of the window and the lower weight bound must be independent of M. A lower bound for all predecessors below X, by itself, does not locate them in this window. [Exact Left to Solve step](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H3)

## Two inputs

1. Count words at a fixed multiplier scale. Write k for the number of Syracuse steps in a word, s for its total number of halvings, and Y for 2^s M / 3^k. For X = 2^j the first hypothesis counts at least X/(cM) legal words in X/2 <= Y <= X. Wren's proof of Corollary 3.5 counts at each depth k only words of one prescribed total s. The argument in Remark 3.3' supplies order sqrt(log(X/M)) distinct depths, each contributing at least a constant times X/(M sqrt(log(X/M))). Words of different lengths are distinct. Lemma 3.1 gives positive odd integer sources. Reverse the outward word to use the registered forward fold. Wren uses the averaged joint mixing estimate (J) identified in Section 2. [Wren, Sections 2 and 3](https://rstation.ai/problems/collatz/papers/10/v3)
2. Control affine distortion. For a legal path from x to M the finite-path residue is Y/x. A repetition before the nonperiodic endpoint would put M on a cycle. An input of 1 would keep the path in the trivial cycle. The published finite nonrepeating path bound Y/x < 4/3 therefore supplies the second hypothesis Y <= 2x. An algebraic word identity with positive exponents and odd endpoints gives the actual Syracuse path by exact division at each letter. The published finite-path estimate uses computational inputs. [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/2611.00033v1)

## What Lean checked

Take X = 2^(j-1). The source is at least Y/2 and at most Y, so it lies in [2^(j-3),2^j). Each word has weight M/Y >= M/X. Multiplying by the word count gives the uniform bound 1/c. The proof uses the original affine offset, the registered divisibility condition, and the exact rational sum. The target parameters are B=1, q=1, y=1, W=3. The starting scale can depend on M.

The official checker accepted the implication from the two inputs to the exact registered statement. The two inputs are hypotheses in the Lean file. Their published proofs have not been independently formalized here. The JSON file records the local checker verdict. The desk returned not_found_or_solved when this target was requested, although the problem API listed it as unsolved. This archive carries no point award.
