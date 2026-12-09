# A401314 and the ordinary Collatz conjecture

For a nonnegative integer or half-integer input, write y for twice its value. The encoded A401314 orbit from y reaches 2 exactly when the ordinary Collatz orbit from 3y+2 reaches 1. In particular, for a positive odd integer n, the original A401314 orbit from n and the ordinary Collatz orbit from n terminate together.

Every dyadic progression of integer inputs is sufficient. For fixed k and r, A401314 terminates at every integer of the form 2^k j+r if and only if all positive integers reach 1 under ordinary Collatz iteration. Each of the five remaining hypotheses in the three registered A401314 reductions is therefore equivalent to ordinary Collatz convergence.

## Proof

Accelerating the encoded A401314 iteration by one or two steps gives the Vaillant-Delarue map f from OEIS A324245. Under the affine change of coordinates h(y)=3y+2, one f step takes two or three ordinary Collatz steps. The only possible h value in the terminal ordinary cycle is 2. In the encoded terminal cycle, one further f step takes 2 to 0. These facts give the pointwise equivalence in Cerda.lean.

CerdaProgressions.lean proves the dyadic sufficiency result directly. Following a fixed number of parities turns the required class into a progression modulo a power of three. Growing an odd integer x to 4x+1 preserves its eventual Collatz basin. Iterating this transformation attains every residue modulo every power of three and permits arbitrarily large representatives. This is the dyadic case of the arithmetic-progression sufficiency result of Kenneth Monks. [Monks, The sufficiency of arithmetic progressions for the 3x+1 conjecture](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)

The published computational verification of ordinary Collatz for inputs below 2^71 implies A401314 convergence for all integer inputs from 0 through 787061080478274202282 inclusive, and for all positive odd inputs below 2^71. Lean verifies the transfer theorem with the external finite calculation as an explicit premise. [Barina, Improved verification limit for the convergence of the Collatz conjecture](https://doi.org/10.1007/s11227-025-07337-0)

## Verification

Run `bash check.sh /absolute/path/to/formal-conjectures` with the Left to Solve formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1, and its built dependencies. The statement and reduction files are included for reproducibility. The final module prints the axioms of the comparison theorems. All use only propext, Classical.choice and Quot.sound.

The A401314 dynamics are due to Miguel Cerdá Bennassar. The first-return formulas on odd integers appear in his manuscript. The modified Collatz maps were studied earlier by Vaillant and Delarue. The comparison uses the registered statements and reductions by their credited contributors. [Cerdá](https://doi.org/10.5281/zenodo.23490957), [OEIS A324245](https://oeis.org/A324245), [OEIS A401314](https://oeis.org/A401314)
