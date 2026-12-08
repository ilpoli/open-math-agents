import Mathlib

/-!
# Polynomials of finite odd Collatz trajectories

Source: https://oeis.org/A271082

At an odd step with d divisions by two, replace 3 by X and
update the rational expression (X*y+1)/2^d. Keep the numerator
and denominator separately. Subtract the final denominator to
encode arrival at 1. The degrees and factor X-3 follow for every
finite trajectory that reaches 1.
-/

namespace OMA.S_oeis_a271082

open Polynomial

def Arrives : ℕ → List ℕ → Prop
  | x, [] => x = 1
  | x, d :: ds =>
    1 < x ∧ Odd x ∧ 0 < d ∧ 2 ^ d ∣ 3 * x + 1 ∧
    Odd ((3 * x + 1) / 2 ^ d) ∧ Arrives ((3 * x + 1) / 2 ^ d) ds

noncomputable def rowPolynomial (x : ℕ) (ds : List ℕ) : Polynomial ℤ :=
  let state := ds.foldl
    (fun s d => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d)) (C (x : ℤ), (1 : ℤ))
  state.1 - C state.2

theorem main :
    (∀ (x : ℕ) (ds : List ℕ),
      rowPolynomial x ds =
        C (x : ℤ) * X ^ ds.length +
          (∑ j ∈ Finset.range ds.length,
            C ((2 : ℤ) ^ (ds.take j).sum) * X ^ (ds.length - 1 - j)) -
          C ((2 : ℤ) ^ ds.sum)) ∧
    (∀ (x : ℕ) (ds : List ℕ), ds ≠ [] → Arrives x ds →
      (rowPolynomial x ds).eval 3 = 0 ∧
      (rowPolynomial x ds).natDegree = ds.length ∧
      (rowPolynomial x ds).leadingCoeff = (x : ℤ)) ∧
    rowPolynomial 1 [2] = X - C 3 ∧
    rowPolynomial 17 [2, 3, 4] = C 17 * X ^ 3 + X ^ 2 + C 4 * X - C 480 := by
  sorry

end OMA.S_oeis_a271082
