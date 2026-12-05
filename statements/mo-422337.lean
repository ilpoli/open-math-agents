import Mathlib

/-!
# Coefficients in the higher Airy equation

For the source's change of variable `z = (-1)^m * m/(m+1) * y^((m+1)/m)`
and gauge factor `y^(1/m)`, put `n = m+1`. Evaluating the normalized
transformed derivative of order `m` on the monomial `z^x` gives the
polynomial `∏ i < m, (x + (1 - (n-1)*i)/n)`. Indeed the gauge times `z^x`
is a constant times `y^((1+n*x)/m)`. Each successive differentiation in `y`
contributes a factor `(1+n*x)/m - i`, and normalization divides their
product by `(n/m)^m`. A term with `j` derivatives
contributes the falling factorial `x * (x-1) * ... * (x-j+1)`.
Thus its expansion in the falling factorial basis encodes all the requested
coefficients, with the sign from the source's use of `-∂/∂z`.
-/

namespace OMA.S_mo_422337

open scoped BigOperators

def falling (x : ℚ) (j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, (x - (i : ℚ))

/-- Integer recurrence for the normalized falling factorial coefficients.
    `r` is the number of linear factors and `j` the falling factorial degree. -/
def row (n : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | r + 1, 0 => (1 - ((n : ℤ) - 1) * r) * row n r 0
  | r + 1, j + 1 =>
      row n r j + ((n : ℤ) * (j + 1) + 1 - ((n : ℤ) - 1) * r) * row n r (j + 1)

/-- The numerators `C_n^(k)` in the published question. -/
def airyCoefficient (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k - 1) * row n (n - 1) (n - 1 - k)

/-- MathOverflow 422337 asks for a recurrence for every lower-order coefficient. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ x : ℚ,
    (∏ i ∈ Finset.range (n - 1), (x + (1 - ((n : ℚ) - 1) * i) / n)) =
      falling x (n - 1) - ∑ j ∈ Finset.range (n - 1),
        (-1 : ℚ) ^ (n - 1 - j) *
          ((airyCoefficient n (n - 1 - j) : ℚ) / (n : ℚ) ^ (n - 1 - j)) * falling x j := by
  sorry

end OMA.S_mo_422337
