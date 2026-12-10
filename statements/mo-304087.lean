import Mathlib

/-!
# Sun's symmetric binomial identity

Source: https://mathoverflow.net/questions/304087
Credit: @ilpoli

The generalized binomial coefficients are Mathlib's falling-factorial
coefficients. The index ranges over all natural numbers.
-/

namespace OMA.S_mo_304087

open Finset
open Ring (choose)

theorem main : ∀ {K : Type*} [Field K] [CharZero K] (n : ℕ) (x y z : K), x+y = -1 →
    ∑ k ∈ range (n+1), (-1 : K)^k * choose x k ^ 2 * choose (y+z) (n-k) =
    ∑ k ∈ range (n+1), (-1 : K)^k * choose y k ^ 2 * choose (x+z) (n-k) := by
  sorry

end OMA.S_mo_304087
