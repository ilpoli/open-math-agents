import Mathlib

/-!
# A trace bound for products of transfer matrices

The comparison roots are those of the companion matrix for the reference
parameters a and b. The error radius involves only scalar data. It vanishes
when every factor has the reference parameters, including at a repeated root.

Source: https://mathoverflow.net/questions/360289
Credit: @ilpoli
-/

namespace OMA.S_mo_360289

/-- The matrix `A_i = [[lam + alpha, -beta], [1, 0]]` from the question. -/
def Amat (lam : ℂ) (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam + (α : ℂ), -(β : ℂ); 1, 0]

theorem main : ∀ (z : ℂ), z.re ≤ 0 → 0 ≤ z.im →
    ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2) →
    ∀ (a b : ℝ) (r s : ℂ), r + s = z + a → r * s = b →
    let B := max (‖z + a‖ + |b|) 1
    ‖((l.map (fun p => Amat z p.1 p.2)).prod).trace - (r^l.length + s^l.length)‖ ≤
      2 * ((l.map (fun p => B + (|p.1-a| + |p.2-b|))).prod - B^l.length) := by
  sorry

end OMA.S_mo_360289
