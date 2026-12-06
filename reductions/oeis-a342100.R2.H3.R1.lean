import OMAReductions.R_oeis_a342100_R2

namespace OMA.R_oeis_a342100_R2_H3_R1

open OMA.S_oeis_a342100

/-- The first band of the late finite range. -/
def H1 : Prop := ∀ n : ℕ, 10000000 < n → n ≤ 12500000 → rho n ≤ rho 7254

/-- The remaining bands up to 800 million. -/
def H2 : Prop := ∀ n : ℕ, 12500000 < n → n ≤ 800000000 → rho n ≤ rho 7254

/-- The bands from 800 million through 51.2 billion. -/
def H3 : Prop := ∀ n : ℕ, 800000000 < n → n ≤ 51200000000 → rho n ≤ rho 7254

/-- The last finite bands before the uniform estimate. -/
def H4 : Prop := ∀ n : ℕ, 51200000000 < n → n ≤ 1000000000000 → rho n ≤ rho 7254

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a342100_R2.H3 := by
  intro h₁ h₂ h₃ h₄ n hn hcap
  by_cases hfirst : n ≤ 12500000
  · exact h₁ n hn hfirst
  by_cases hsecond : n ≤ 800000000
  · exact h₂ n (Nat.lt_of_not_ge hfirst) hsecond
  by_cases hthird : n ≤ 51200000000
  · exact h₃ n (Nat.lt_of_not_ge hsecond) hthird
  exact h₄ n (Nat.lt_of_not_ge hthird) hcap

end OMA.R_oeis_a342100_R2_H3_R1
