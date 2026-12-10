import Transport
import CollatzPosDens.Main.EndpointNotThreeDvd

open scoped Classical
open Finset Function

namespace PostDescent

theorem ordinary_endpoint : EndpointDensity := by
  apply of_clocked_endpoint collatzDensityDep
    (fun a n => ⌊(10.46 : ℝ) * Real.log (n / a)⌋₊)
    (fun a n => ReachWithin collatzAccel (a / 2 ^ padicValNat 2 a) n
      ⌊(3.4881 : ℝ) * Real.log (n / a)⌋₊)
  · intro a ha
    have pos : 0 < a := by
      by_contra! h
      exact ha (by simp [show a=0 by omega])
    unfold collatzDensityDep
    positivity
  · intro a ha X
    apply (positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd ha X).trans
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact hn

theorem collatz_iff_post_descent :
    (∀ n : ℕ, n > 0 → ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
      OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2.H2 := (post_descent_iff ordinary_endpoint).symm

#print axioms collatz_iff_post_descent
end PostDescent
