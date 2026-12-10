import Endpoint
import CollatzPosDens.Main.EndpointNotThreeDvd

/-! The published endpoint theorem supplies the only density input. -/

namespace FiniteDistortion.Complete
open Finset Function FiniteDistortion.Endpoint
open scoped Classical

theorem positive_endpoint : PositiveDensity := by
  apply of_published_shape collatzDensityDep
    (fun a n => ⌊(3.4881:ℝ)*Real.log ((n:ℝ)/a)⌋₊)
    (fun a n => ReachWithin collatz a n ⌊(10.46:ℝ)*Real.log ((n:ℝ)/a)⌋₊)
  · intro a ha
    have pos : 0 < a := by
      by_contra! h
      exact ha (by simp [show a=0 by omega])
    unfold collatzDensityDep
    positivity
  · intro a ha X
    have input := positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd ha X
    apply input.trans
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1, hn.2.2.2, hn.2.2.1⟩

theorem weighted_parent : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1.H2 := window_of_positive_density positive_endpoint

#print axioms positive_endpoint
#print axioms weighted_parent
end FiniteDistortion.Complete
