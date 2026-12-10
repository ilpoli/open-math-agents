import AllSurvivors
import Remaining

/-! The exact registered conjecture follows from coverage of the remaining seeds. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection

/-- A binary test on the ninth iterate, with a bound on the candidate visitor's size. -/
def HasShortExit (n : ℕ) : Prop :=
  let y := (T^[9]) n
  ∃ H v t : ℕ, 0<v ∧ y+1=2^(8+H)*v ∧ y+1≤64*n ∧ y%3≠0 ∧
    3^(H+2)*v=262144*t+23913

theorem short_exit_sound {n : ℕ} (h : HasShortExit n) : MeetsSmaller n := by
  obtain ⟨H,v,t,vp,shape,small,unit,align⟩ := h
  obtain ⟨m,pos,lt,gu,hit,_⟩ := short_exit vp rfl shape small unit align
  exact ⟨m,H+35,H+20,pos,lt,gu,by simpa only [upstream_orbit] using hit⟩

theorem registered
    (remaining : ∀ n, n%4608 ∈ survivors →
      (∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1) →
      (∀ u r v : ℕ, n=4*u-1 → 0<u → 2≤r → 0<v → 9*u+1=2^(r+1)*v →
        (3^r*v)%4≠1) → ¬ClimbCylinder.HasDeletion n → ¬HasShortExit n → MeetsSmaller n) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  apply ClimbCylinder.registered_from_remaining
  intro n mem first second deletion
  by_cases hit : HasShortExit n
  · exact short_exit_sound hit
  · exact remaining n mem first second deletion hit

#print axioms registered
end CrestEntry
