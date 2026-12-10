import SecondExit
import FormalConjectures.Wikipedia.CollatzConjecture

/-! Transport the remaining orbit-intersection hypothesis to the registered ordinary Collatz map. -/

namespace TwoRunClock.Sieve
open Function CollatzConjecture

theorem ordinary_agrees (t n : ℕ) :
    CollatzOrbitIntersection.ordinaryOrbit t n = (collatzStep^[t]) n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CollatzOrbitIntersection.ordinaryOrbit,ih,iterate_succ_apply']
    simp [CollatzOrbitIntersection.ordinary,collatzStep,Nat.even_iff]

theorem registered_from_remaining
    (remaining : ∀ n, n%4608 ∈ CollatzOrbitIntersection.survivors →
      (∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1) →
      CollatzOrbitIntersection.MeetsSmaller n) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  intro n hn
  obtain ⟨t,ht⟩ := convergence_from_remaining remaining n hn
  exact ⟨t,(ordinary_agrees t n).symm.trans ht⟩

/-- The outstanding hypothesis omits both certified families. -/
theorem registered_from_two_exits
    (remaining : ∀ n, n%4608 ∈ CollatzOrbitIntersection.survivors →
      (∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1) →
      (∀ u r v : ℕ, n=4*u-1 → 0<u → 2≤r → 0<v → 9*u+1=2^(r+1)*v →
        (3^r*v)%4≠1) →
      CollatzOrbitIntersection.MeetsSmaller n) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  apply registered_from_remaining
  intro n hn first
  apply Classical.byContradiction
  intro no
  apply no
  apply remaining n hn first
  intro u r v en hu hr hv shape good
  obtain ⟨b,hb,lt,unit,_,hit⟩ := second_exit hu hr hv shape good
  apply no
  rw [en]
  exact ⟨b,3+r+2,r,hb,lt,by omega,by simpa only [upstream_orbit] using hit.symm⟩

#print axioms registered_from_two_exits
#print axioms registered_from_remaining
end TwoRunClock.Sieve
