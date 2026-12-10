import ClimbVisitor

/-! The remaining smaller-source obligation for the original registered conjecture. -/

namespace ClimbCylinder
open Function TwoRunClock TwoRunClock.Sieve

/-- At these seeds an admissible shortened second climb has intersecting tails. -/
def HasDeletion (n : ℕ) : Prop :=
  ∃ k s d u v i j : ℕ, 0<k ∧ 0<s ∧ 0<u ∧ 0<v ∧ Even d ∧ n=2^k*u-1 ∧
    3^k*u+1=2^(s+d+1)*v ∧ 3^k+1<2^(k+d+1) ∧
    (T^[i]) (3^(s+d)*v-1)=(T^[j]) (3^s*v-1)

theorem deletion_meets {n : ℕ} (hit : HasDeletion n) : CollatzOrbitIntersection.MeetsSmaller n := by
  obtain ⟨k,s,d,u,v,i,j,hk,hs,hu,hv,hd,rfl,shape,gain,meet⟩ := hit
  obtain ⟨hp,lt,unit,atTime⟩ := visitor_of_peak_meeting hk hs hu hv hd shape gain meet
  exact ⟨2^s*v-1,k+1+(s+d)+i,s+j,hp,lt,by omega,by simpa only [upstream_orbit] using atTime⟩

theorem registered_from_remaining
    (remaining : ∀ n, n%4608 ∈ CollatzOrbitIntersection.survivors →
      (∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1) →
      (∀ u r v : ℕ, n=4*u-1 → 0<u → 2≤r → 0<v → 9*u+1=2^(r+1)*v →
        (3^r*v)%4≠1) → ¬HasDeletion n → CollatzOrbitIntersection.MeetsSmaller n) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  apply registered_from_two_exits
  intro n hn first second
  by_cases hit : HasDeletion n
  · exact deletion_meets hit
  · exact remaining n hn first second hit

#print axioms registered_from_remaining
end ClimbCylinder
