import Cylinders
import Lift
import Reference
import Root

/-! Two independent clock bounds and a conditional reduction to the registered Collatz conjecture. -/

namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Sieve TwoRunClock.Replay CollatzOrbitIntersection

/-- An arbitrary lower bound on the number of odd steps for direct ancestors
coexists with an actual direct ancestor and with an independently delayed meeting. -/
theorem arbitrary_cost {r : ℕ} (mem : r∈survivors) (K H low : ℕ) :
    ∃ n : ℕ, low < n ∧ n%4608=r ∧ Delayed H n ∧
      (∀ m < n, m%3≠0 → ∀ j, orbit j m=n → K < odds j m) ∧
      ∃ m J : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧ J≤12*(K+19)+2 ∧ orbit J m=n := by
  let f := r%9
  have fm : f∈phases := phases_of_survivor mem
  obtain ⟨fp,fu⟩ := phase_unit fm
  obtain ⟨p,a,J,po,_,bound,visits⟩ := refinable (K+19) f fu
  let D := 3^K
  obtain ⟨n,high,rem,⟨t,nt⟩,delay⟩ :=
    delayed_on mem H low (D*p) (D*a) (((by decide : Odd (3:ℕ)).pow).mul po)
  have shape : n=3^(K+19)*(p*t+a)+f := by
    rw [nt]; dsimp only [D,R,f]; rw [pow_add]; ring
  obtain ⟨m,mp,less,mu,hit⟩ := visits t
  refine ⟨n,high,rem,delay,?_,m,J,mp,shape ▸ less,mu,bound,?_⟩
  · intro b lt unit j visit
    let u := 3^18*(p*t+a)
    have eq : n=f+3^(K+1)*u := by
      rw [shape]; dsimp only [u]; rw [show K+19=K+1+18 by omega,pow_add (3:ℕ) (K+1) 18]; ring
    rw [eq] at lt visit
    exact odd_floor fp (reference_minimum fm) K u b j unit lt (by simpa only [upstream_orbit] using visit)
  · simpa only [upstream_orbit,shape] using hit

/-- The four explicit pure ternary classes can be removed from the remaining
hypothesis for the registered Collatz conjecture. -/
theorem registered
    (remaining : ∀ n, n%4608 ∈ survivors →
      (∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1) →
      (∀ u r v : ℕ, n=4*u-1 → 0<u → 2≤r → 0<v → 9*u+1=2^(r+1)*v →
        (3^r*v)%4≠1) → ¬ClimbCylinder.HasDeletion n → ¬CrestEntry.HasShortExit n →
      (∀ f∈phases, ∀ q : ℕ, n≠(direct f).modulus*q+(direct f).residue) → MeetsSmaller n) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  apply CrestEntry.registered
  intro n mem first second deletion short
  by_cases outside : ∀ f∈phases, ∀ q : ℕ, n≠(direct f).modulus*q+(direct f).residue
  · exact remaining n mem first second deletion short outside
  push Not at outside
  obtain ⟨f,hm,q,rfl⟩ := outside
  obtain ⟨m,mp,lt,unit,hit⟩ := (direct_exact hm q).1
  exact ⟨m,0,_,mp,lt,unit,hit.symm⟩

#print axioms arbitrary_cost
#print axioms registered
end TernaryAncestors
