import Intervals

namespace TargetIntervals
open Function TejonasGao

def Reaches (a b : ℕ) : Prop := ∃ j, collatz^[j] a=b

private theorem units_stay {n : ℕ} (u : n%3≠0) : ∀ j, (collatz^[j] n)%3≠0 := by
  intro j
  induction j with
  | zero => exact u
  | succ j ih =>
    rw [iterate_succ_apply']
    let v := collatz^[j] n
    change v%3≠0 at ih
    change (collatz v)%3≠0
    unfold collatz
    split <;> omega

/-- Two consecutive starts can reach a common target only if it is a unit modulo 3. -/
theorem consecutive_iff (b : ℕ) :
    (∃ x, Reaches x b ∧ Reaches (x+1) b) ↔ b%3≠0 := by
  constructor
  · rintro ⟨x,⟨j,left⟩,⟨k,right⟩⟩
    by_cases u : x%3≠0
    · exact left ▸ units_stay u j
    · exact right ▸ units_stay (by omega : (x+1)%3≠0) k
  · intro unit
    obtain ⟨x,H,_,run⟩ := simultaneous_first b 1 0 unit
    exact ⟨x,⟨H,by simpa using (run 0 (by decide)).1⟩,⟨H,(run 1 le_rfl).1⟩⟩

private theorem converges_of_tail {n b : ℕ} (hit : Reaches n b) (good : Reaches b 1) :
    Reaches n 1 := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,hj⟩ := good
  exact ⟨j+i,by rw [iterate_add_apply,hi,hj]⟩

/-- Reaching a good seed somewhere in each fixed-width interval would suffice to solve Collatz. -/
theorem bounded_gaps_iff :
    (∀ n, 0<n → Reaches n 1) ↔
      ∃ L N, ∀ x>N, ∃ i≤L, Reaches (x+i) 1 := by
  constructor
  · intro all
    exact ⟨0,0,fun x hx => ⟨0,le_rfl,by simpa using all x hx⟩⟩
  · rintro ⟨L,N,cover⟩
    have unit_good : ∀ b, b%3≠0 → Reaches b 1 := by
      intro b unit
      obtain ⟨x,H,hx,run⟩ := simultaneous_first b L N unit
      obtain ⟨i,hi,t,ht⟩ := cover x hx
      obtain ⟨atB,above⟩ := run i hi
      have bp : 0<b := by omega
      have le : H≤t := by
        by_contra! early
        have := above t early;omega
      refine ⟨t-H,?_⟩
      rw [←atB,←iterate_add_apply,Nat.sub_add_cancel le,ht]
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos
      by_cases even : n%2=0
      · have step : collatz^[1] n=n/2 := by simp [collatz,even]
        exact converges_of_tail ⟨1,step⟩ (ih (n/2) (by omega) (by omega))
      · have step : collatz^[1] n=3*n+1 := by simp [collatz,even]
        exact converges_of_tail ⟨1,step⟩ (unit_good _ (by omega))

#print axioms consecutive_iff
#print axioms bounded_gaps_iff
end TargetIntervals
