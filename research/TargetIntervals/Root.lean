import Octave
import FormalConjectures.Wikipedia.CollatzConjecture

/-! The interval criterion for the registered ordinary Collatz map. -/
namespace TargetIntervals
open Function TejonasGao

private theorem agrees : collatz = CollatzConjecture.collatzStep := by
  funext x
  simp only [collatz,CollatzConjecture.collatzStep,Nat.even_iff]

/-- A fixed gap bound along arbitrarily late octaves suffices. -/
theorem octave_gap_criterion :
    (∀ n : ℕ, n>0 → ∃ j, CollatzConjecture.collatzStep^[j] n=1) ↔
      ∃ L : ℕ, ∀ N : ℕ, ∃ X ≥ N, ∀ x : ℕ, X<x → x+L≤2*X →
        ∃ i≤L, ∃ j, CollatzConjecture.collatzStep^[j] (x+i)=1 := by
  rw [←agrees]
  constructor
  · intro all
    exact ⟨0,fun N => ⟨N,le_rfl,fun x hx _ => ⟨0,le_rfl,by simpa using all x (by omega)⟩⟩⟩
  · rintro ⟨L,cover⟩
    have unit_good (b : ℕ) (unit : b%3≠0) : Reaches b 1 := by
      obtain ⟨N,windows⟩ := every_octave b L unit
      obtain ⟨X,hX,inside⟩ := cover N
      obtain ⟨x,H,lower,upper,block⟩ := windows X hX
      obtain ⟨i,hi,j,one⟩ := inside x lower upper
      obtain ⟨hit,early⟩ := block i hi
      have bp : 0<b := by omega
      have le : H≤j := by by_contra! h;have := early j h;omega
      refine ⟨j-H,?_⟩
      rw [←hit,←iterate_add_apply,Nat.sub_add_cancel le,one]
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos
      by_cases ev : n%2=0
      · obtain ⟨j,hj⟩ := ih (n/2) (by omega) (by omega)
        exact ⟨j+1,by rw [iterate_succ_apply]; simpa [collatz,ev] using hj⟩
      · obtain ⟨j,hj⟩ := unit_good (3*n+1) (by omega)
        exact ⟨j+1,by rw [iterate_succ_apply]; simpa [collatz,ev] using hj⟩

#print axioms octave_gap_criterion
end TargetIntervals
