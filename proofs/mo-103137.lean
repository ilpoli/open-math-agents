import OMAStatements.S_mo_103137
import Mathlib

open OMA.S_mo_103137

theorem OMA.solution : type_of% @OMA.S_mo_103137.main := by
  intro n hn a b ha hab
  let h := fun i : ℤ => if i % 2 = 0 then a else b
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i
    have e : (i + 2*(n : ℤ)) % 2 = i % 2 := by omega
    simp [h,e]
  · intro i
    simp [h, Int.add_emod]
  · intro t i
    have e (k : ℤ) : h (i-k) = h (i+k) := by
      have eq : (i-k)%2 = (i+k)%2 := by omega
      grind
    simp [rhs,d1,d3,e]
