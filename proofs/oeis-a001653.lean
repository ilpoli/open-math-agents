import OMAStatements.S_oeis_a001653

open OMA.S_oeis_a001653

-- Descent: for 1 < x < y a solution, (6x - y, x) is a smaller solution; strong induction on x.toNat.
theorem OMA.solution : type_of% @OMA.S_oeis_a001653.main := by
  intro x y hx hxy
  constructor
  · intro h
    induction' hN : x.toNat using Nat.strongRecOn with N ih generalizing x y
    obtain rfl | _ := (by omega : x = 1 ∨ 1 < x)
    · exact ⟨0, rfl, by show y = 5; nlinarith⟩
    have : 5 * x < y := by nlinarith
    obtain ⟨j, _, rfl⟩ := ih _ (by omega) (6 * x - y) x (by nlinarith) (by omega) (by linarith) rfl
    exact ⟨j + 1, rfl, by rw [a]; linarith⟩
  · rintro ⟨n, rfl, rfl⟩
    clear hx hxy
    induction n <;> simp_all [a]; linarith
