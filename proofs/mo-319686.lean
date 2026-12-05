import OMAStatements.S_mo_319686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S _ q hq hdvd hqS
  have h1 : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hqS
  have h2 : q ∣ 1 := (Nat.dvd_add_right h1).1 (by rwa [add_comm] at hdvd)
  exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
