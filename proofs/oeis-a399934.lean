import OMAStatements.S_oeis_a399934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a399934.main := by
  intro n _
  unfold OMA.S_oeis_a399934.a
  exact Nat.sub_le _ _
