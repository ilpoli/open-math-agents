import OMAStatements.S_mo_290603
import Mathlib

open OMA.S_mo_290603 

theorem OMA.solution : type_of% @OMA.S_mo_290603.main := by
  rw [card_derangements_eq_numDerangements]; decide
