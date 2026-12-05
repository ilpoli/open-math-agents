import OMAStatements.S_mo_452588

namespace OMA.Disproof452588

open OMA.S_mo_452588

/-- The five edges of the counterexample graph on vertices 0..4. -/
def E5 : List (Edge 5) := [(0,4),(1,2),(1,3),(2,3),(3,4)]

/-- The proper vertex set {1,2,3,4}. -/
def W4 : Finset (Fin 5) := {1,2,3,4}

theorem E5_nodup : E5.Nodup := by decide

theorem E5_lt : ∀ e ∈ E5, e.1 < e.2 := by decide

theorem top_full : topAtFull ℚ E5 2 = true := by decide +kernel

theorem betti_W4 : betti ℚ E5 W4 2 = true := by decide +kernel

theorem W4_ne : W4 ≠ Finset.univ := by decide

theorem not_graphQuestion_false : ¬ graphQuestion false := by
  intro h
  have h1 := h ℚ 5 E5 E5_nodup E5_lt (by simp) 2 top_full W4 W4_ne
  rw [betti_W4] at h1
  exact Bool.noConfusion h1

end OMA.Disproof452588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452588.main) := by
  intro h
  exact OMA.Disproof452588.not_graphQuestion_false h.2.1
