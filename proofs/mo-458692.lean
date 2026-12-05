import OMAStatements.S_mo_458692
import Mathlib
open OMA.S_mo_458692 Filter Topology
 theorem OMA.solution : type_of% @OMA.S_mo_458692.main := by
  intro V _ _ l v j k hj hjk he gap hc hm hv
  filter_upwards [(hc (j-1)).eventually_lt (hc j) gap] with t ht
  let w : Fin j → V := fun i => v t i.val
  have eqs : (⨆ i : Fin j, eig (l t) (v t) i) = Submodule.span ℝ (Set.range w) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change l t a = l t i at ha
      have hi := i.isLt
      have h : a < j := by
        by_contra! hn
        have h1 := hm t hn
        have h2 := hm t (show (i : ℕ) ≤ j-1 by omega)
        linarith
      exact Submodule.subset_span ⟨⟨a,h⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (le_iSup (fun i : Fin j => eig (l t) (v t) i) i)
      exact Submodule.subset_span ⟨i,rfl,rfl⟩
  rw [eqs]
  have hw : LinearIndependent ℝ w := (hv t).comp Fin.val Fin.val_injective
  simpa using finrank_span_eq_card hw
