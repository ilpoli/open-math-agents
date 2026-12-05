import OMAStatements.S_mo_171574
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_171574
private abbrev V := ModuleCat.of ℤ ℤ
private noncomputable def K : Ch ℤ where
  X := fun _ => V
  d := fun i j => if i = 0 ∧ j = -1 then 𝟙 V else 0
  shape := by
    intro i j h
    split_ifs with a
    · obtain ⟨rfl,rfl⟩ := a
      exact False.elim (h (by decide))
    · rfl
  d_comp_d' := by intro i j k _ _; split_ifs <;> simp_all

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171574.main) := by
  intro h
  obtain ⟨Z,e,m,he,hm,em⟩ := (h ℤ).1 (0 : K ⟶ K)
  have s := he.1.paste_horiz hm.1
  have ez : e.f 0 ≫ m.f 0 = 0 := congrArg (fun f : K ⟶ K => f.f 0) em
  have hd : K.d 0 (-1) = 0 := s.hom_ext (by simp) (by simp [ez])
  have hh : (𝟙 V : V ⟶ V) = 0 := hd
  have := congrArg (fun f : V ⟶ V => f (1 : ℤ)) hh
  norm_num at this
