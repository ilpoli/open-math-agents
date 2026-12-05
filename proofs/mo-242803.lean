import OMAStatements.S_mo_242803
import Mathlib

/-!
A finite biproduct of pushout squares is a pushout square: the cocone maps out of `⨁ P` are
assembled componentwise from the component pushouts, and uniqueness is checked on each
inclusion. (The epimorphism hypothesis is not needed.)
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_242803

universe u' v' w'

theorem final : ∀ (C : Type u') [Category.{v'} C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    (J : Type w') [Finite J] (S X Y P : J → C)
    (f : ∀ j, S j ⟶ X j) (g : ∀ j, S j ⟶ Y j)
    (a : ∀ j, X j ⟶ P j) (b : ∀ j, Y j ⟶ P j),
    (∀ j, Epi (f j) ∨ Epi (g j)) →
    (∀ j, IsPushout (f j) (g j) (a j) (b j)) →
    IsPushout (biproduct.map f) (biproduct.map g) (biproduct.map a) (biproduct.map b) := by
  intro C _ _ _ J _ S X Y P f g a b _ hP
  have w : biproduct.map f ≫ biproduct.map a = biproduct.map g ≫ biproduct.map b := by
    apply biproduct.hom_ext'
    intro j
    simp only [biproduct.ι_map_assoc, biproduct.ι_map]
    rw [← Category.assoc, ← Category.assoc, (hP j).w]
  have compat : ∀ (W : C) (h₁ : (⨁ X) ⟶ W) (h₂ : (⨁ Y) ⟶ W),
      biproduct.map f ≫ h₁ = biproduct.map g ≫ h₂ →
      ∀ j, f j ≫ (biproduct.ι X j ≫ h₁) = g j ≫ (biproduct.ι Y j ≫ h₂) := by
    intro W h₁ h₂ h j
    have := congrArg (fun m => biproduct.ι S j ≫ m) h
    simp only [← Category.assoc, biproduct.ι_map] at this
    simpa only [Category.assoc] using this
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) ?_
  refine PushoutCocone.IsColimit.mk w
    (fun s => biproduct.desc fun j => (hP j).desc (biproduct.ι X j ≫ s.inl)
      (biproduct.ι Y j ≫ s.inr) (compat _ _ _ s.condition j)) ?_ ?_ ?_
  · intro s
    apply biproduct.hom_ext'
    intro j
    simp only [biproduct.ι_map_assoc, biproduct.ι_desc, IsPushout.inl_desc]
  · intro s
    apply biproduct.hom_ext'
    intro j
    simp only [biproduct.ι_map_assoc, biproduct.ι_desc, IsPushout.inr_desc]
  · intro s m hm1 hm2
    apply biproduct.hom_ext'
    intro j
    simp only [biproduct.ι_desc]
    apply (hP j).hom_ext
    · rw [IsPushout.inl_desc, ← hm1, ← Category.assoc, ← biproduct.ι_map, Category.assoc]
    · rw [IsPushout.inr_desc, ← hm2, ← Category.assoc, ← biproduct.ι_map, Category.assoc]

end OMA.P_mo_242803

theorem OMA.solution : type_of% @OMA.S_mo_242803.main :=
  OMA.P_mo_242803.final
