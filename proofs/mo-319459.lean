import OMAStatements.S_mo_319459
import Mathlib
open CategoryTheory Opposite
universe u v w

private def dualSets : (Type w)ᵒᵖ ⥤ Type w where
  obj X := Set X.unop
  map f := TypeCat.ofHom (fun s => f.unop ⁻¹' s)

private instance : dualSets.{w}.Faithful where
  map_injective := by
    intro X Y f g h
    apply Quiver.Hom.unop_inj
    ext x
    have he := ConcreteCategory.congr_hom h ({f.unop x} : Set X.unop)
    have hmem : x ∈ g.unop ⁻¹' ({f.unop x} : Set X.unop) := by
      have hx : x ∈ f.unop ⁻¹' ({f.unop x} : Set X.unop) := by
        exact Set.mem_singleton _
      change f.unop ⁻¹' ({f.unop x} : Set X.unop) = g.unop ⁻¹' ({f.unop x} : Set X.unop) at he
      rw [he] at hx
      exact hx
    exact (Set.mem_singleton_iff.mp hmem).symm

theorem OMA.solution : type_of% @OMA.S_mo_319459.main := by
  intro C _
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F.op ⋙ dualSets, inferInstance⟩
  · rintro ⟨G, hG⟩
    exact ⟨G.rightOp ⋙ dualSets, inferInstance⟩
