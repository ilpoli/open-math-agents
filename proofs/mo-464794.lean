import OMAStatements.S_mo_464794
import Mathlib
namespace OMA
open S_mo_464794
private abbrev I := (X : Type) × X
private abbrev C : Base I where
  size := fun _ _ => 1
  rel := Eq
  ident := fun _ => 0
  comp := fun _ _ => 0
  leftId := fun _ => Subsingleton.elim _ _
  rightId := fun _ => Subsingleton.elim _ _
  assoc := by intros; rfl
  refl := Eq.refl
  trans := Eq.trans
private def tr (F : Psh C) (a b : I) := F.act (a := a) (b := b) 0
private theorem chain (F : Psh C) (a b c : I) (x : Fin (F.size c)) : tr F a b (tr F b c x) = tr F a c x := (F.compLaw (a := a) (b := b) (c := c) 0 0 x).symm
private theorem selfTr (F : Psh C) (a : I) (x : Fin (F.size a)) : tr F a a x = x := F.unitLaw a x
private def o : I := ⟨Nat,0⟩
private def ev (F G : Psh C) : Wedge F G (Fin (F.size o) → Fin (G.size o)) :=
  ⟨fun a h x => tr G a o (h (tr F o a x)), by
    intro a b f h x
    have e : f = 0 := Subsingleton.elim _ _
    subst f
    change tr G a o (h (tr F o a (tr F a b x))) = tr G a b (tr G b o (h (tr F o b x)))
    simp only [chain]⟩
end OMA
open OMA OMA.S_mo_464794
theorem OMA.solution : type_of% @OMA.S_mo_464794.main := by
  refine ⟨I,C,?_,?_⟩
  · intro F G
    refine ⟨_,inferInstance,∀ a, F.flag a → G.flag a,ev F G,?_,?_⟩
    · intro T w
      refine ⟨w.val o,?_,?_⟩
      · intro a t x
        change tr G a o (w.val o t (tr F o a x)) = w.val a t x
        refine (w.property a o 0 t (tr F o a x)).symm.trans ?_
        change w.val a t (tr F a o (tr F o a x)) = _
        rw [chain,selfTr]
      · intro k hk
        funext t x
        have h := hk o t x
        simpa only [ev,selfTr] using h
    · intro q
      constructor
      · exact fun h a hq => h hq a
      · exact fun h hq a => h a hq
  · intro B D m
    let F : Psh C := { size := fun _ => 1, flag := fun a => ¬ ∃ g : Psh D, a = ⟨Psh D,g⟩ ∧ (m g).flag a, act := fun _ x => x, unitLaw := by intros; rfl, compLaw := by intros; rfl, down := by intro a b e; cases e; exact id }
    refine ⟨F,?_⟩
    intro g h
    let a : I := ⟨Psh D,g⟩
    have hh := h a
    have n : ¬ (m g).flag a := fun hg => hh.mp hg ⟨g,rfl,hg⟩
    apply n
    apply hh.mpr
    rintro ⟨k,e,hk⟩
    have ek : g = k := eq_of_heq (Sigma.mk.inj e).2
    subst k
    exact n hk
