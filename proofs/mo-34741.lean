import OMAStatements.S_mo_34741

-- A Kripke countermodel, as the Heyting algebra of lower sets of the poset with a top `r`
-- above two incomparable points `w1, w2`: φ is `{w1}` and ψ is `{w2}`. Then `φ ⊓ ψ = ⊥`, so
-- `¬(φ ∧ ψ) = ⊤`, while `¬φ = {w2}` and `¬ψ = {w1}`, whose join misses `r`.

namespace OMA.P_mo_34741

inductive W
  | r
  | w1
  | w2
  deriving DecidableEq

instance : PartialOrder W where
  le x y := x = y ∨ y = W.r
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;> simp
  le_antisymm x y hxy hyx := by
    rcases hxy with h | h
    · exact h
    · rcases hyx with h' | h'
      · exact h'.symm
      · rw [h, h']

theorem le_iff (x y : W) : x ≤ y ↔ x = y ∨ y = W.r := Iff.rfl

theorem mem_himp (s t : LowerSet W) (x : W) :
    x ∈ s ⇨ t ↔ ∀ y, y ≤ x → y ∈ s → y ∈ t := by
  constructor
  · intro h y hy hs
    have h1 : LowerSet.Iic x ≤ s ⇨ t := (LowerSet.Iic_le).2 h
    rw [le_himp_iff] at h1
    exact h1 ⟨(LowerSet.mem_Iic_iff).2 hy, hs⟩
  · intro h
    have h1 : LowerSet.Iic x ⊓ s ≤ t := by
      intro y hy
      exact h y hy.1 hy.2
    rw [← le_himp_iff] at h1
    exact (LowerSet.Iic_le).1 h1

theorem mem_Iic (x y : W) : y ∈ LowerSet.Iic x ↔ y ≤ x := LowerSet.mem_Iic_iff

end OMA.P_mo_34741

open OMA.P_mo_34741 in
theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  have hk := h (LowerSet W) (LowerSet.Iic W.w1) (LowerSet.Iic W.w2)
  have hr : W.r ∈ (LowerSet.Iic W.w1 ⊓ LowerSet.Iic W.w2)ᶜ ⇨
      (LowerSet.Iic W.w1)ᶜ ⊔ (LowerSet.Iic W.w2)ᶜ := by
    rw [hk]
    trivial
  have hn1 : ∀ y, y ∈ (LowerSet.Iic W.w1)ᶜ ↔ y = W.w2 := by
    intro y
    rw [← himp_bot, mem_himp]
    cases y <;> simp [le_iff]
  have hn2 : ∀ y, y ∈ (LowerSet.Iic W.w2)ᶜ ↔ y = W.w1 := by
    intro y
    rw [← himp_bot, mem_himp]
    cases y <;> simp [le_iff]
  have hp := (mem_himp _ _ _).1 hr W.r (Or.inl rfl) (by
    rw [← himp_bot, mem_himp]
    intro y _ hy
    have h1 := (mem_Iic _ _).1 hy.1
    have h2 := (mem_Iic _ _).1 hy.2
    rw [le_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all)
  rcases hp with hp | hp
  · have := (hn1 _).1 hp
    simp at this
  · have := (hn2 _).1 hp
    simp at this
