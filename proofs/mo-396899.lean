import OMAStatements.S_mo_396899
import Mathlib
open OMA.S_mo_396899

theorem OMA.solution : type_of% @OMA.S_mo_396899.main := by
  intro P k _ _ _ _ _ _ _ h
  obtain ⟨f,hf⟩ := h
  let q : P := ⊥
  have A := hf (.inl q) (diag q)
  have B := hf (diag q) (diag q)
  classical
  have E (i : Basis P) : (delta (.inl q) i (diag q) : k) = if i = diag q then 1 else 0 := by
    simp [delta, diag]
    grind
  have D (i : Basis P) : (delta (diag q) i (diag q) : k) = if i = diag q then 1 else 0 := by
    cases i with
    | inl a => simp [delta, diag]
    | inr b =>
      rcases b with ⟨⟨u,v⟩,hb⟩
      simp [delta, diag, Prod.ext_iff]
  simp only [E] at A
  simp only [D] at B
  simp [mul_ite, diag] at A B
  exact one_ne_zero (B.symm.trans A)
