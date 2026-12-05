import OMAStatements.S_mo_345034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : (1 : ℝ) = 0 := by
      rw [← b.linearCombination_repr 1]
      rw [Subsingleton.elim (b.repr 1) 0]
      simp
    exact one_ne_zero h1
  obtain ⟨i⟩ := hne
  let f : ℝ →ₗ[ℚ] ℚ := b.coord i
  have hf : Function.Surjective f := by
    intro q
    refine ⟨q • (b i : ℝ), ?_⟩
    simp [f]
  let g : ℝ →+ ℚ := f.toAddMonoidHom
  have hg : Function.Surjective g := hf
  let e := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  refine ⟨g.ker, ?_, ?_⟩
  · exact Countable.of_equiv _ e.toEquiv.symm
  · exact Infinite.of_injective _ e.toEquiv.symm.injective
