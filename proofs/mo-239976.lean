import OMAStatements.S_mo_239976
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  have hint : ∀ i, IsIntegral ℚ (x i) := by
    intro i
    obtain ⟨hirr, -, -, hroot, -⟩ := hx i
    exact (isAlgebraic_iff_isIntegral).1 ⟨p i, hirr.ne_zero, hroot⟩
  set F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range x) with hF
  have : FiniteDimensional ℚ F := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact hint i
  let pb : PowerBasis ℚ F := Field.powerBasisOfFiniteOfSeparable ℚ F
  have hmem : ∀ i, x i ∈ F := fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  let xF : Fin n → F := fun i => ⟨x i, hmem i⟩
  let C : Matrix (Fin n) (Fin pb.dim) ℚ := fun i j => pb.basis.repr (xF i) j
  have hinj : Function.Injective (algebraMap F ℝ) := (algebraMap F ℝ).injective
  refine ⟨(pb.gen : ℝ), pb.dim, C, ?_, ?_, ?_, ?_⟩
  · have : IsIntegral ℚ pb.gen := IsIntegral.of_finite ℚ pb.gen
    exact this.map (IsScalarTower.toAlgHom ℚ F ℝ)
  · have e : (pb.gen : ℝ) = algebraMap F ℝ pb.gen := rfl
    rw [e, minpoly.algebraMap_eq hinj pb.gen]
    exact pb.natDegree_minpoly
  · intro i
    have h := pb.basis.sum_repr (xF i)
    have h2 := congrArg (fun z : F => (z : ℝ)) h
    simp only [PowerBasis.coe_basis] at h2
    show ((xF i : F) : ℝ) = _
    rw [← h2]
    simp [C, Rat.smul_def]
  · let L : (Fin pb.dim → ℚ) →ₗ[ℚ] ℝ :=
      (IsScalarTower.toAlgHom ℚ F ℝ).toLinearMap ∘ₗ pb.basis.equivFun.symm.toLinearMap
    have hL : Function.Injective L := by
      intro a b hab
      apply pb.basis.equivFun.symm.injective
      exact hinj hab
    have hxL : x = L ∘ C := by
      funext i
      simp only [L, Function.comp, LinearMap.comp_apply, LinearEquiv.coe_coe, C]
      rw [Module.Basis.equivFun_symm_apply]
      have h := pb.basis.sum_repr (xF i)
      rw [h]
      rfl
    rw [hxL, LinearMap.linearIndependent_iff L (LinearMap.ker_eq_bot.mpr hL),
      linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row,
      Fintype.card_fin, Set.finrank]
    constructor
    · intro h; exact h.symm
    · intro h; exact h.symm
