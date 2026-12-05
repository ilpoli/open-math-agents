import OMAStatements.S_mo_350878

open scoped InnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro hall
  let G : ℂ →L[ℂ] ℂ := Complex.I • 1
  have hadj : G.adjoint = -G := by
    have hid : (1 : ℂ →L[ℂ] ℂ).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simp [G, map_smulₛₗ, Complex.conj_I, hid]
  have hr : ∀ (z v : ℂ), v ≠ 0 → (G + G.adjoint) v = z • v → 0 ≤ z.re := by
    intro z v hv he
    rw [hadj, add_neg_cancel] at he
    have hz : z = 0 := by
      change 0 = z * v at he
      exact ((mul_eq_zero.mp he.symm).resolve_right hv)
    simp [hz]
  have hl := (hall ℂ G).2 hr 1 zero_lt_one
  rw [hadj] at hl
  simp only [Complex.ofReal_one, neg_smul, one_smul, neg_neg] at hl
  let +nondep : NormedAlgebra ℚ (ℂ →L[ℂ] ℂ) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_add_of_commute (Commute.refl G).neg_left,
    neg_add_cancel, NormedSpace.exp_zero] at hl
  change ‖ContinuousLinearMap.id ℂ ℂ‖ < 1 at hl
  rw [ContinuousLinearMap.norm_id] at hl
  exact (lt_irrefl _ hl)
