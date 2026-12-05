import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1
import Mathlib

/-! `T ≠ 0` (its shift at `0` is injective on the nontrivial space `ℓ²`), so `S = ‖T‖⁻¹ • T` has norm
`1`; `S - w • id = c • (T - (c⁻¹ w) • id)` with `c ≠ 0` keeps injectivity and the range; an
`S`-invariant closed subspace is `T`-invariant since `T = c⁻¹ • S`. -/

theorem OMA.solution :
    OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1.H1 := by
  intro h T hT
  have hT0 : T ≠ 0 := by
    intro h0
    have hinj := (hT 0).1
    rw [h0, zero_smul, sub_zero] at hinj
    have hne : (lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) ≠ 0 := by
      intro h1
      have := congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f 0) h1
      simp at this
    exact hne (hinj (by simp))
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT0
  set c : ℂ := ((‖T‖⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by simp [hc, hn]
  have hSn : ‖c • T‖ = 1 := by
    rw [norm_smul, hc, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  obtain ⟨V⟩ := h (c • T) hSn (fun w => by
    have hshift : c • T - w • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ => ℂ) 2) =
        c • (T - (c⁻¹ * w) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ => ℂ) 2)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hc0]
    rw [hshift]
    obtain ⟨hi, hd⟩ := hT (c⁻¹ * w)
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply hi
      simp only [ContinuousLinearMap.smul_apply] at hxy
      exact smul_right_injective _ hc0 hxy
    · have hr : Set.range (c • (T - (c⁻¹ * w) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ => ℂ) 2))) =
          Set.range (T - (c⁻¹ * w) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ => ℂ) 2)) := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨c • x, by simp only [ContinuousLinearMap.smul_apply, map_smul]⟩
        · rintro ⟨x, rfl⟩
          refine ⟨c⁻¹ • x, ?_⟩
          simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc0,
            inv_mul_cancel₀ hc0, one_smul]
      unfold DenseRange
      rw [hr]
      exact hd)
  refine ⟨⟨V.toSubspace, V.ne_bot, V.ne_top, V.is_closed, ?_⟩⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hSx : (c • T) x ∈ V.toSubspace := V.is_fixed (Submodule.mem_map_of_mem hx)
  have hTx : T x = c⁻¹ • (c • T) x := by
    simp only [ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  show T x ∈ V.toSubspace
  rw [hTx]
  exact V.toSubspace.smul_mem _ hSx
