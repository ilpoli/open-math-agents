import OMAStatements.S_mo_336823

open scoped Manifold ContDiff
open OMA.S_mo_336823

private theorem exists_pos_roundNorm (p : Sphere) :
    ∃ v : TangentSpace (𝓡 2) p, 0 < roundNorm p v := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let v : TangentSpace (𝓡 2) p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun w : Plane => w (0 : Fin 2)) h
    change (show Plane from v) (0 : Fin 2) = (0 : ℝ) at h'
    simp [v] at h'
  refine ⟨v, norm_pos_iff.mpr (fun h => hv ?_)⟩
  apply injective_mvfderiv_subtypeVal_sphere (n := 2) p
  simpa only [map_zero] using h

private theorem norm_mvfderiv_const_smul {f : Sphere → Plane} {p : Sphere}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f p)
    {c : ℝ} (hc : 0 ≤ c) (v : TangentSpace (𝓡 2) p) :
    ‖mvfderiv (𝓡 2) (fun q => c • f q) p v‖ = c * ‖mvfderiv (𝓡 2) f p v‖ := by
  change ‖mvfderiv (𝓡 2) ((fun _ : Sphere => c) • f) p v‖ = _
  rw [mvfderiv_smul (mdifferentiableAt_const (c := c)) hf, mvfderiv_const]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

theorem OMA.solution : type_of% @OMA.S_mo_336823.main := by
  intro U hU
  constructor
  · rintro ⟨ε, hε, ⟨f, hf⟩, hexpand⟩
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := exists_pos_roundNorm p
    -- Dmitri Panov's rescaling argument (MathOverflow 336823), using the
    -- infimum of the stretch ratios over all nonzero tangent vectors on U.
    let ratios : Set ℝ :=
      {a | ∃ q ∈ U, ∃ w : TangentSpace (𝓡 2) q, 0 < roundNorm q w ∧
        a = ‖mvfderiv (𝓡 2) f q w‖ / roundNorm q w}
    have hneRatios : ratios.Nonempty := ⟨_, p, hp, v, hv, rfl⟩
    have hlower : (1 : ℝ) ∈ lowerBounds ratios := by
      rintro a ⟨q, hq, w, hw, rfl⟩
      exact (le_div_iff₀ hw).2 (by simpa only [one_mul] using hexpand f hf q hq w)
    have hbounded : BddBelow ratios := ⟨1, hlower⟩
    let m := sInf ratios
    have hm : 1 ≤ m := le_csInf hneRatios hlower
    have hm_pos : 0 < m := zero_lt_one.trans_le hm
    -- A positive target stretch also covers tolerances at least one.
    let b : ℝ := max (1 / 2) (1 - ε)
    have hb_pos : 0 < b := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
    have hb_lt : b < 1 := max_lt (by norm_num) (by linarith)
    let c := b / m
    have hc_pos : 0 < c := div_pos hb_pos hm_pos
    have hc_le : c ≤ 1 := (div_le_one hm_pos).2 (hb_lt.le.trans hm)
    have hcm : c * m = b := div_mul_cancel₀ _ hm_pos.ne'
    have hderiv {q : Sphere} (hq : q ∈ U) (w : TangentSpace (𝓡 2) q) :
        ‖mvfderiv (𝓡 2) (fun x => c • f x) q w‖ =
          c * ‖mvfderiv (𝓡 2) f q w‖ :=
      norm_mvfderiv_const_smul
        (((hf.1 q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
        hc_pos.le w
    have hscaled : AdmissibleMap U ε (fun q => c • f q) := by
      have hconst : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : Sphere => c) U :=
        contMDiffOn_const
      refine ⟨hconst.smul hf.1, ?_⟩
      intro q hq w
      rw [hderiv hq w]
      refine ⟨?_, (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans (hf.2 q hq w).2⟩
      have hw : 0 ≤ roundNorm q w := norm_nonneg _
      rcases hw.eq_or_lt with hw | hw
      · rw [← hw, mul_zero]
        exact mul_nonneg hc_pos.le (norm_nonneg _)
      · have hratio : m ≤ ‖mvfderiv (𝓡 2) f q w‖ / roundNorm q w :=
          csInf_le hbounded ⟨q, hq, w, hw, rfl⟩
        calc
          (1 - ε) * roundNorm q w ≤ b * roundNorm q w :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le
          _ = c * (m * roundNorm q w) := by rw [← mul_assoc, hcm]
          _ ≤ c * ‖mvfderiv (𝓡 2) f q w‖ :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).1 hratio) hc_pos.le
    have hlt : m < 1 / c :=
      (lt_div_iff₀ hc_pos).2 (by simpa only [mul_comm m c, hcm] using hb_lt)
    obtain ⟨_, ⟨q, hq, w, hw, rfl⟩, hratio⟩ := exists_lt_of_csInf_lt hneRatios hlt
    have hcontract : ‖mvfderiv (𝓡 2) (fun x => c • f x) q w‖ < roundNorm q w := by
      rw [hderiv hq w]
      calc
        c * ‖mvfderiv (𝓡 2) f q w‖ < c * (1 / c * roundNorm q w) :=
          mul_lt_mul_of_pos_left ((div_lt_iff₀ hw).1 hratio) hc_pos
        _ = roundNorm q w := by rw [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul]
    exact (not_lt_of_ge (hexpand _ hscaled q hq w)) hcontract
  · rintro rfl
    exact ⟨1, zero_lt_one, ⟨fun _ => 0, contMDiffOn_const, by simp⟩, by simp⟩
