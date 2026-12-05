import OMAStatements.S_mo_503748
import Mathlib

/-!
Proof. Clamp the state to the box `[a, r] × [b - ρ, b + ρ]` (with `ρ = -φ₀ / (2 β₂)`, so that
`φ ≤ φ₀ / 2 < 0` on the box) and apply Picard-Lindelöf to the clamped field, which is globally
Lipschitz and bounded; this gives a solution on `[0, T]` with `T = ρ / M`, `M` a bound of the
second component (independent of `C`). Along it `R₂` stays in `[b - ρ, b + ρ]`, and the first
component has derivative at least `m = -l₁ A + l₁ (φ₀ / 2) C > 0`, so `R₁` increases and passes
`r` before `T` once `C` is negative enough. At the hitting time `s` (intermediate value theorem)
the solution lies in the box on `[0, s]`, where the clamped field is the true field.
-/

namespace OMA.P_mo_503748

open Set Metric

theorem main_proof :
    ∀ (l₁ l₂ β₀ β₁ β₂ a b r : ℝ), 0 < l₁ → 0 < l₂ → 0 < β₀ → 0 < β₁ → 0 < β₂ →
      β₀ - β₁ * a + β₂ * b < 0 → a < r →
      ∃ C₀ : ℝ, C₀ < 0 ∧ ∀ C : ℝ, C ≤ C₀ →
        ∃ t : ℝ, 0 < t ∧ ∃ R₁ R₂ : ℝ → ℝ, R₁ 0 = a ∧ R₂ 0 = b ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivWithinAt R₁
              (-l₁ * R₁ s + l₁ * (β₀ - β₁ * R₁ s + β₂ * R₂ s) * C) (Set.Icc 0 t) s ∧
            HasDerivWithinAt R₂
              (-l₂ * R₂ s + l₂ * (β₀ - β₁ * R₁ s + β₂ * R₂ s) ^ 2) (Set.Icc 0 t) s) ∧
          R₁ t = r := by
  intro l₁ l₂ β₀ β₁ β₂ a b r hl₁ hl₂ hβ₀ hβ₁ hβ₂ hφ har
  set φ₀ := β₀ - β₁ * a + β₂ * b with hφ₀
  set ρ := -φ₀ / (2 * β₂) with hρ
  have hρpos : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρβ : β₂ * ρ = -φ₀ / 2 := by rw [hρ]; field_simp
  set Box : Set (ℝ × ℝ) := Icc a r ×ˢ Icc (b - ρ) (b + ρ) with hBox
  have hBoxc : IsCompact Box := isCompact_Icc.prod isCompact_Icc
  -- second component of the field (independent of C)
  set F₂ : ℝ × ℝ → ℝ := fun p => -l₂ * p.2 + l₂ * (β₀ - β₁ * p.1 + β₂ * p.2) ^ 2 with hF₂
  obtain ⟨M₀, hM₀⟩ := hBoxc.exists_bound_of_continuousOn
    (f := F₂) (by fun_prop)
  set M := max M₀ 1 with hM
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set T := ρ / M with hT
  have hTpos : 0 < T := div_pos hρpos hMpos
  set A := |a| + |r| with hA
  have hA0 : 0 ≤ A := by positivity
  have hq : 0 < l₁ * (-φ₀ / 2) := mul_pos hl₁ (by linarith)
  refine ⟨-(((r - a) / T + l₁ * A) / (l₁ * (-φ₀ / 2))) - 1, ?_, ?_⟩
  · have : 0 ≤ ((r - a) / T + l₁ * A) / (l₁ * (-φ₀ / 2)) :=
      div_nonneg (add_nonneg (div_nonneg (by linarith) hTpos.le) (by positivity)) hq.le
    linarith
  intro C hC
  have hCneg : C < 0 := by
    have : 0 ≤ ((r - a) / T + l₁ * A) / (l₁ * (-φ₀ / 2)) :=
      div_nonneg (add_nonneg (div_nonneg (by linarith) hTpos.le) (by positivity)) hq.le
    linarith
  -- the field and the clamp
  set F : ℝ × ℝ → ℝ × ℝ := fun p =>
    (-l₁ * p.1 + l₁ * (β₀ - β₁ * p.1 + β₂ * p.2) * C, F₂ p) with hF
  set cl : ℝ × ℝ → ℝ × ℝ := fun p => (max a (min r p.1), max (b - ρ) (min (b + ρ) p.2)) with hcl
  have hclBox : ∀ p, cl p ∈ Box := fun p => by
    simp only [hcl, hBox, mem_prod, mem_Icc]
    refine ⟨⟨le_max_left _ _, max_le har.le (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hclid : ∀ p ∈ Box, cl p = p := fun p hp => by
    simp only [hBox, mem_prod, mem_Icc] at hp
    simp only [hcl]
    ext
    · simp [min_eq_right hp.1.2, max_eq_right hp.1.1]
    · simp [min_eq_right hp.2.2, max_eq_right hp.2.1]
  have hcllip : LipschitzWith 1 cl := by
    have h1 : LipschitzWith 1 fun p : ℝ × ℝ => max a (min r p.1) :=
      (LipschitzWith.prod_fst.const_min r).const_max a
    have h2 : LipschitzWith 1 fun p : ℝ × ℝ => max (b - ρ) (min (b + ρ) p.2) :=
      (LipschitzWith.prod_snd.const_min (b + ρ)).const_max (b - ρ)
    simpa using h1.prodMk h2
  have hFc : ContDiff ℝ 1 F := by
    simp only [hF, hF₂]; fun_prop
  obtain ⟨K, hK⟩ := (hFc.locallyLipschitz.locallyLipschitzOn (s := Box)).exists_lipschitzOnWith_of_compact
    hBoxc
  set G : ℝ × ℝ → ℝ × ℝ := fun p => F (cl p) with hG
  have hGlip : LipschitzWith (K * 1) G :=
    lipschitzOnWith_univ.mp (LipschitzOnWith.comp hK (lipschitzOnWith_univ.mpr hcllip)
      (fun p _ => hclBox p))
  obtain ⟨L₀, hL₀⟩ := hBoxc.exists_bound_of_continuousOn (f := F) hFc.continuous.continuousOn
  have hGb : ∀ p, ‖G p‖ ≤ L₀.toNNReal := fun p =>
    (hL₀ _ (hclBox p)).trans (Real.le_coe_toNNReal L₀)
  -- Picard-Lindelöf on [0, T]
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hTpos.le⟩
  have hPL : IsPicardLindelof (fun _ => G) (⟨0, h0T⟩ : Icc 0 T) ((a, b) : ℝ × ℝ)
      (L₀.toNNReal * T.toNNReal) 0 L₀.toNNReal (K * 1) := by
    apply IsPicardLindelof.of_time_independent
    · exact fun p _ => hGb p
    · exact hGlip.lipschitzOnWith
    · simp only [sub_zero, sub_self, NNReal.coe_zero, NNReal.coe_mul, Real.coe_toNNReal _ hTpos.le]
      rw [max_eq_left hTpos.le]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hα0
  -- components
  have hd1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => (α t).1) (G (α t)).1 (Icc 0 T) t :=
    fun t ht => by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivWithinAt t (hα t ht)
      exact this
  have hd2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => (α t).2) (G (α t)).2 (Icc 0 T) t :=
    fun t ht => by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivWithinAt t (hα t ht)
      exact this
  have hcont1 : ContinuousOn (fun t => (α t).1) (Icc 0 T) :=
    fun t ht => (hd1 t ht).continuousWithinAt
  have hcont2 : ContinuousOn (fun t => (α t).2) (Icc 0 T) :=
    fun t ht => (hd2 t ht).continuousWithinAt
  have hint : interior (Icc (0 : ℝ) T) = Ioo 0 T := interior_Icc
  -- bounds on the clamped field
  have hG2 : ∀ p, |(G p).2| ≤ M := fun p => by
    have := hM₀ _ (hclBox p)
    simp only [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  set m := -l₁ * A + l₁ * (-φ₀ / 2) * (-C) with hm
  have hG1 : ∀ p, m ≤ (G p).1 := fun p => by
    have hb := hclBox p
    simp only [hBox, mem_prod, mem_Icc] at hb
    set c := cl p
    have hc1 : c.1 ≤ A := by
      have : c.1 ≤ |r| := hb.1.2.trans (le_abs_self r)
      linarith [abs_nonneg a]
    have hphi : β₀ - β₁ * c.1 + β₂ * c.2 ≤ φ₀ / 2 := by
      have : β₁ * a ≤ β₁ * c.1 := mul_le_mul_of_nonneg_left hb.1.1 hβ₁.le
      have : β₂ * c.2 ≤ β₂ * (b + ρ) := mul_le_mul_of_nonneg_left hb.2.2 hβ₂.le
      nlinarith
    show m ≤ -l₁ * c.1 + l₁ * (β₀ - β₁ * c.1 + β₂ * c.2) * C
    have e1 : -l₁ * A ≤ -l₁ * c.1 := by nlinarith
    have e2 : l₁ * (-φ₀ / 2) * (-C) ≤ l₁ * (β₀ - β₁ * c.1 + β₂ * c.2) * C := by
      have : (-φ₀ / 2) * (-C) ≤ (β₀ - β₁ * c.1 + β₂ * c.2) * C := by nlinarith
      nlinarith
    linarith
  -- monotonicity helper
  have mono : ∀ (g : ℝ → ℝ) (g' : ℝ → ℝ), ContinuousOn g (Icc 0 T) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) → (∀ t, 0 ≤ g' t) →
      MonotoneOn g (Icc 0 T) := fun g g' hc hd hnn =>
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
      (fun t ht => by
        rw [hint] at ht ⊢
        exact (hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self)
      (fun t _ => hnn t)
  have hmpos : m * T ≥ r - a := by
    have hC' : -C ≥ ((r - a) / T + l₁ * A) / (l₁ * (-φ₀ / 2)) + 1 := by linarith
    have : l₁ * (-φ₀ / 2) * (-C) ≥ (r - a) / T + l₁ * A + l₁ * (-φ₀ / 2) := by
      have := mul_le_mul_of_nonneg_left hC' hq.le
      rw [mul_add, mul_div_cancel₀ _ hq.ne', mul_one] at this
      linarith
    have : m ≥ (r - a) / T := by rw [hm]; linarith
    have := mul_le_mul_of_nonneg_right this hTpos.le
    rwa [div_mul_cancel₀ _ hTpos.ne'] at this
  -- R₁ - m t is monotone, R₁ is monotone
  have hmono1 : MonotoneOn (fun t => (α t).1 - m * t) (Icc 0 T) :=
    mono _ (fun t => (G (α t)).1 - m) (hcont1.sub (by fun_prop))
      (fun t ht => ((hd1 t ht).sub ((hasDerivAt_id t).const_mul m).hasDerivWithinAt).congr_deriv
        (by ring))
      (fun t => by linarith [hG1 (α t)])
  have hmnn : 0 ≤ m := by
    have := mul_le_mul_of_nonneg_right hmpos.le (le_refl 0); nlinarith
  have hmono1' : MonotoneOn (fun t => (α t).1) (Icc 0 T) :=
    mono _ (fun t => (G (α t)).1) hcont1 hd1 (fun t => by linarith [hG1 (α t)])
  have hmonoA : MonotoneOn (fun t => M * t - (α t).2) (Icc 0 T) :=
    mono _ (fun t => M - (G (α t)).2) ((by fun_prop : Continuous fun t : ℝ => M * t).continuousOn.sub hcont2)
      (fun t ht => ((((hasDerivAt_id t).const_mul M).hasDerivWithinAt).sub (hd2 t ht)).congr_deriv
        (by ring))
      (fun t => by linarith [(abs_le.mp (hG2 (α t))).2])
  have hmonoB : MonotoneOn (fun t => M * t + (α t).2) (Icc 0 T) :=
    mono _ (fun t => M + (G (α t)).2) ((by fun_prop : Continuous fun t : ℝ => M * t).continuousOn.add hcont2)
      (fun t ht => ((((hasDerivAt_id t).const_mul M).hasDerivWithinAt).add (hd2 t ht)).congr_deriv
        (by ring))
      (fun t => by linarith [(abs_le.mp (hG2 (α t))).1])
  have hTr : r ≤ (α T).1 := by
    have := hmono1 h0T ⟨hTpos.le, le_rfl⟩ hTpos.le
    simp only [hα0, mul_zero, sub_zero] at this
    linarith
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hTpos.le hcont1 ⟨by rw [hα0]; exact har.le, hTr⟩
  simp only at hsr
  have hspos : 0 < s := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hα0] at hsr; simp at hsr; linarith
    · exact h
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  -- the solution stays in the box on [0, s]
  have hin : ∀ u ∈ Icc 0 s, α u ∈ Box := fun u hu => by
    have huT := hsub hu
    have h1 := hmono1' h0T huT hu.1
    have h2 := hmono1' huT hs hu.2
    have h3 := hmonoA h0T huT hu.1
    have h4 := hmonoB h0T huT hu.1
    simp only [hα0, mul_zero, zero_sub, zero_add] at h1 h2 h3 h4
    have hMu : M * u ≤ ρ := by
      have := mul_le_mul_of_nonneg_left huT.2 hMpos.le
      rwa [hT, mul_div_cancel₀ _ hMpos.ne'] at this
    simp only [hBox, mem_prod, mem_Icc]
    refine ⟨⟨h1, hsr ▸ h2⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨s, hspos, fun t => (α t).1, fun t => (α t).2, by simp [hα0], by simp [hα0], ?_, hsr⟩
  intro u hu
  have hGu : G (α u) = F (α u) := by simp only [hG]; rw [hclid _ (hin u hu)]
  refine ⟨?_, ?_⟩
  · have := (hd1 u (hsub hu)).mono hsub
    rw [hGu] at this
    simpa [hF] using this
  · have := (hd2 u (hsub hu)).mono hsub
    rw [hGu] at this
    simpa [hF, hF₂] using this

end OMA.P_mo_503748

theorem OMA.solution : type_of% @OMA.S_mo_503748.main := OMA.P_mo_503748.main_proof
