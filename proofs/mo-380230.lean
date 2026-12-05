import OMAStatements.S_mo_380230
import Mathlib

/-!
Write the monic quadratic as `(X - r₁)(X - r₂)` over `ℂ`, so `M = max 1 |r₁| · max 1 |r₂|`, with
`r₁ + r₂ = -b`, `r₁ r₂ = c ∈ ℤ`. If both roots lie outside the unit disc, `M = |c| ≥ 2`. If only
`r₁` does and `|c| ≥ 2` or `c = 0`, again `M ≥ 2`. If `|c| = 1`, then `r₂ = c / r₁` and
`r₁ + c/r₁ ∈ ℝ` force `r₁` real, and `r₁² + b r₁ + c = 0` with `|r₁| > 1` gives `r₁² ≥ |r₁| + 1`,
i.e. `|r₁| ≥ (1 + √5)/2`. The value `(1 + √5)/2` is attained by `X² - X - 1`. Finally
`(1 + √5)/2 > 1.1762809`.
-/

open OMA.S_mo_380230 Polynomial

namespace OMA.P_mo_380230

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem φ_lt_two : φ < 2 := by
  unfold φ
  have : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem φ_le_of {t : ℝ} (ht : 0 < t) (h : t + 1 ≤ t ^ 2) : φ ≤ t := by
  unfold φ
  have h5 := sqrt5
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [sq_nonneg (t - (1 + Real.sqrt 5) / 2), sq_nonneg (t - (1 - Real.sqrt 5) / 2)]

/-- The main inequality on the roots. -/
theorem key_one (r₁ r₂ : ℂ) (b c : ℤ) (h1 : r₁ * r₂ = c) (h2 : r₁ + r₂ = -b)
    (ht : 1 < ‖r₁‖) (hs : ‖r₂‖ ≤ 1) : φ ≤ ‖r₁‖ := by
  have hr1 : r₁ ≠ 0 := by intro h; rw [h, norm_zero] at ht; linarith
  have hnc : ‖(c : ℂ)‖ = ‖r₁‖ * ‖r₂‖ := by rw [← h1, norm_mul]
  have hcabs : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [show ((c : ℂ)) = ((c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_trichotomy |c| 1 with hc | hc | hc
  · -- c = 0
    have hc0 : c = 0 := by
      have := abs_lt.1 hc
      omega
    subst hc0
    have hr2 : r₂ = 0 := by
      rcases mul_eq_zero.1 (by rw [h1]; simp) with h | h
      · exact absurd h hr1
      · exact h
    rw [hr2, add_zero] at h2
    have hb : ‖r₁‖ = |(b : ℝ)| := by
      rw [h2, norm_neg, show ((b : ℂ)) = ((b : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hb] at ht ⊢
    have : (2 : ℝ) ≤ |(b : ℝ)| := by
      rw [← Int.cast_abs] at ht ⊢
      have : (1 : ℤ) < |b| := by exact_mod_cast ht
      exact_mod_cast (show (2 : ℤ) ≤ |b| by omega)
    linarith [φ_lt_two]
  · -- |c| = 1
    have hcR : |(c : ℝ)| = 1 := by rw [← Int.cast_abs, hc]; simp
    have hr2 : r₂ = c / r₁ := by field_simp; rw [mul_comm]; exact h1
    -- r₁ is real
    have him : r₁.im = 0 := by
      have e := congrArg Complex.im h2
      rw [hr2, Complex.add_im, Complex.div_im] at e
      simp only [Complex.intCast_re, Complex.intCast_im, Complex.neg_im, zero_mul, zero_div,
        sub_zero, zero_sub] at e
      have hn : Complex.normSq r₁ = ‖r₁‖ ^ 2 := by
        rw [Complex.sq_norm]
      have hns : 1 < Complex.normSq r₁ := by rw [hn]; nlinarith
      have hc' : (c : ℝ) ≤ 1 := by
        have := le_abs_self (c : ℝ); linarith
      have : r₁.im * (Complex.normSq r₁ - c) = 0 := by
        field_simp at e
        linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; linarith
    set x := r₁.re
    have hx : r₁ = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
    have hxn : ‖r₁‖ = |x| := by rw [hx, Complex.norm_real, Real.norm_eq_abs]
    have hquad : x ^ 2 + b * x + c = 0 := by
      have e : r₁ ^ 2 + b * r₁ + c = 0 := by
        rw [← h1]; linear_combination r₁ * h2
      rw [hx] at e
      have e' : ((x ^ 2 + b * x + c : ℝ) : ℂ) = 0 := by push_cast; exact e
      exact_mod_cast e'
    rw [hxn] at ht ⊢
    have hxpos : 0 < |x| := by linarith
    refine φ_le_of hxpos ?_
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rcases abs_eq (zero_le_one) |>.1 hcR with hc1 | hc1
    · -- c = 1: |b| |x| = x² + 1, so |b| ≥ 3
      have hbx : |(b : ℝ)| * |x| = |x| ^ 2 + 1 := by
        rw [← abs_mul, show (b : ℝ) * x = -(x ^ 2 + 1) by rw [hc1] at hquad; linarith,
          abs_neg, abs_of_pos (by positivity), hx2]
      have hb3 : (3 : ℝ) ≤ |(b : ℝ)| := by
        have hb2 : (2 : ℝ) < |(b : ℝ)| := by
          by_contra hle
          push Not at hle
          nlinarith
        rw [← Int.cast_abs] at hb2 ⊢
        have : (2 : ℤ) < |b| := by exact_mod_cast hb2
        exact_mod_cast (show (3 : ℤ) ≤ |b| by omega)
      nlinarith
    · -- c = -1: |b| |x| = x² - 1 > 0, so |b| ≥ 1
      have hbx : |(b : ℝ)| * |x| = |x| ^ 2 - 1 := by
        rw [← abs_mul, show (b : ℝ) * x = -(x ^ 2 - 1) by rw [hc1] at hquad; linarith,
          abs_neg, abs_of_pos (by nlinarith), hx2]
      have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
        have hb0 : (0 : ℝ) < |(b : ℝ)| := by
          by_contra hle
          push Not at hle
          nlinarith
        rw [← Int.cast_abs] at hb0 ⊢
        have : (0 : ℤ) < |b| := by exact_mod_cast hb0
        exact_mod_cast (show (1 : ℤ) ≤ |b| by omega)
      nlinarith
  · -- |c| ≥ 2
    have hc2 : (2 : ℝ) ≤ |(c : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (show (2 : ℤ) ≤ |c| by omega)
    have : ‖r₁‖ * ‖r₂‖ ≤ ‖r₁‖ := by
      have := norm_nonneg r₂; nlinarith
    linarith [φ_lt_two]

theorem key (r₁ r₂ : ℂ) (b c : ℤ) (h1 : r₁ * r₂ = c) (h2 : r₁ + r₂ = -b)
    (hM : 1 < max 1 ‖r₁‖ * max 1 ‖r₂‖) : φ ≤ max 1 ‖r₁‖ * max 1 ‖r₂‖ := by
  rcases le_or_gt ‖r₁‖ 1 with ha | ha <;> rcases le_or_gt ‖r₂‖ 1 with hb | hb
  · rw [max_eq_left ha, max_eq_left hb] at hM; norm_num at hM
  · rw [max_eq_left ha, max_eq_right hb.le, one_mul] at hM ⊢
    exact key_one r₂ r₁ b c (by rw [mul_comm]; exact h1) (by rw [add_comm]; exact h2) hb ha
  · rw [max_eq_right ha.le, max_eq_left hb, mul_one] at hM ⊢
    exact key_one r₁ r₂ b c h1 h2 ha hb
  · rw [max_eq_right ha.le, max_eq_right hb.le] at hM ⊢
    have hn : ‖r₁‖ * ‖r₂‖ = |(c : ℝ)| := by
      rw [← norm_mul, h1, show ((c : ℂ)) = ((c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hn] at hM ⊢
    have : (2 : ℝ) ≤ |(c : ℝ)| := by
      rw [← Int.cast_abs] at hM ⊢
      have : (1 : ℤ) < |c| := by exact_mod_cast hM
      exact_mod_cast (show (2 : ℤ) ≤ |c| by omega)
    linarith [φ_lt_two]

/-- Factor a monic integer quadratic over `ℂ`. -/
theorem factor (p : ℤ[X]) (hm : p.Monic) (hd : p.natDegree = 2) :
    ∃ r₁ r₂ : ℂ, r₁ * r₂ = (p.coeff 0 : ℂ) ∧ r₁ + r₂ = -(p.coeff 1 : ℂ) ∧
      M p = max 1 ‖r₁‖ * max 1 ‖r₂‖ := by
  have hp : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    conv_lhs => rw [hm.as_sum, hd]
    simp [Finset.sum_range_succ]
    ring
  set b := p.coeff 1
  set c := p.coeff 0
  have hq : p.map (Int.castRingHom ℂ) = X ^ 2 + C (b : ℂ) * X + C (c : ℂ) := by
    rw [hp]; simp
  have hdeg : (p.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [hq]
    have hd2 : (X ^ 2 + C (b : ℂ) * X + C (c : ℂ)).natDegree = 2 := by
      compute_degree!
    intro h
    have hd0 := natDegree_eq_of_degree_eq_some h
    rw [hd2] at hd0
    exact absurd hd0 (by norm_num)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root _ hdeg
  have he : r₁ ^ 2 + b * r₁ + c = 0 := by
    have := hr₁
    rw [IsRoot, hq] at this
    simpa using this
  refine ⟨r₁, -b - r₁, by linear_combination -he, by ring, ?_⟩
  have hf : p.map (Int.castRingHom ℂ) = (X - C r₁) * (X - C (-b - r₁)) := by
    rw [hq]
    have hc : (c : ℂ) = r₁ * (-b - r₁) := by linear_combination he
    rw [hc]
    simp only [map_sub, map_neg, map_mul]
    ring
  unfold M
  rw [hf, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]

theorem final :
    (∀ p : ℤ[X], p.Monic → p.natDegree = 2 → 1 < M p → (1.1762809 : ℝ) ≤ M p) ∧
    IsLeast {m : ℝ | ∃ p : ℤ[X], p.Monic ∧ p.natDegree = 2 ∧ M p = m ∧ 1 < m}
      ((1 + Real.sqrt 5) / 2) := by
  have hφ1 : (1.1762809 : ℝ) ≤ φ := by
    unfold φ
    have : (2 : ℝ) ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [show (1.1762809 : ℝ) = 11762809 / 10000000 by norm_num]
    linarith
  have hlow : ∀ p : ℤ[X], p.Monic → p.natDegree = 2 → 1 < M p → φ ≤ M p := by
    intro p hm hd h1
    obtain ⟨r₁, r₂, e1, e2, hM⟩ := factor p hm hd
    rw [hM] at h1 ⊢
    exact key r₁ r₂ (p.coeff 1) (p.coeff 0) e1 e2 h1
  refine ⟨fun p hm hd h1 => hφ1.trans (hlow p hm hd h1), ?_, ?_⟩
  · -- X² - X - 1
    refine ⟨X ^ 2 - X - 1, ?_, ?_, ?_, ?_⟩
    · monicity!
    · compute_degree!
    · have hd : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
      have hm : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
      unfold M
      set s := Real.sqrt 5
      have h5 : s ^ 2 = 5 := sqrt5
      have hf : (X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ) =
          (X - C (((1 + s) / 2 : ℝ) : ℂ)) * (X - C (((1 - s) / 2 : ℝ) : ℂ)) := by
        have e1 : ((((1 + s) / 2 : ℝ) : ℂ)) + (((1 - s) / 2 : ℝ) : ℂ) = 1 := by
          push_cast; ring
        have e2 : ((((1 + s) / 2 : ℝ) : ℂ)) * (((1 - s) / 2 : ℝ) : ℂ) = -1 := by
          have : ((1 + s) / 2) * ((1 - s) / 2) = (-1 : ℝ) := by nlinarith
          exact_mod_cast this
        have : (X - C (((1 + s) / 2 : ℝ) : ℂ)) * (X - C (((1 - s) / 2 : ℝ) : ℂ)) =
            X ^ 2 - C ((((1 + s) / 2 : ℝ) : ℂ) + (((1 - s) / 2 : ℝ) : ℂ)) * X +
              C ((((1 + s) / 2 : ℝ) : ℂ) * (((1 - s) / 2 : ℝ) : ℂ)) := by
          simp only [map_add, map_mul]; ring
        rw [this, e1, e2]
        simp
        ring
      rw [hf, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hs0 : 0 ≤ s := Real.sqrt_nonneg 5
      have hs2 : 2 ≤ s := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hs3 : s < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith), mul_one]
    · have hs2 : 2 ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
  · rintro m ⟨p, hm, hd, rfl, h1⟩
    exact hlow p hm hd h1

end OMA.P_mo_380230

theorem OMA.solution : type_of% @OMA.S_mo_380230.main :=
  OMA.P_mo_380230.final
