import OMAStatements.S_mo_153104
import Mathlib

/-!
# Proof of mo-153104

Credit: @Andyi955

We prove that for any holomorphic function `φ` on a pole-free open vertical strip
`{s : ℂ | a < s.re ∧ s.re < b}` satisfying `‖φ s‖ ≤ C * Real.exp (α * |s.im|)` with `α < π / 2`,
the inverse Mellin transform `f x = mellinInv c (fun s => Complex.Gamma s * φ s) x` satisfies
`IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (σ - 1)) (Set.Ioi 0) volume` for every `σ ∈ (a, b)`.

Proof overview:
1. Using Euler's reflection formula on `Re(s) = 1 / 2`, the Gamma recurrence `Γ(s + 1) = s Γ(s)`,
   and the Beta integral relation `Γ(u) Γ(v) = Γ(u + v) Β(u, v)`, we establish a uniform vertical
   exponential decay bound `‖Complex.Gamma (x + y * I)‖ ≤ K * exp (-β * |y|)` on every pole-free
   compact horizontal interval `[c₁, c₂]` for any `β < π / 2`.
2. Combining this with the growth bound on `φ` yields uniform exponential decay of
   `g s = Complex.Gamma s * φ s` on `[c₁, c₂] × ℝ`.
3. By Cauchy-Goursat on rectangles `[c₁, c₂] × [-R, R]` and letting `R → ∞`, the vertical contour
   defining `mellinInv c g x` can be shifted freely within `(a, b)` for every `x > 0`.
4. Shifting to `c₁ = (a + σ) / 2 < σ` and `c₂ = (σ + b) / 2 > σ` gives `f =O[𝓝[>] 0] (· ^ (-c₁))`
   and `f =O[atTop] (· ^ (-c₂))`, while dominated convergence shows `f` is continuous (hence locally
   integrable) on `Ioi 0`. Applying `mellinConvergent_of_isBigO_rpow` and
   `mellin_convergent_iff_norm` concludes the proof.
-/

namespace OMA_mo_153104_proof

open MeasureTheory Set Filter Topology

private lemma norm_Gamma_half_add_I_mul_le (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by
  set s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have h1s : (1 : ℂ) - s = (starRingEnd ℂ) s := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hsq : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * Complex.Gamma (1 - s)‖ := by
    rw [h1s, Complex.Gamma_conj, sq, norm_mul, Complex.norm_conj]
  have hrefl : Complex.Gamma s * Complex.Gamma (1 - s) = (Real.pi : ℂ) / Complex.sin (Real.pi * s) :=
    Complex.Gamma_mul_Gamma_one_sub s
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (Real.cosh (Real.pi * y) : ℂ) := by
    have hmul : (Real.pi : ℂ) * s = (Real.pi : ℂ) / 2 + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      simp only [s, Complex.ofReal_mul]
      ring
    rw [hmul, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_ge : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
    have h1 : Real.exp (Real.pi * |y|) ≤ Real.exp (Real.pi * y) + Real.exp (-(Real.pi * y)) := by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]
        linarith [Real.exp_pos (-(Real.pi * y))]
      · rw [abs_of_neg hy, mul_neg]
        linarith [Real.exp_pos (Real.pi * y)]
    rw [Real.cosh_eq]
    linarith
  have hexp_pos : 0 < Real.exp (Real.pi * |y|) / 2 := by positivity
  have hcosh_pos : 0 < Real.cosh (Real.pi * y) := lt_of_lt_of_le hexp_pos hcosh_ge
  have hbound_sq : ‖Complex.Gamma s‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by
    rw [hsq, hrefl, hsin, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
    calc
      Real.pi / Real.cosh (Real.pi * y) ≤ Real.pi / (Real.exp (Real.pi * |y|) / 2) := by
        exact div_le_div_of_nonneg_left Real.pi_pos.le hexp_pos hcosh_ge
      _ = 2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by
        rw [Real.exp_neg]
        field_simp
  have hsqrt := Real.sqrt_le_sqrt hbound_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
  have hsqrt_exp : Real.sqrt (Real.exp (-(Real.pi * |y|))) = Real.exp (-(Real.pi / 2) * |y|) := by
    rw [← Real.exp_half]
    congr 1
    ring
  rw [hsqrt_exp] at hsqrt
  exact hsqrt

private lemma norm_Gamma_nat_add_half_le (n : ℕ) (y : ℝ) :
    ‖Complex.Gamma ((n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I)‖ ≤
      ((n : ℝ) + 1 / 2 + |y|) ^ n * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by
  induction n with
  | zero =>
    simpa using norm_Gamma_half_add_I_mul_le y
  | succ n ih =>
    set z : ℂ := (n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := by
      intro h
      have hre : z.re = 0 := by rw [h]; simp
      have hre' : z.re = (n : ℝ) + 1 / 2 := by simp [z]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hshift : ((n.succ : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) = z + 1 := by
      push_cast [z]
      ring
    rw [hshift, Complex.Gamma_add_one z hz_ne, norm_mul]
    have hznorm : ‖z‖ ≤ ((n.succ : ℝ) + 1 / 2 + |y|) := by
      have h1 : z = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        simp [z]
      rw [h1]
      calc
        ‖(((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
            ≤ ‖(((n : ℝ) + 1 / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = (n : ℝ) + 1 / 2 + |y| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        _ ≤ (n.succ : ℝ) + 1 / 2 + |y| := by
            simp only [Nat.cast_succ]
            linarith
    have hpow : ((n : ℝ) + 1 / 2 + |y|) ^ n ≤ ((n.succ : ℝ) + 1 / 2 + |y|) ^ n := by
      gcongr
      linarith
    calc
      ‖z‖ * ‖Complex.Gamma z‖
          ≤ ((n.succ : ℝ) + 1 / 2 + |y|) *
              (((n : ℝ) + 1 / 2 + |y|) ^ n * Real.sqrt (2 * Real.pi) *
                Real.exp (-(Real.pi / 2) * |y|)) := by
            exact mul_le_mul hznorm ih (norm_nonneg _) (by positivity)
      _ ≤ ((n.succ : ℝ) + 1 / 2 + |y|) *
              (((n.succ : ℝ) + 1 / 2 + |y|) ^ n * Real.sqrt (2 * Real.pi) *
                Real.exp (-(Real.pi / 2) * |y|)) := by
            gcongr
      _ = ((n.succ : ℝ) + 1 / 2 + |y|) ^ (n + 1) * Real.sqrt (2 * Real.pi) *
            Real.exp (-(Real.pi / 2) * |y|) := by
            rw [pow_succ']
            ring

private lemma norm_betaIntegral_le (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖Complex.betaIntegral u v‖ ≤
      Real.Gamma u.re * Real.Gamma v.re / Real.Gamma (u.re + v.re) := by
  let g : ℝ → ℝ := fun x => x ^ (u.re - 1) * (1 - x) ^ (v.re - 1)
  have huR : 0 < (u.re : ℂ).re := by simpa using hu
  have hvR : 0 < (v.re : ℂ).re := by simpa using hv
  have hconvR := Complex.betaIntegral_convergent huR hvR
  have hae_eq_real :
      ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 →
        (x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v.re : ℂ) - 1) = (g x : ℂ) := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne1] with x hx1 hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    simp only [g, Complex.ofReal_mul]
    congr 1
    · rw [Complex.ofReal_cpow hx0.le]
      push_cast
      rfl
    · have h1xC : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
      rw [h1xC, Complex.ofReal_cpow h1x.le]
      push_cast
      rfl
  have hnorm_ae :
      ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 →
        ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖ = g x := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne1] with x hx1 hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    have h1xC : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, h1xC, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.norm_cpow_eq_rpow_re_of_pos h1x]
    simp [g]
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hnorm_int := hconvR.norm
    refine hnorm_int.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards [hae_eq_real] with x hx hxmem
    rw [hx hxmem, Complex.norm_real]
    have hx0 : 0 ≤ x := hxmem.1.le
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hxmem.2
    exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg h1x _))
  have hnorm_le : ‖Complex.betaIntegral u v‖ ≤ ∫ x in (0 : ℝ)..1, g x := by
    rw [Complex.betaIntegral]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (by
        filter_upwards [hnorm_ae] with x hx hxmem
        exact (hx hxmem).le)
      hg_int
  have hint_eq : (∫ x in (0 : ℝ)..1, g x : ℝ) =
      Real.Gamma u.re * Real.Gamma v.re / Real.Gamma (u.re + v.re) := by
    have hC : ((∫ x in (0 : ℝ)..1, g x : ℝ) : ℂ) = Complex.betaIntegral (u.re : ℂ) (v.re : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
      symm
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le zero_le_one]
      exact hae_eq_real
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral huR hvR
    rw [← hC, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal] at hG
    have hG' : Real.Gamma u.re * Real.Gamma v.re =
        Real.Gamma (u.re + v.re) * ∫ x in (0 : ℝ)..1, g x := by
      exact_mod_cast hG
    have hpos : Real.Gamma (u.re + v.re) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos hu hv)).ne'
    field_simp [hpos]
    linarith
  linarith

private lemma norm_Gamma_le_of_pos_lt (n : ℕ) {σ : ℝ} (hσ0 : 0 < σ)
    (hσn : σ < (n : ℝ) + 1 / 2) (y : ℝ) :
    ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (Real.Gamma σ / Real.Gamma ((n : ℝ) + 1 / 2)) *
        ‖Complex.Gamma ((n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I)‖ := by
  set τ : ℝ := (n : ℝ) + 1 / 2 - σ
  have hτ : 0 < τ := sub_pos.mpr hσn
  set u : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set v : ℂ := (τ : ℂ)
  have hu : 0 < u.re := by simpa [u] using hσ0
  have hv : 0 < v.re := by simpa [v] using hτ
  have huv : u + v = (n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I := by
    simp only [u, v, τ]
    push_cast
    ring
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  have hGv : ‖Complex.Gamma v‖ = Real.Gamma τ := by
    rw [show v = (τ : ℂ) from rfl, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hτ).le]
  have hbeta := norm_betaIntegral_le u v hu hv
  have hre : u.re = σ := by simp [u]
  have hre_v : v.re = τ := by simp [v]
  have hστ : σ + τ = (n : ℝ) + 1 / 2 := by simp only [τ]; ring
  rw [hre, hre_v, hστ] at hbeta
  have hmul_le : ‖Complex.Gamma u‖ * Real.Gamma τ ≤
      ‖Complex.Gamma (u + v)‖ * (Real.Gamma σ * Real.Gamma τ / Real.Gamma ((n : ℝ) + 1 / 2)) := by
    calc
      ‖Complex.Gamma u‖ * Real.Gamma τ = ‖Complex.Gamma u * Complex.Gamma v‖ := by
        rw [norm_mul, hGv]
      _ = ‖Complex.Gamma (u + v)‖ * ‖Complex.betaIntegral u v‖ := by
        rw [hG, norm_mul]
      _ ≤ ‖Complex.Gamma (u + v)‖ *
            (Real.Gamma σ * Real.Gamma τ / Real.Gamma ((n : ℝ) + 1 / 2)) := by
        exact mul_le_mul_of_nonneg_left hbeta (norm_nonneg _)
  have hGτ_pos : 0 < Real.Gamma τ := Real.Gamma_pos_of_pos hτ
  rw [huv] at hmul_le
  have hmul_le' : ‖Complex.Gamma u‖ * Real.Gamma τ ≤
      ((Real.Gamma σ / Real.Gamma ((n : ℝ) + 1 / 2)) *
        ‖Complex.Gamma ((n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I)‖) * Real.Gamma τ := by
    linarith [show ‖Complex.Gamma ((n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I)‖ *
        (Real.Gamma σ * Real.Gamma τ / Real.Gamma ((n : ℝ) + 1 / 2)) =
      ((Real.Gamma σ / Real.Gamma ((n : ℝ) + 1 / 2)) *
        ‖Complex.Gamma ((n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I)‖) * Real.Gamma τ by ring]
  exact le_of_mul_le_mul_right hmul_le' hGτ_pos

private lemma Gamma_add_nat_eq_prod_mul (s : ℂ) (M : ℕ) (hs : ∀ k < M, s + (k : ℂ) ≠ 0) :
    Complex.Gamma (s + (M : ℂ)) = (∏ k ∈ Finset.range M, (s + (k : ℂ))) * Complex.Gamma s := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM : s + (M : ℂ) ≠ 0 := hs M (Nat.lt_succ_self M)
    have ih' := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one (s + (M : ℂ)) hM, ih',
      Finset.prod_range_succ]
    ring

private lemma exists_Gamma_vertical_bound {c₁ c₂ β : ℝ} (hc : c₁ ≤ c₂)
    (hno : ∀ n : ℕ, ∀ x ∈ Icc c₁ c₂, x ≠ -(n : ℝ)) (hβ : β < Real.pi / 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Icc c₁ c₂, ∀ y : ℝ,
        ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K * Real.exp (-β * |y|) := by
  let M : ℕ := Nat.ceil (max 0 (1 - c₁))
  have hM_pos : 0 < c₁ + (M : ℝ) := by
    have h1 : 1 - c₁ ≤ (M : ℝ) := (le_max_right 0 (1 - c₁)).trans (Nat.le_ceil _)
    linarith
  let F : ℝ → ℝ := fun x => ∏ k ∈ Finset.range M, |x + (k : ℝ)|
  have hF_cont : ContinuousOn F (Icc c₁ c₂) := by
    refine Continuous.continuousOn ?_
    refine continuous_finsetProd _ fun k _ => ?_
    fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc) hF_cont
  have hδ_pos : 0 < F x₀ := by
    apply Finset.prod_pos
    intro k _
    refine abs_pos.mpr ?_
    intro hzero
    apply hno k x₀ hx₀_mem
    linarith
  let N : ℕ := Nat.ceil (max 0 (c₂ + (M : ℝ) + 1))
  have hN_gt : c₂ + (M : ℝ) < (N : ℝ) + 1 / 2 := by
    have h1 : c₂ + (M : ℝ) + 1 ≤ (N : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    linarith
  have hGamma_cont : ContinuousOn Real.Gamma (Icc (c₁ + (M : ℝ)) (c₂ + (M : ℝ))) := by
    refine Real.differentiableOn_Gamma_Ioi.continuousOn.mono ?_
    intro t ht
    exact lt_of_lt_of_le hM_pos ht.1
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : c₁ + (M : ℝ) ≤ c₂ + (M : ℝ)))
      hGamma_cont
  set G₀ : ℝ := Real.Gamma t₀
  have hG₀_pos : 0 < G₀ := Real.Gamma_pos_of_pos (lt_of_lt_of_le hM_pos ht₀_mem.1)
  set ε : ℝ := Real.pi / 2 - β
  have hε : 0 < ε := sub_pos.mpr hβ
  set Cpoly : ℝ := ((N.factorial : ℝ) / ε ^ N) * Real.exp (ε * ((N : ℝ) + 1 / 2))
  have hCpoly_nn : 0 ≤ Cpoly := by positivity
  set K : ℝ := (F x₀)⁻¹ * (G₀ / Real.Gamma ((N : ℝ) + 1 / 2)) * Cpoly * Real.sqrt (2 * Real.pi)
  have hGN_pos : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨K, by positivity, fun x hx y => ?_⟩
  set s : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hs_ne : ∀ k < M, s + (k : ℂ) ≠ 0 := by
    intro k _ hzero
    have hre : (s + (k : ℂ)).re = 0 := by rw [hzero]; simp
    have hre' : (s + (k : ℂ)).re = x + (k : ℝ) := by simp [s]
    apply hno k x hx
    linarith
  have hprod_ge : F x₀ ≤ ‖∏ k ∈ Finset.range M, (s + (k : ℂ))‖ := by
    rw [norm_prod]
    calc
      F x₀ ≤ F x := hx₀_min hx
      _ = ∏ k ∈ Finset.range M, |x + (k : ℝ)| := rfl
      _ ≤ ∏ k ∈ Finset.range M, ‖s + (k : ℂ)‖ := by
        apply Finset.prod_le_prod
        · intro k _; exact abs_nonneg _
        · intro k _
          have hre : (s + (k : ℂ)).re = x + (k : ℝ) := by simp [s]
          rw [← hre]
          exact Complex.abs_re_le_norm (s + (k : ℂ))
  have hshift_le : ‖Complex.Gamma s‖ ≤ (F x₀)⁻¹ * ‖Complex.Gamma (s + (M : ℂ))‖ := by
    have hGeq := Gamma_add_nat_eq_prod_mul s M hs_ne
    have hnorm_eq : ‖Complex.Gamma (s + (M : ℂ))‖ =
        ‖∏ k ∈ Finset.range M, (s + (k : ℂ))‖ * ‖Complex.Gamma s‖ := by
      rw [hGeq, norm_mul]
    have hmul : F x₀ * ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + (M : ℂ))‖ := by
      rw [hnorm_eq]
      exact mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
    calc
      ‖Complex.Gamma s‖ = (F x₀)⁻¹ * (F x₀ * ‖Complex.Gamma s‖) := by
        field_simp [hδ_pos.ne']
      _ ≤ (F x₀)⁻¹ * ‖Complex.Gamma (s + (M : ℂ))‖ := by
        exact mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
  have hxM_pos : 0 < x + (M : ℝ) := by linarith [hx.1]
  have hxM_lt : x + (M : ℝ) < (N : ℝ) + 1 / 2 := by linarith [hx.2]
  have hsM_eq : s + (M : ℂ) = ((x + (M : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    simp only [s, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  have hGxM_le : Real.Gamma (x + (M : ℝ)) ≤ G₀ :=
    ht₀_max ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbeta_bound := norm_Gamma_le_of_pos_lt N hxM_pos hxM_lt y
  have hhalf_bound := norm_Gamma_nat_add_half_le N y
  have hpoly_bound :
      ((N : ℝ) + 1 / 2 + |y|) ^ N * Real.exp (-(Real.pi / 2) * |y|) ≤
        Cpoly * Real.exp (-β * |y|) := by
    set u : ℝ := ε * ((N : ℝ) + 1 / 2 + |y|)
    have hu_nn : 0 ≤ u := by positivity
    have hfac : u ^ N / (N.factorial : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu_nn N
    have hpow_le : ((N : ℝ) + 1 / 2 + |y|) ^ N ≤
        ((N.factorial : ℝ) / ε ^ N) * Real.exp u := by
      have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
      have hεN_pos : 0 < ε ^ N := pow_pos hε N
      have hu_pow : u ^ N = ε ^ N * ((N : ℝ) + 1 / 2 + |y|) ^ N := mul_pow ε _ N
      rw [hu_pow] at hfac
      have h1 : ε ^ N * ((N : ℝ) + 1 / 2 + |y|) ^ N ≤ (N.factorial : ℝ) * Real.exp u := by
        linarith [(div_le_iff₀ hfac_pos).mp hfac]
      rw [div_mul_eq_mul_div, le_div_iff₀' hεN_pos]
      linarith
    have hexp_split : Real.exp u * Real.exp (-(Real.pi / 2) * |y|) =
        Real.exp (ε * ((N : ℝ) + 1 / 2)) * Real.exp (-β * |y|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [u, ε]
      ring
    calc
      ((N : ℝ) + 1 / 2 + |y|) ^ N * Real.exp (-(Real.pi / 2) * |y|)
          ≤ (((N.factorial : ℝ) / ε ^ N) * Real.exp u) * Real.exp (-(Real.pi / 2) * |y|) := by
            exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = ((N.factorial : ℝ) / ε ^ N) * (Real.exp u * Real.exp (-(Real.pi / 2) * |y|)) := by ring
      _ = Cpoly * Real.exp (-β * |y|) := by
            rw [hexp_split]
            simp only [Cpoly]
            ring
  calc
    ‖Complex.Gamma s‖ ≤ (F x₀)⁻¹ * ‖Complex.Gamma (s + (M : ℂ))‖ := hshift_le
    _ = (F x₀)⁻¹ * ‖Complex.Gamma (((x + (M : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
          rw [hsM_eq]
    _ ≤ (F x₀)⁻¹ * ((Real.Gamma (x + (M : ℝ)) / Real.Gamma ((N : ℝ) + 1 / 2)) *
          ‖Complex.Gamma ((N : ℂ) + 1 / 2 + (y : ℂ) * Complex.I)‖) := by
          exact mul_le_mul_of_nonneg_left hbeta_bound (inv_nonneg.mpr hδ_pos.le)
    _ ≤ (F x₀)⁻¹ * ((G₀ / Real.Gamma ((N : ℝ) + 1 / 2)) *
          (((N : ℝ) + 1 / 2 + |y|) ^ N * Real.sqrt (2 * Real.pi) *
            Real.exp (-(Real.pi / 2) * |y|))) := by
          gcongr
    _ = (F x₀)⁻¹ * (G₀ / Real.Gamma ((N : ℝ) + 1 / 2)) * Real.sqrt (2 * Real.pi) *
          (((N : ℝ) + 1 / 2 + |y|) ^ N * Real.exp (-(Real.pi / 2) * |y|)) := by ring
    _ ≤ (F x₀)⁻¹ * (G₀ / Real.Gamma ((N : ℝ) + 1 / 2)) * Real.sqrt (2 * Real.pi) *
          (Cpoly * Real.exp (-β * |y|)) := by
          gcongr
    _ = K * Real.exp (-β * |y|) := by
          simp only [K]
          ring

private lemma integrable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun y : ℝ => Real.exp (-γ * |y|)) volume := by
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-γ * |y|)) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [abs_of_pos (mem_Ioi.mp hy)]
  have h2 : IntegrableOn (fun y : ℝ => Real.exp (-γ * |y|)) (Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hγ 0).congr_fun ?_ measurableSet_Iic
    intro y hy
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp hy)]
    ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

private lemma mellinInv_eq_of_differentiableOn_strip {a b c₁ c₂ M γ : ℝ} {g : ℂ → ℂ}
    (ha₁ : a < c₁) (hc : c₁ ≤ c₂) (hb₂ : c₂ < b)
    (hg : DifferentiableOn ℂ g (OMA.S_mo_153104.verticalStrip a b))
    (_hM : 0 ≤ M) (hγ : 0 < γ)
    (hbound : ∀ s : ℂ, c₁ ≤ s.re → s.re ≤ c₂ → ‖g s‖ ≤ M * Real.exp (-γ * |s.im|))
    {x : ℝ} (hx : 0 < x) :
    mellinInv c₁ g x = mellinInv c₂ g x := by
  let h : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) * g s
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hh_diff : DifferentiableOn ℂ h (OMA.S_mo_153104.verticalStrip a b) := by
    refine DifferentiableOn.mul ?_ hg
    intro s _
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (-z)) s := by
      have hcpow : (fun z : ℂ => (x : ℂ) ^ (-z)) = fun z => Complex.exp (Complex.log (x : ℂ) * (-z)) := by
        ext z
        rw [Complex.cpow_def_of_ne_zero hxC]
      rw [hcpow]
      fun_prop
    exact h1.differentiableWithinAt
  have hnorm_h : ∀ s : ℂ, c₁ ≤ s.re → s.re ≤ c₂ →
      ‖h s‖ ≤ max (x ^ (-c₁)) (x ^ (-c₂)) * M * Real.exp (-γ * |s.im|) := by
    intro s hs1 hs2
    have hpow_norm : ‖(x : ℂ) ^ (-s)‖ = x ^ (-s.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
    have hpow_le : x ^ (-s.re) ≤ max (x ^ (-c₁)) (x ^ (-c₂)) := by
      rcases le_or_gt 1 x with hx1 | hx1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith)) (le_max_right _ _)
    calc
      ‖h s‖ = ‖(x : ℂ) ^ (-s)‖ * ‖g s‖ := norm_mul _ _
      _ = x ^ (-s.re) * ‖g s‖ := by rw [hpow_norm]
      _ ≤ max (x ^ (-c₁)) (x ^ (-c₂)) * (M * Real.exp (-γ * |s.im|)) := by
            exact mul_le_mul hpow_le (hbound s hs1 hs2) (norm_nonneg _) (by positivity)
      _ = max (x ^ (-c₁)) (x ^ (-c₂)) * M * Real.exp (-γ * |s.im|) := by ring
  have hVertInt : ∀ d : ℝ, c₁ ≤ d → d ≤ c₂ →
      Integrable (fun y : ℝ => h ((d : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro d hd1 hd2
    have hcont : Continuous (fun y : ℝ => h ((d : ℂ) + (y : ℂ) * Complex.I)) := by
      refine hh_diff.continuousOn.comp_continuous (by fun_prop) fun y => ?_
      exact ⟨by simp; linarith, by simp; linarith⟩
    refine ((integrable_exp_neg_mul_abs hγ).const_mul (max (x ^ (-c₁)) (x ^ (-c₂)) * M)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have := hnorm_h ((d : ℂ) + (y : ℂ) * Complex.I) (by simpa using hd1) (by simpa using hd2)
    simpa [mul_assoc] using this
  have hInt1 := hVertInt c₁ le_rfl hc
  have hInt2 := hVertInt c₂ hc le_rfl
  have hRect : ∀ R : ℝ,
      Complex.I * ((∫ y : ℝ in (-R)..R, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (-R)..R, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))) =
      (∫ u : ℝ in c₁..c₂, h ((u : ℂ) + (R : ℂ) * Complex.I)) -
        (∫ u : ℝ in c₁..c₂, h ((u : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) := by
    intro R
    set z : ℂ := (c₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set w : ℂ := (c₂ : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = c₁ := by simp [z]
    have hz_im : z.im = -R := by simp [z]
    have hw_re : w.re = c₂ := by simp [w]
    have hw_im : w.im = R := by simp [w]
    have hsub : uIcc z.re w.re ×ℂ uIcc z.im w.im ⊆ OMA.S_mo_153104.verticalStrip a b := by
      intro s hs
      rw [hz_re, hw_re, uIcc_of_le hc] at hs
      exact ⟨lt_of_lt_of_le ha₁ hs.1.1, lt_of_le_of_lt hs.1.2 hb₂⟩
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z w (hh_diff.mono hsub)
    rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
    simp only [smul_eq_mul] at hcauchy
    linear_combination hcauchy
  have hHoriz_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ u : ℝ in c₁..c₂, h ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ =>
        (max (x ^ (-c₁)) (x ^ (-c₂)) * M * (c₂ - c₁)) * Real.exp (-γ * R)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hconst : ∀ u ∈ uIoc c₁ c₂,
          ‖h ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
            max (x ^ (-c₁)) (x ^ (-c₂)) * M * Real.exp (-γ * R) := by
        intro u hu
        rw [uIoc_of_le hc] at hu
        have hb := hnorm_h ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
          (by simpa using hu.1.le) (by simpa using hu.2)
        have him : ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I).im = sgn * R := by simp
        rw [him, abs_mul, hsgn, one_mul, abs_of_nonneg hR] at hb
        exact hb
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hconst
      rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hle
      linarith
    · have h1 : Tendsto (fun R : ℝ => -γ * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith : -γ < 0) tendsto_id
      have h2 : Tendsto (fun R : ℝ => Real.exp (-γ * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (max (x ^ (-c₁)) (x ^ (-c₂)) * M * (c₂ - c₁))
  have hRHS_tendsto :
      Tendsto (fun R : ℝ =>
        (∫ u : ℝ in c₁..c₂, h ((u : ℂ) + (R : ℂ) * Complex.I)) -
        (∫ u : ℝ in c₁..c₂, h ((u : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
    have hpos := hHoriz_tendsto 1 (by norm_num)
    have hneg := hHoriz_tendsto (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at hpos hneg
    simpa using hpos.sub hneg
  have hLHS_tendsto :
      Tendsto (fun R : ℝ =>
        Complex.I * ((∫ y : ℝ in (-R)..R, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ in (-R)..R, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 (Complex.I * ((∫ y : ℝ, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))))) := by
    have ht1 : Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ y : ℝ, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hInt1 tendsto_neg_atTop_atBot tendsto_id
    have ht2 : Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, h ((c₂ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ y : ℝ, h ((c₂ : ℂ) + (y : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hInt2 tendsto_neg_atTop_atBot tendsto_id
    exact (ht2.sub ht1).const_mul Complex.I
  have hLHS_eq : Tendsto (fun R : ℝ =>
      Complex.I * ((∫ y : ℝ in (-R)..R, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (-R)..R, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
    simpa [hRect] using hRHS_tendsto
  have hzero : Complex.I * ((∫ y : ℝ, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, h ((c₁ : ℂ) + (y : ℂ) * Complex.I))) = 0 :=
    tendsto_nhds_unique hLHS_tendsto hLHS_eq
  have hsub_zero : (∫ y : ℝ, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, h ((c₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  have hint_eq : (∫ y : ℝ, h ((c₁ : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ, h ((c₂ : ℂ) + (y : ℂ) * Complex.I)) :=
    (sub_eq_zero.mp hsub_zero).symm
  simp only [mellinInv, smul_eq_mul]
  congr 1

private lemma mellinInv_eq_any {a b c₁ c₂ : ℝ} {g : ℂ → ℂ}
    (ha₁ : a < c₁) (hb₁ : c₁ < b) (ha₂ : a < c₂) (hb₂ : c₂ < b)
    (hg : DifferentiableOn ℂ g (OMA.S_mo_153104.verticalStrip a b))
    (hdecay : ∀ d₁ d₂ : ℝ, a < d₁ → d₁ ≤ d₂ → d₂ < b →
      ∃ M γ : ℝ, 0 ≤ M ∧ 0 < γ ∧
        ∀ s : ℂ, d₁ ≤ s.re → s.re ≤ d₂ → ‖g s‖ ≤ M * Real.exp (-γ * |s.im|))
    {x : ℝ} (hx : 0 < x) :
    mellinInv c₁ g x = mellinInv c₂ g x := by
  rcases le_total c₁ c₂ with hle | hle
  · obtain ⟨M, γ, hM, hγ, hb⟩ := hdecay c₁ c₂ ha₁ hle hb₂
    exact mellinInv_eq_of_differentiableOn_strip ha₁ hle hb₂ hg hM hγ hb hx
  · obtain ⟨M, γ, hM, hγ, hb⟩ := hdecay c₂ c₁ ha₂ hle hb₁
    exact (mellinInv_eq_of_differentiableOn_strip ha₂ hle hb₁ hg hM hγ hb hx).symm

private lemma continuousOn_mellinInv_Ioi {c : ℝ} {g : ℂ → ℂ}
    (hg_int : Complex.VerticalIntegrable g c volume) :
    ContinuousOn (mellinInv c g) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  have hcont_int : ContinuousAt
      (fun x : ℝ => ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * g ((c : ℂ) + (y : ℂ) * Complex.I))
      x₀ := by
    let bound : ℝ → ℝ := fun y => max ((x₀ / 2) ^ (-c)) ((2 * x₀) ^ (-c)) * ‖g ((c : ℂ) + (y : ℂ) * Complex.I)‖
    refine continuousAt_of_dominated
      (bound := bound) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhds (by linarith : x₀ / 2 < x₀) (by linarith : x₀ < 2 * x₀)] with x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hcont_y : Continuous (fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
        have hcomp : (fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) =
            fun y : ℝ => Complex.exp (Complex.log (x : ℂ) * (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
          ext y
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
        rw [hcomp]
        fun_prop
      exact hcont_y.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : x₀ / 2 < x₀) (by linarith : x₀ < 2 * x₀)] with x hx
      refine Eventually.of_forall fun y => ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : (-((c : ℂ) + (y : ℂ) * Complex.I)).re = -c := by simp
      rw [hre]
      have hpow_le : x ^ (-c) ≤ max ((x₀ / 2) ^ (-c)) ((2 * x₀) ^ (-c)) := by
        rcases le_or_gt 0 (-c) with hnc | hnc
        · exact le_trans (Real.rpow_le_rpow hx_pos.le hx.2.le hnc) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hnc.le) (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    · exact hg_int.norm.const_mul _
    · refine Eventually.of_forall fun y => ?_
      refine ContinuousAt.mul ?_ continuousAt_const
      exact Complex.continuousAt_ofReal_cpow_const x₀ _ (Or.inr hx₀_pos.ne')
  have hfull : ContinuousAt (mellinInv c g) x₀ := by
    have hsmul : ContinuousAt (fun x : ℝ => (1 / (2 * Real.pi)) •
        ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
          g ((c : ℂ) + (y : ℂ) * Complex.I)) x₀ :=
      hcont_int.const_smul (1 / (2 * Real.pi))
    have heq : (mellinInv c g) = (fun x : ℝ => (1 / (2 * Real.pi)) •
        ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
          g ((c : ℂ) + (y : ℂ) * Complex.I)) := by
      ext x
      simp only [mellinInv, smul_eq_mul]
    rwa [heq]
  exact hfull.continuousWithinAt

private lemma norm_mellinInv_le {d : ℝ} {g : ℂ → ℂ} {x : ℝ} (hx : 0 < x) :
    ‖mellinInv d g x‖ ≤
      ((1 / (2 * Real.pi)) * ∫ y : ℝ, ‖g ((d : ℂ) + (y : ℂ) * Complex.I)‖) * x ^ (-d) := by
  have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  rw [mellinInv, norm_smul, Real.norm_of_nonneg hpi]
  have hnorm_int :
      ‖∫ y : ℝ, (x : ℂ) ^ (-((d : ℂ) + (y : ℂ) * Complex.I)) • g ((d : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        x ^ (-d) * ∫ y : ℝ, ‖g ((d : ℂ) + (y : ℂ) * Complex.I)‖ := by
    calc
      ‖∫ y : ℝ, (x : ℂ) ^ (-((d : ℂ) + (y : ℂ) * Complex.I)) • g ((d : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ y : ℝ, ‖(x : ℂ) ^ (-((d : ℂ) + (y : ℂ) * Complex.I)) • g ((d : ℂ) + (y : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ y : ℝ, x ^ (-d) * ‖g ((d : ℂ) + (y : ℂ) * Complex.I)‖ := by
            congr 1; ext y
            rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
            simp
      _ = x ^ (-d) * ∫ y : ℝ, ‖g ((d : ℂ) + (y : ℂ) * Complex.I)‖ :=
            integral_const_mul _ _
  calc
    1 / (2 * Real.pi) *
        ‖∫ y : ℝ, (x : ℂ) ^ (-((d : ℂ) + (y : ℂ) * Complex.I)) • g ((d : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ 1 / (2 * Real.pi) * (x ^ (-d) * ∫ y : ℝ, ‖g ((d : ℂ) + (y : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_left hnorm_int hpi
    _ = ((1 / (2 * Real.pi)) * ∫ y : ℝ, ‖g ((d : ℂ) + (y : ℂ) * Complex.I)‖) * x ^ (-d) := by ring

end OMA_mo_153104_proof

open MeasureTheory Set Filter Topology Asymptotics OMA_mo_153104_proof

theorem OMA.solution : type_of% @OMA.S_mo_153104.main := by
  intro a b α C φ hab hno hα hφ_diff hφ_bound c hac hcb σ haσ hσb
  let g : ℂ → ℂ := fun s => Complex.Gamma s * φ s
  let f : ℝ → ℂ := mellinInv c g
  have hC_nn : 0 ≤ C := by
    have hmid : ((a + b) / 2 : ℂ) ∈ OMA.S_mo_153104.verticalStrip a b := by
      exact ⟨by simp; linarith, by simp; linarith⟩
    have hb := hφ_bound _ hmid
    have hexp_pos : 0 < Real.exp (α * |(((a + b) / 2 : ℂ)).im|) := Real.exp_pos _
    nlinarith [norm_nonneg (φ ((a + b) / 2 : ℂ))]
  have hg_diff : DifferentiableOn ℂ g (OMA.S_mo_153104.verticalStrip a b) := by
    refine DifferentiableOn.mul ?_ hφ_diff
    intro s hs
    refine (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    intro m hm
    apply hno m
    have hre : s.re = -(m : ℝ) := by rw [hm]; simp
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdecay : ∀ d₁ d₂ : ℝ, a < d₁ → d₁ ≤ d₂ → d₂ < b →
      ∃ M γ : ℝ, 0 ≤ M ∧ 0 < γ ∧
        ∀ s : ℂ, d₁ ≤ s.re → s.re ≤ d₂ → ‖g s‖ ≤ M * Real.exp (-γ * |s.im|) := by
    intro d₁ d₂ hd₁ hd hd₂
    set β : ℝ := (α + Real.pi / 2) / 2
    have hβ_lt : β < Real.pi / 2 := by simp only [β]; linarith
    have hγ_pos : 0 < β - α := by simp only [β]; linarith
    have hno_sub : ∀ n : ℕ, ∀ x ∈ Icc d₁ d₂, x ≠ -(n : ℝ) := by
      intro n x hx hxn
      apply hno n
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨K, hK_nn, hK_bound⟩ := exists_Gamma_vertical_bound hd hno_sub hβ_lt
    refine ⟨K * C, β - α, mul_nonneg hK_nn hC_nn, hγ_pos, fun s hs1 hs2 => ?_⟩
    have hs_mem : s ∈ OMA.S_mo_153104.verticalStrip a b :=
      ⟨lt_of_lt_of_le hd₁ hs1, lt_of_le_of_lt hs2 hd₂⟩
    have hG_s : ‖Complex.Gamma s‖ ≤ K * Real.exp (-β * |s.im|) := by
      have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
      simpa [← hs_eq] using hK_bound s.re ⟨hs1, hs2⟩ s.im
    have hφ_s := hφ_bound s hs_mem
    calc
      ‖g s‖ = ‖Complex.Gamma s‖ * ‖φ s‖ := norm_mul _ _
      _ ≤ (K * Real.exp (-β * |s.im|)) * (C * Real.exp (α * |s.im|)) := by
            exact mul_le_mul hG_s hφ_s (norm_nonneg _) (by positivity)
      _ = K * C * (Real.exp (-β * |s.im|) * Real.exp (α * |s.im|)) := by ring
      _ = K * C * Real.exp (-(β - α) * |s.im|) := by
            rw [← Real.exp_add]
            congr 2
            ring
  have hg_vert : ∀ d : ℝ, a < d → d < b → Complex.VerticalIntegrable g d volume := by
    intro d had hdb
    obtain ⟨M, γ, hM, hγ, hb⟩ := hdecay d d had le_rfl hdb
    have hcont : Continuous (fun y : ℝ => g ((d : ℂ) + (y : ℂ) * Complex.I)) := by
      refine hg_diff.continuousOn.comp_continuous (by fun_prop) fun y => ?_
      exact ⟨by simp; linarith, by simp; linarith⟩
    refine ((integrable_exp_neg_mul_abs hγ).const_mul M).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simpa using hb ((d : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
  have hf_cont : ContinuousOn f (Ioi 0) := continuousOn_mellinInv_Ioi (hg_vert c hac hcb)
  have hf_loc : LocallyIntegrableOn f (Ioi 0) volume := hf_cont.locallyIntegrableOn measurableSet_Ioi
  set c₁ : ℝ := (a + σ) / 2
  set c₂ : ℝ := (σ + b) / 2
  have ha₁ : a < c₁ := by simp only [c₁]; linarith
  have h₁σ : c₁ < σ := by simp only [c₁]; linarith
  have h₁b : c₁ < b := by simp only [c₁]; linarith
  have ha₂ : a < c₂ := by simp only [c₂]; linarith
  have hσ₂ : σ < c₂ := by simp only [c₂]; linarith
  have h₂b : c₂ < b := by simp only [c₂]; linarith
  have hf_top : f =O[atTop] (fun x : ℝ => x ^ (-c₂)) := by
    refine IsBigO.of_bound ((1 / (2 * Real.pi)) * ∫ y : ℝ, ‖g ((c₂ : ℂ) + (y : ℂ) * Complex.I)‖) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show f x = mellinInv c₂ g x from mellinInv_eq_any hac hcb ha₂ h₂b hg_diff hdecay hx,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact norm_mellinInv_le hx
  have hf_bot : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-c₁)) := by
    refine IsBigO.of_bound ((1 / (2 * Real.pi)) * ∫ y : ℝ, ‖g ((c₁ : ℂ) + (y : ℂ) * Complex.I)‖) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    rw [show f x = mellinInv c₁ g x from mellinInv_eq_any hac hcb ha₁ h₁b hg_diff hdecay hx_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    exact norm_mellinInv_le hx_pos
  have hmellin : MellinConvergent f (σ : ℂ) :=
    mellinConvergent_of_isBigO_rpow hf_loc hf_top (by simpa using hσ₂) hf_bot (by simpa using h₁σ)
  rw [MellinConvergent,
    mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hf_loc.aestronglyMeasurable] at hmellin
  have hcomm : (fun x : ℝ => ‖f x‖ * x ^ (σ - 1)) = (fun t : ℝ => t ^ (σ - 1) * ‖f t‖) := by
    ext x; ring
  change IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (σ - 1)) (Ioi 0) volume
  rw [hcomm]
  simpa only [Complex.ofReal_re] using hmellin
