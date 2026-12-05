import OMAStatements.S_mo_513723

/-!
All-order asymptotics of a sum of sine powers (MathOverflow 513723).

Structure of the proof:
1. Exact cosine-Beta identity expressing `gammaMoment j x` as a compact cosine moment integral,
   proved via a one-step integration by parts recurrence, Cauchy-Goursat rectangle shift,
   and Fourier uniqueness on `AddCircle 1`.
2. Real Morse change of variables `phi(t)^2 / 2 = -log(cos(pi * t))` and all-order Laplace
   expansion, simultaneously yielding the asymptotic expansion of `gammaMoment j x` (defining
   `A k j`) and the central moments in `center A m n J`.
3. Central cut-off integral expansion using an even smooth bump function `chi`.
4. Poisson summation on the central sum via `p`-fold integration by parts and an inductive
   `L^1` derivative bound for `chi(t) * exp(x * Phi(t))`.
5. Endpoint Taylor expansion of `Real.sinc(z)^(m*i)` and tail bounds, assembling the final bound.
-/

namespace Mo513723Proof

open scoped Topology Real BigOperators FourierTransform
open Filter Set MeasureTheory Complex OMA.S_mo_513723

/-! ## Part 1: Exact Cosine-Beta Identity and Integral Representation of `gammaMoment` -/

private noncomputable def cosExpInt (a : ℝ) (b : ℂ) : ℂ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
    ((Real.cos θ ^ a : ℝ) : ℂ) * Complex.exp (2 * b * (θ : ℂ))

private noncomputable def gammaRatio (a : ℝ) (b : ℂ) : ℂ :=
  cosExpInt a b *
    Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) + Complex.I * b) *
    Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * b)

private lemma cos_nonneg_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩

private lemma cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩

private lemma continuousOn_cos_rpow {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun θ : ℝ => Real.cos θ ^ a) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
  refine ContinuousOn.rpow_const Real.continuous_cos.continuousOn ?_
  intro _ _
  right
  exact ha.le

private lemma cosExpInt_recurrence {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * b) * cosExpInt a (b + Complex.I) =
      (((a / 2 : ℝ) : ℂ) + Complex.I * b) * cosExpInt a b := by
  let F : ℝ → ℂ := fun θ =>
    ((Real.cos θ ^ (a + 1) : ℝ) : ℂ) * Complex.exp ((2 * b + Complex.I) * (θ : ℂ))
  let F' : ℝ → ℂ := fun θ =>
    ((Real.cos θ ^ a : ℝ) : ℂ) *
      ((b + ((a / 2 + 1 : ℝ) : ℂ) * Complex.I) * Complex.exp (2 * (b + Complex.I) * (θ : ℂ)) +
       (b - ((a / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (2 * b * (θ : ℂ)))
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hF_cont : ContinuousOn F (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_cos_rpow (by linarith : 0 < a + 1))).mul ?_
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hF'_cont : ContinuousOn F' (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_cos_rpow ha)).mul ?_
    refine Continuous.continuousOn ?_
    fun_prop
  have hF_deriv : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ := cos_pos_of_mem_Ioo hθ
    have h1 : HasDerivAt (fun t : ℝ => Real.cos t ^ (a + 1))
        ((a + 1) * Real.cos θ ^ ((a + 1) - 1) * (-Real.sin θ)) θ :=
      ((Real.hasDerivAt_cos θ).rpow_const (p := a + 1) (Or.inl hcos_pos.ne')).congr_deriv (by ring)
    have h1c : HasDerivAt (fun t : ℝ => ((Real.cos t ^ (a + 1) : ℝ) : ℂ))
        ((((a + 1) * Real.cos θ ^ a * (-Real.sin θ) : ℝ) : ℂ)) θ := by
      have h1' : HasDerivAt (fun t : ℝ => Real.cos t ^ (a + 1))
          ((a + 1) * Real.cos θ ^ a * (-Real.sin θ)) θ := by
        simpa only [add_sub_cancel_right] using h1
      exact h1'.ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((2 * b + Complex.I) * (t : ℂ)))
        ((2 * b + Complex.I) * Complex.exp ((2 * b + Complex.I) * (θ : ℂ))) θ := by
      have hlin : HasDerivAt (fun t : ℝ => (2 * b + Complex.I) * (t : ℂ))
          (2 * b + Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * b + Complex.I)
      simpa only [mul_comm] using hlin.cexp
    have hprod := h1c.mul h2
    refine hprod.congr_deriv ?_
    have hpow : Real.cos θ ^ (a + 1) = Real.cos θ ^ a * Real.cos θ := by
      rw [Real.rpow_add hcos_pos, Real.rpow_one]
    have hcos_e : Complex.cos (θ : ℂ) =
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := rfl
    have hsin_e : Complex.sin (θ : ℂ) =
        (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.I / 2 := rfl
    have hexp1 : Complex.exp ((2 * b + Complex.I) * (θ : ℂ)) *
        Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (2 * (b + Complex.I) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have hexp2 : Complex.exp ((2 * b + Complex.I) * (θ : ℂ)) *
        Complex.exp (-(θ : ℂ) * Complex.I) =
        Complex.exp (2 * b * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    dsimp only [F']
    rw [hpow]
    push_cast
    rw [hcos_e, hsin_e]
    calc
      ((a : ℂ) + 1) * (Real.cos θ ^ a : ℝ) *
          (-((Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.I / 2)) *
          Complex.exp ((2 * b + Complex.I) * (θ : ℂ)) +
        (Real.cos θ ^ a : ℝ) *
          ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2) *
          ((2 * b + Complex.I) * Complex.exp ((2 * b + Complex.I) * (θ : ℂ)))
        = (Real.cos θ ^ a : ℝ) *
          ((b + ((a : ℂ) / 2 + 1) * Complex.I) *
              (Complex.exp ((2 * b + Complex.I) * (θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (b - (a : ℂ) / 2 * Complex.I) *
              (Complex.exp ((2 * b + Complex.I) * (θ : ℂ)) * Complex.exp (-(θ : ℂ) * Complex.I))) := by
          ring
      _ = (Real.cos θ ^ a : ℝ) *
          ((b + ((a : ℂ) / 2 + 1) * Complex.I) * Complex.exp (2 * (b + Complex.I) * (θ : ℂ)) +
            (b - (a : ℂ) / 2 * Complex.I) * Complex.exp (2 * b * (θ : ℂ))) := by
          rw [hexp1, hexp2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hF_cont hF_deriv
    (hF'_cont.intervalIntegrable_of_Icc hle)
  have hF_hi : F (Real.pi / 2) = 0 := by
    simp only [F, Real.cos_pi_div_two, Real.zero_rpow (by linarith : a + 1 ≠ 0),
      Complex.ofReal_zero, zero_mul]
  have hF_lo : F (-Real.pi / 2) = 0 := by
    have hcos_neg : Real.cos (-Real.pi / 2) = 0 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp only [F, hcos_neg, Real.zero_rpow (by linarith : a + 1 ≠ 0),
      Complex.ofReal_zero, zero_mul]
  have hint0 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' θ = 0 := by
    rw [hftc, hF_hi, hF_lo, sub_self]
  have hint_split : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' θ =
      (b + ((a / 2 + 1 : ℝ) : ℂ) * Complex.I) * cosExpInt a (b + Complex.I) +
      (b - ((a / 2 : ℝ) : ℂ) * Complex.I) * cosExpInt a b := by
    have hi1 : IntervalIntegrable (fun θ =>
        (b + ((a / 2 + 1 : ℝ) : ℂ) * Complex.I) *
          (((Real.cos θ ^ a : ℝ) : ℂ) * Complex.exp (2 * (b + Complex.I) * (θ : ℂ))))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_cos_rpow ha)).mul ?_)
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hi2 : IntervalIntegrable (fun θ =>
        (b - ((a / 2 : ℝ) : ℂ) * Complex.I) *
          (((Real.cos θ ^ a : ℝ) : ℂ) * Complex.exp (2 * b * (θ : ℂ))))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_cos_rpow ha)).mul ?_)
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hrew : ∀ θ, F' θ =
        (b + ((a / 2 + 1 : ℝ) : ℂ) * Complex.I) *
          (((Real.cos θ ^ a : ℝ) : ℂ) * Complex.exp (2 * (b + Complex.I) * (θ : ℂ))) +
        (b - ((a / 2 : ℝ) : ℂ) * Complex.I) *
          (((Real.cos θ ^ a : ℝ) : ℂ) * Complex.exp (2 * b * (θ : ℂ))) := by
      intro θ; dsimp only [F']; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hint_split] at hint0
  have hmul : -Complex.I *
      ((b + ((a / 2 + 1 : ℝ) : ℂ) * Complex.I) * cosExpInt a (b + Complex.I) +
       (b - ((a / 2 : ℝ) : ℂ) * Complex.I) * cosExpInt a b) = 0 := by
    rw [hint0, mul_zero]
  linear_combination hmul +
    (((a / 2 + 1 : ℝ) : ℂ) * cosExpInt a (b + Complex.I) -
      ((a / 2 : ℝ) : ℂ) * cosExpInt a b) * Complex.I_sq

private lemma gammaRatio_add_I {a : ℝ} (ha : 0 < a) (t : ℝ) :
    gammaRatio a ((t : ℂ) + Complex.I) = gammaRatio a (t : ℂ) := by
  unfold gammaRatio
  have h1 : (((a / 2 + 1 : ℝ) : ℂ) + Complex.I * ((t : ℂ) + Complex.I)) =
      (((a / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
    push_cast
    linear_combination Complex.I_sq
  have h2 : (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * ((t : ℂ) + Complex.I)) =
      ((((a / 2 + 1 : ℝ) : ℂ) - Complex.I * (t : ℂ)) + 1) := by
    push_cast
    linear_combination -Complex.I_sq
  have h3 : (((a / 2 + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) =
      ((((a / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) + 1) := by
    push_cast; ring
  have hne1 : (((a / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_zero, add_zero, zero_re] at hre
    linarith
  have hne2 : (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * (t : ℂ)) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_zero, zero_re] at hre
    linarith
  rw [h1, h2, h3, Complex.Gamma_add_one _ hne1, Complex.Gamma_add_one _ hne2]
  have hrec := cosExpInt_recurrence ha (t : ℂ)
  linear_combination
    hrec * Complex.Gamma (((a / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
      Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * (t : ℂ))

private lemma differentiable_cosExpInt {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (cosExpInt a) := by
  intro z
  let F : ℂ → ℝ → ℂ := fun w θ =>
    ((Real.cos θ ^ a : ℝ) : ℂ) * Complex.exp (2 * w * (θ : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w θ =>
    ((Real.cos θ ^ a : ℝ) : ℂ) * (2 * (θ : ℂ) * Complex.exp (2 * w * (θ : ℂ)))
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let B : ℝ := Real.pi * Real.exp (Real.pi * (‖z‖ + 1))
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := -Real.pi / 2) (b := Real.pi / 2)
    (F := F) (F' := F') (x₀ := z) (s := Metric.ball z 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => by
      have hc : ContinuousOn (F w) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
        refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_cos_rpow ha)).mul ?_
        exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      rw [Set.uIoc_of_le hle]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      have hc : ContinuousOn (F z) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
        refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_cos_rpow ha)).mul ?_
        exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      exact hc.intervalIntegrable_of_Icc hle)
    (by
      have hc : ContinuousOn (F' z) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
        refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_cos_rpow ha)).mul ?_
        exact Continuous.continuousOn (by fun_prop)
      rw [Set.uIoc_of_le hle]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun θ hθ w hw => by
      rw [Set.uIoc_of_le hle] at hθ
      have hθ_Icc : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
      have hθ_abs : |θ| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hθ_Icc.1], hθ_Icc.2⟩
      have hcos_le : |Real.cos θ ^ a| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (cos_nonneg_of_mem_Icc hθ_Icc) a)]
        exact Real.rpow_le_one (cos_nonneg_of_mem_Icc hθ_Icc) (Real.cos_le_one θ) ha.le
      have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
        have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 + ‖z‖ := by linarith
          _ = ‖z‖ + 1 := by ring
      have hre_le : (2 * w * (θ : ℂ)).re ≤ Real.pi * (‖z‖ + 1) := by
        calc (2 * w * (θ : ℂ)).re ≤ ‖2 * w * (θ : ℂ)‖ := Complex.re_le_norm _
          _ = 2 * ‖w‖ * |θ| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            norm_num
          _ ≤ 2 * (‖z‖ + 1) * (Real.pi / 2) := by
            have : 0 ≤ ‖w‖ := norm_nonneg _
            gcongr
          _ = Real.pi * (‖z‖ + 1) := by ring
      dsimp only [F', B]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc |Real.cos θ ^ a| * (2 * |θ| * Real.exp (2 * w * (θ : ℂ)).re)
          ≤ 1 * (2 * (Real.pi / 2) * Real.exp (Real.pi * (‖z‖ + 1))) := by
            gcongr
        _ = Real.pi * Real.exp (Real.pi * (‖z‖ + 1)) := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ w _ => by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun u : ℂ => 2 * u * (θ : ℂ)) (2 * (θ : ℂ)) w := by
        have h := ((hasDerivAt_id w).const_mul (2 : ℂ)).mul_const (θ : ℂ)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      have hexp := hlin.cexp
      have hmul := hexp.const_mul ((Real.cos θ ^ a : ℝ) : ℂ)
      exact hmul.congr_deriv (by ring))
  exact hderiv.2.differentiableAt

private lemma differentiableAt_gammaRatio {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : |z.im| < a / 2 + 1) :
    DifferentiableAt ℂ (gammaRatio a) z := by
  have h1 : DifferentiableAt ℂ (cosExpInt a) z := differentiable_cosExpInt ha z
  have hre_plus : 0 < ((((a / 2 + 1 : ℝ) : ℂ) + Complex.I * z)).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    linarith [(abs_lt.mp hz).2]
  have hre_minus : 0 < ((((a / 2 + 1 : ℝ) : ℂ) - Complex.I * z)).re := by
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_neg_eq_add]
    linarith [(abs_lt.mp hz).1]
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) + Complex.I * w)) z := by
    refine (Complex.differentiableAt_Gamma _ ?_).comp z ?_
    · intro m hm
      have hre := congr_arg Complex.re hm
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · fun_prop
  have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * w)) z := by
    refine (Complex.differentiableAt_Gamma _ ?_).comp z ?_
    · intro m hm
      have hre := congr_arg Complex.re hm
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · fun_prop
  exact (h1.mul h2).mul h3

private lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  unfold Complex.GammaIntegral
  calc ‖∫ x : ℝ in Ioi 0, Real.exp (-x) • (x : ℂ) ^ (s - 1)‖
      ≤ ∫ x : ℝ in Ioi 0, ‖Real.exp (-x) • (x : ℂ) ^ (s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x : ℝ in Ioi 0, Real.exp (-x) * x ^ (s.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp only [sub_re, one_re]

private lemma gammaRatio_strip_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t y : ℝ), y ∈ Icc (0 : ℝ) 1 →
      ‖gammaRatio a ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (Real.pi * |t|) := by
  have hGcont : ContinuousOn Real.Gamma (Icc (a / 2) (a / 2 + 2)) := by
    intro s hs
    refine (Real.differentiableAt_Gamma ?_).continuousAt.continuousWithinAt
    intro m hm
    have : 0 < s := by linarith [hs.1]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hGcont
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨Real.pi * (max M 0) ^ 2, by positivity, fun t y hy => ?_⟩
  have hcos_bound : ‖cosExpInt a ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.pi * Real.exp (Real.pi * |t|) := by
    have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    unfold cosExpInt
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ => ((Real.cos θ ^ a : ℝ) : ℂ) *
        Complex.exp (2 * ((t : ℂ) + (y : ℂ) * Complex.I) * (θ : ℂ)))
      (a := -Real.pi / 2) (b := Real.pi / 2) (C := Real.exp (Real.pi * |t|))
      (fun θ hθ => by
        rw [Set.uIoc_of_le hle] at hθ
        have hθ_Icc : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
        have hθ_abs : |θ| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hθ_Icc.1], hθ_Icc.2⟩
        have hcos_le : |Real.cos θ ^ a| ≤ 1 := by
          rw [abs_of_nonneg (Real.rpow_nonneg (cos_nonneg_of_mem_Icc hθ_Icc) a)]
          exact Real.rpow_le_one (cos_nonneg_of_mem_Icc hθ_Icc) (Real.cos_le_one θ) ha.le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (2 * ((t : ℂ) + (y : ℂ) * Complex.I) * (θ : ℂ)).re = 2 * t * θ := by
          simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
        rw [hre]
        have h2tθ : 2 * t * θ ≤ Real.pi * |t| := by
          calc 2 * t * θ ≤ |2 * t * θ| := le_abs_self _
            _ = 2 * |t| * |θ| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |t| * (Real.pi / 2) := by
              have := abs_nonneg t; nlinarith
            _ = Real.pi * |t| := by ring
        calc |Real.cos θ ^ a| * Real.exp (2 * t * θ)
            ≤ 1 * Real.exp (Real.pi * |t|) := by gcongr
          _ = Real.exp (Real.pi * |t|) := one_mul _)
    have hlen : |Real.pi / 2 - (-Real.pi / 2)| = Real.pi := by
      rw [show Real.pi / 2 - (-Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [hlen] at hbd
    exact hbd.trans_eq (mul_comm _ _)
  have hre1 : ((((a / 2 + 1 : ℝ) : ℂ) + Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))).re =
      a / 2 + 1 - y := by
    simp [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hre2 : ((((a / 2 + 1 : ℝ) : ℂ) - Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))).re =
      a / 2 + 1 + y := by
    simp [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  have hG1 : ‖Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) + Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      max M 0 := by
    have hpos : 0 < ((((a / 2 + 1 : ℝ) : ℂ) + Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))).re := by
      rw [hre1]; linarith [hy.2]
    calc _ ≤ Real.Gamma (a / 2 + 1 - y) := by
            simpa only [hre1] using norm_Gamma_le_real_Gamma hpos
      _ ≤ ‖Real.Gamma (a / 2 + 1 - y)‖ := le_abs_self _
      _ ≤ M := hM (a / 2 + 1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      _ ≤ max M 0 := le_max_left _ _
  have hG2 : ‖Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      max M 0 := by
    have hpos : 0 < ((((a / 2 + 1 : ℝ) : ℂ) - Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))).re := by
      rw [hre2]; linarith [hy.1]
    calc _ ≤ Real.Gamma (a / 2 + 1 + y) := by
            simpa only [hre2] using norm_Gamma_le_real_Gamma hpos
      _ ≤ ‖Real.Gamma (a / 2 + 1 + y)‖ := le_abs_self _
      _ ≤ M := hM (a / 2 + 1 + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      _ ≤ max M 0 := le_max_left _ _
  unfold gammaRatio
  rw [norm_mul, norm_mul]
  calc ‖cosExpInt a ((t : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) + Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))‖ *
        ‖Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ) - Complex.I * ((t : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ (Real.pi * Real.exp (Real.pi * |t|)) * (max M 0) * (max M 0) := by
        gcongr
    _ = Real.pi * (max M 0) ^ 2 * Real.exp (Real.pi * |t|) := by ring

private lemma gammaRatio_fourier_eq_zero {a : ℝ} (ha : 0 < a) {n : ℤ} (hn : n ≠ 0) :
    ∫ y in (0 : ℝ)..1,
      gammaRatio a ((y : ℂ) * Complex.I) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) = 0 := by
  let g : ℂ → ℂ := fun z => gammaRatio a z * Complex.exp (-2 * (Real.pi : ℂ) * (n : ℂ) * z)
  have hg_shift : ∀ T : ℝ,
      ∫ y in (0 : ℝ)..1, g ((y : ℂ) * Complex.I) =
        ∫ y in (0 : ℝ)..1, g ((T : ℂ) + (y : ℂ) * Complex.I) := by
    intro T
    have hdiff : ∀ z : ℂ, |z.im| < a / 2 + 1 → DifferentiableAt ℂ g z := fun z hz =>
      (differentiableAt_gammaRatio ha hz).mul (by fun_prop)
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g (0 : ℂ) ((T : ℂ) + Complex.I) ∅ countable_empty
      (by
        intro z hz
        have him : z.im ∈ uIcc (0 : ℝ) 1 := by
          simpa [Complex.reProdIm] using hz.2
        rw [uIcc_of_le (zero_le_one' ℝ)] at him
        have habs : |z.im| < a / 2 + 1 := by
          rw [abs_of_nonneg him.1]; linarith [him.2]
        exact (hdiff z habs).continuousAt.continuousWithinAt)
      (by
        intro z hz
        have him : z.im ∈ Ioo (0 : ℝ) 1 := by
          simpa [Complex.reProdIm, min_eq_left (zero_le_one' ℝ),
            max_eq_right (zero_le_one' ℝ)] using hz.1.2
        have habs : |z.im| < a / 2 + 1 := by
          rw [abs_of_nonneg him.1.le]; linarith [him.2]
        exact hdiff z habs)
    simp only [zero_re, zero_im, add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im,
      zero_add, smul_eq_mul] at hrect
    have hhoriz : ∀ x : ℝ, g ((x : ℂ) + (1 : ℝ) * Complex.I) = g ((x : ℂ) + (0 : ℝ) * Complex.I) := by
      intro x
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      dsimp only [g]
      rw [gammaRatio_add_I ha x]
      congr 1
      have harg : -2 * (Real.pi : ℂ) * (n : ℂ) * ((x : ℂ) + Complex.I) =
          -2 * (Real.pi : ℂ) * (n : ℂ) * (x : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hleft : ∀ y : ℝ, g ((0 : ℝ) + (y : ℂ) * Complex.I) = g ((y : ℂ) * Complex.I) := by
      intro y; simp
    simp_rw [hhoriz, hleft] at hrect
    rw [sub_self, zero_add, sub_eq_zero] at hrect
    exact (mul_left_cancel₀ Complex.I_ne_zero hrect).symm
  obtain ⟨C, hC0, hC⟩ := gammaRatio_strip_bound ha
  have hnorm_le : ∀ T : ℝ,
      ‖∫ y in (0 : ℝ)..1, g ((y : ℂ) * Complex.I)‖ ≤
        C * Real.exp (Real.pi * |T| - 2 * Real.pi * (n : ℝ) * T) := by
    intro T
    rw [hg_shift T]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => g ((T : ℂ) + (y : ℂ) * Complex.I))
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (C := C * Real.exp (Real.pi * |T| - 2 * Real.pi * (n : ℝ) * T))
      (fun y hy => by
        rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hy
        have hy_Icc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-2 * (Real.pi : ℂ) * (n : ℂ) * ((T : ℂ) + (y : ℂ) * Complex.I)).re =
            -2 * Real.pi * (n : ℝ) * T := by
          simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
        rw [hre]
        calc ‖gammaRatio a ((T : ℂ) + (y : ℂ) * Complex.I)‖ *
              Real.exp (-2 * Real.pi * (n : ℝ) * T)
            ≤ (C * Real.exp (Real.pi * |T|)) * Real.exp (-2 * Real.pi * (n : ℝ) * T) := by
              gcongr; exact hC T y hy_Icc
          _ = C * Real.exp (Real.pi * |T| - 2 * Real.pi * (n : ℝ) * T) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf)
    simpa only [sub_zero, abs_one, mul_one] using hbd
  have hzero : ‖∫ y in (0 : ℝ)..1, g ((y : ℂ) * Complex.I)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hgt : ∀ M : ℝ, ∃ T : ℝ, Real.pi * |T| - 2 * Real.pi * (n : ℝ) * T ≤ -M := by
      intro M
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        refine ⟨-(max M 0 / Real.pi), ?_⟩
        have hT0 : 0 ≤ max M 0 / Real.pi := div_nonneg (le_max_right _ _) Real.pi_pos.le
        rw [abs_neg, abs_of_nonneg hT0]
        have hcalc : Real.pi * (max M 0 / Real.pi) -
            2 * Real.pi * (n : ℝ) * (-(max M 0 / Real.pi)) =
            (1 + 2 * (n : ℝ)) * max M 0 := by
          field_simp [Real.pi_ne_zero]; ring
        rw [hcalc]
        nlinarith [le_max_left M 0, le_max_right M 0]
      · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        refine ⟨max M 0 / Real.pi, ?_⟩
        have hT0 : 0 ≤ max M 0 / Real.pi := div_nonneg (le_max_right _ _) Real.pi_pos.le
        rw [abs_of_nonneg hT0]
        have hcalc : Real.pi * (max M 0 / Real.pi) -
            2 * Real.pi * (n : ℝ) * (max M 0 / Real.pi) =
            (1 - 2 * (n : ℝ)) * max M 0 := by
          field_simp [Real.pi_ne_zero]
        rw [hcalc]
        nlinarith [le_max_left M 0, le_max_right M 0]
    rcases eq_or_lt_of_le hC0 with rfl | hCpos
    · have h0 := hnorm_le 0
      simp only [zero_mul] at h0
      linarith
    · obtain ⟨T, hT⟩ := hgt (Real.log (C / ε) + 1)
      calc ‖∫ y in (0 : ℝ)..1, g ((y : ℂ) * Complex.I)‖
          ≤ C * Real.exp (Real.pi * |T| - 2 * Real.pi * (n : ℝ) * T) := hnorm_le T
        _ ≤ C * Real.exp (-(Real.log (C / ε) + 1)) := by gcongr
        _ ≤ C * Real.exp (-Real.log (C / ε)) := by gcongr; linarith
        _ = ε := by
            rw [Real.exp_neg, Real.exp_log (div_pos hCpos hε)]
            field_simp [hCpos.ne', hε.ne']
  have hval : ∫ y in (0 : ℝ)..1, g ((y : ℂ) * Complex.I) = 0 := norm_eq_zero.mp hzero
  convert hval using 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  dsimp only [g]
  congr 1; congr 1; ring

private lemma gammaRatio_eq_const {a : ℝ} (ha : 0 < a) (b : ℂ) (hb : |b.im| < a / 2 + 1) :
    gammaRatio a b = gammaRatio a 0 := by
  let f : ℝ → ℂ := fun y => gammaRatio a ((y : ℂ) * Complex.I)
  have hf01 : f 0 = f 1 := by
    dsimp only [f]
    simpa only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] using
      (gammaRatio_add_I ha 0).symm
  have hfcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro y hy
    have habs : |((y : ℂ) * Complex.I).im| < a / 2 + 1 := by
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      rw [abs_of_nonneg hy.1]; linarith [hy.2]
    have hcomp : ContinuousAt (fun t : ℝ => gammaRatio a ((t : ℂ) * Complex.I)) y :=
      ContinuousAt.comp (g := gammaRatio a) (f := fun t : ℝ => (t : ℂ) * Complex.I)
        (differentiableAt_gammaRatio ha habs).continuousAt (by fun_prop)
    exact hcomp.continuousWithinAt
  have h1pos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 f, AddCircle.liftIco_zero_continuous hf01 hfcont⟩
  have hfc_zero : ∀ n : ℤ, n ≠ 0 → fourierCoeff F n = 0 := by
    intro n hn
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add, div_one, one_smul]
    have hcongr : ∫ y in (0 : ℝ)..1, fourier (-n) (y : AddCircle (1 : ℝ)) • F y =
        ∫ y in (0 : ℝ)..1, f y *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) := by
      rw [intervalIntegral.integral_of_le (zero_le_one' ℝ),
        intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have hae : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
          fourier (-n) (y : AddCircle (1 : ℝ)) • F (y : AddCircle (1 : ℝ)) =
          f y * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) := by
        have hlt1 : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)), y ≠ 1 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
            rw [compl_mem_ae_iff]; exact measure_singleton 1
          filter_upwards [this] with y hy _
          exact hy
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hlt1] with y hy hne1
        have hy_Ico : y ∈ Ico (0 : ℝ) (0 + 1) := by
          rw [zero_add]
          exact ⟨hy.1.le, lt_of_le_of_ne hy.2 hne1⟩
        change fourier (-n) (y : AddCircle (1 : ℝ)) • AddCircle.liftIco 1 0 f (y : AddCircle (1 : ℝ)) = _
        rw [AddCircle.liftIco_coe_apply hy_Ico, smul_eq_mul, fourier_coe_apply, mul_comm]
        congr 1; push_cast; congr 1; ring
      exact integral_congr_ae hae
    rw [hcongr]
    exact gammaRatio_fourier_eq_zero ha hn
  have hsumm : Summable (fourierCoeff F) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn =>
      hfc_zero n (by simpa [Finset.mem_singleton] using hn)
  have hF_const : ∀ y ∈ Ico (0 : ℝ) 1, f y = fourierCoeff F 0 := by
    intro y hy
    have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (y : AddCircle (1 : ℝ))
    have hsingle : HasSum (fun i : ℤ => fourierCoeff F i • fourier i (y : AddCircle (1 : ℝ)))
        (fourierCoeff F 0 • fourier 0 (y : AddCircle (1 : ℝ))) := by
      refine hasSum_single 0 fun i hi => ?_
      rw [hfc_zero i hi, zero_smul]
    have heq := hsum.unique hsingle
    rw [fourier_zero, smul_eq_mul, mul_one] at heq
    have hy' : y ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hy
    have hFy : F (y : AddCircle (1 : ℝ)) = f y := by
      change AddCircle.liftIco (1 : ℝ) 0 f (y : AddCircle (1 : ℝ)) = f y
      exact AddCircle.liftIco_coe_apply hy'
    exact hFy.symm.trans heq
  have hF0 : f 0 = fourierCoeff F 0 := hF_const 0 ⟨le_refl _, zero_lt_one⟩
  have hfy : ∀ y ∈ Ico (0 : ℝ) 1, gammaRatio a ((y : ℂ) * Complex.I) = gammaRatio a 0 := by
    intro y hy
    have h := (hF_const y hy).trans hF0.symm
    simpa only [f, Complex.ofReal_zero, zero_mul] using h
  -- Identity theorem on the open strip {z | |z.im| < a/2 + 1}
  let U : Set ℂ := {z : ℂ | |z.im| < a / 2 + 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    intro x hx y hy r s hr hs hrs
    have hx' : |x.im| < a / 2 + 1 := hx
    have hy' : |y.im| < a / 2 + 1 := hy
    change |((r • x + s • y : ℂ)).im| < a / 2 + 1
    simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    calc |r * x.im + s * y.im|
        ≤ |r * x.im| + |s * y.im| := abs_add_le _ _
      _ = r * |x.im| + s * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
      _ < r * (a / 2 + 1) + s * (a / 2 + 1) := by
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · have hs1 : s = 1 := by linarith
          subst hs1; simpa using hy'
        · rcases eq_or_lt_of_le hs with rfl | hspos
          · have hr1 : r = 1 := by linarith
            subst hr1; simpa using hx'
          · nlinarith [hx', hy']
      _ = a / 2 + 1 := by
        calc r * (a / 2 + 1) + s * (a / 2 + 1) = (r + s) * (a / 2 + 1) := by ring
          _ = a / 2 + 1 := by rw [hrs, one_mul]
  have hU_an : AnalyticOnNhd ℂ (gammaRatio a) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_gammaRatio ha hz).differentiableWithinAt) hU_open
  have hconst_an : AnalyticOnNhd ℂ (fun _ : ℂ => gammaRatio a 0) U := analyticOnNhd_const
  have h0_mem : (0 : ℂ) ∈ U := by
    change |(0 : ℂ).im| < a / 2 + 1; simp; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), gammaRatio a z = gammaRatio a 0 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    let y : ℝ := min (ε / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hε) (by norm_num)
    have hy_lt1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨(y : ℂ) * Complex.I, hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hy_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · exact hfy y ⟨hy_pos.le, hy_lt1⟩
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') Complex.I_ne_zero
  exact hU_an.eqOn_of_preconnected_of_frequently_eq hconst_an hU_conv.isPreconnected
    h0_mem hfreq hb

private lemma cosExpInt_zero_eq_beta {a : ℝ} (ha : 0 < a) :
    cosExpInt a 0 = Complex.betaIntegral (1 / 2 : ℂ) (((a + 1) / 2 : ℝ) : ℂ) := by
  have hreal : (∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ a) =
      ∫ u in (0 : ℝ)..1, u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ (((a + 1) / 2 : ℝ) - 1) := by
    have hsplit : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ a =
        2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ a := by
      have hi_lo : IntervalIntegrable (fun θ => Real.cos θ ^ a) volume (-Real.pi / 2) 0 :=
        ((continuousOn_cos_rpow ha).mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
          (by linarith [Real.pi_pos])
      have hi_hi : IntervalIntegrable (fun θ => Real.cos θ ^ a) volume 0 (Real.pi / 2) :=
        ((continuousOn_cos_rpow ha).mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
          (by linarith [Real.pi_pos])
      have h1 := intervalIntegral.integral_add_adjacent_intervals hi_lo hi_hi
      have hneg : ∫ θ in (-Real.pi / 2)..(0 : ℝ), Real.cos θ ^ a =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ a := by
        have := intervalIntegral.integral_comp_neg (f := fun θ => Real.cos θ ^ a)
          (a := -Real.pi / 2) (b := 0)
        simp only [neg_zero, neg_div, neg_neg, Real.cos_neg] at this
        simpa only [neg_div] using this
      rw [← h1, hneg]; ring
    rw [hsplit]
    let g : ℝ → ℝ := fun θ => Real.sin θ ^ 2
    let g' : ℝ → ℝ := fun θ => 2 * Real.sin θ * Real.cos θ
    let h : ℝ → ℝ := fun u => u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ (((a + 1) / 2 : ℝ) - 1)
    have hg_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt g (g' θ) (Ioo 0 (Real.pi / 2)) θ := by
      intro θ _
      have hd : HasDerivAt g (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).pow 2
      exact (hd.congr_deriv (by dsimp only [g']; ring)).hasDerivWithinAt
    have hg_inj : InjOn g (Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro x hx y hy hxy
      have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
      have heq : Real.sin x = Real.sin y := by
        have hsq : (Real.sin x - Real.sin y) * (Real.sin x + Real.sin y) = 0 := by
          dsimp only [g] at hxy; linarith
        rcases mul_eq_zero.mp hsq with h1 | h2
        · linarith
        · linarith
      exact Real.strictMonoOn_sin.injOn ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
        ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ heq
    have hg_img : g '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
      ext u
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hlt1 : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        exact ⟨by positivity, hlt1⟩
      · intro hu
        let θ := Real.arcsin (Real.sqrt u)
        have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
        have hsq_lt1 : Real.sqrt u < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2
        refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
        · rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hsq_pos hsq_lt1.le
        · rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hsq_lt1 (le_refl 1)
        · dsimp only [g, θ]
          rw [Real.sin_arcsin (by linarith) hsq_lt1.le, Real.sq_sqrt hu.1.le]
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hg_deriv hg_inj h
    rw [hg_img] at hcov
    have hrhs_eq : (∫ u in (0 : ℝ)..1, h u) = ∫ u in Ioo (0 : ℝ) 1, h u := by
      rw [intervalIntegral.integral_of_le (zero_le_one' ℝ),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hlhs_eq : (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ a) =
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), |g' θ| • h (g θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have h1ms : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      dsimp only [g, g', h]
      rw [smul_eq_mul, abs_of_pos (by positivity), h1ms]
      have hpow1 : (Real.sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sin θ)⁻¹ := by
        rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
        norm_num
      have hpow2 : (Real.cos θ ^ 2) ^ (((a + 1) / 2 : ℝ) - 1) = Real.cos θ ^ (a - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
        congr 1; push_cast; ring
      rw [hpow1, hpow2]
      have hc_mul' : Real.cos θ ^ (a - 1) * Real.cos θ = Real.cos θ ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by ring]
        rw [Real.rpow_add hc, Real.rpow_one]
      calc 2 * Real.cos θ ^ a
          = 2 * (Real.cos θ ^ (a - 1) * Real.cos θ) := by rw [hc_mul']
        _ = 2 * Real.sin θ * Real.cos θ * ((Real.sin θ)⁻¹ * Real.cos θ ^ (a - 1)) := by
            field_simp [hs.ne']
    rw [hrhs_eq, hlhs_eq, ← hcov]
  unfold cosExpInt Complex.betaIntegral
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, hreal, ← intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_of_le (zero_le_one' ℝ),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
    Complex.ofReal_cpow (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
  push_cast
  rfl

private lemma gammaRatio_zero_eq {a : ℝ} (ha : 0 < a) :
    gammaRatio a 0 =
      ((Real.sqrt Real.pi * Real.Gamma ((a + 1) / 2) * Real.Gamma (a / 2 + 1) : ℝ) : ℂ) := by
  unfold gammaRatio
  rw [mul_zero, add_zero, sub_zero, cosExpInt_zero_eq_beta ha]
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (1 / 2 : ℂ)) (t := (((a + 1) / 2 : ℝ) : ℂ))
    (by norm_num) (by simp; linarith)
  have hsum : (1 / 2 : ℂ) + (((a + 1) / 2 : ℝ) : ℂ) = (((a / 2 + 1 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hsum] at hbeta
  have hhalf : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast; rfl
  calc Complex.betaIntegral (1 / 2) (((a + 1) / 2 : ℝ) : ℂ) *
        Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ)) *
        Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ))
      = (Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ)) *
          Complex.betaIntegral (1 / 2) (((a + 1) / 2 : ℝ) : ℂ)) *
        Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ)) := by ring
    _ = Complex.Gamma (1 / 2) * Complex.Gamma (((a + 1) / 2 : ℝ) : ℂ) *
        Complex.Gamma (((a / 2 + 1 : ℝ) : ℂ)) := by rw [← hbeta]
    _ = ((Real.sqrt Real.pi * Real.Gamma ((a + 1) / 2) * Real.Gamma (a / 2 + 1) : ℝ) : ℂ) := by
        rw [hhalf, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
        push_cast; rfl

private lemma cosMoment_eq_gamma_quot {x : ℝ} (hx : 0 < x) (u : ℝ) :
    Real.sqrt x * Real.Gamma (x / 4 + 1 / 2) * Real.Gamma (x / 4 + 1) /
      Complex.normSq (Complex.Gamma (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
    Real.sqrt (Real.pi * x) *
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * u * t) := by
  have ha : 0 < x / 2 := half_pos hx
  have hR := gammaRatio_eq_const ha (u : ℂ) (by simp; linarith)
  rw [gammaRatio_zero_eq ha] at hR
  have hnormSq :
      Complex.Gamma (((x / 2 / 2 + 1 : ℝ) : ℂ) + Complex.I * (u : ℂ)) *
      Complex.Gamma (((x / 2 / 2 + 1 : ℝ) : ℂ) - Complex.I * (u : ℂ)) =
      ((Complex.normSq (Complex.Gamma (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) : ℝ) : ℂ) := by
    have h4 : x / 2 / 2 + 1 = x / 4 + 1 := by ring
    rw [h4]
    have hconj : (((x / 4 + 1 : ℝ) : ℂ) - Complex.I * (u : ℂ)) =
        starRingEnd ℂ (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, Complex.Gamma_conj, show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
      Complex.mul_conj]
  have hcos_sub : cosExpInt (x / 2) (u : ℂ) =
      ((Real.pi * ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * u * t) : ℝ) : ℂ) := by
    unfold cosExpInt
    have hreal_int : ∀ θ : ℝ,
        ((Real.cos θ ^ (x / 2) : ℝ) : ℂ) * Complex.exp (2 * (u : ℂ) * (θ : ℂ)) =
        (((Real.cos θ ^ (x / 2) * Real.exp (2 * u * θ) : ℝ) : ℂ)) := by
      intro θ
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 1; congr 1; push_cast; ring
    simp_rw [hreal_int]
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ => Real.cos θ ^ (x / 2) * Real.exp (2 * u * θ))
      (a := -1 / 2) (b := 1 / 2) Real.pi_ne_zero
    have hlo : Real.pi * (-1 / 2 : ℝ) = -Real.pi / 2 := by ring
    have hhi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [hlo, hhi] at hcomp
    have h2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * u * t) =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * u * (Real.pi * t)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      congr 2; ring
    rw [h2, hcomp, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  unfold gammaRatio at hR
  rw [mul_assoc, hnormSq, hcos_sub, ← Complex.ofReal_mul] at hR
  have hreal_eq := Complex.ofReal_injective hR
  have h4a : (x / 2 + 1) / 2 = x / 4 + 1 / 2 := by ring
  have h4b : x / 2 / 2 + 1 = x / 4 + 1 := by ring
  rw [h4a, h4b] at hreal_eq
  have hGamma_ne : Complex.Gamma (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp; linarith
  have hns_pos : 0 < Complex.normSq (Complex.Gamma (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) :=
    Complex.normSq_pos.mpr hGamma_ne
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_mul Real.pi_pos.le, div_eq_iff hns_pos.ne']
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  apply mul_left_cancel₀ hsq_pi
  set Ival := ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * u * t)
  set Nval := Complex.normSq (Complex.Gamma (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))
  calc Real.sqrt Real.pi * (Real.sqrt x * Real.Gamma (x / 4 + 1 / 2) * Real.Gamma (x / 4 + 1))
      = Real.sqrt x * (Real.sqrt Real.pi * Real.Gamma (x / 4 + 1 / 2) * Real.Gamma (x / 4 + 1)) := by ring
    _ = Real.sqrt x * ((Real.pi * Ival) * Nval) := by rw [← hreal_eq]
    _ = Real.sqrt Real.pi * (Real.sqrt Real.pi * Real.sqrt x * Ival * Nval) := by
        linear_combination -(Real.sqrt x * Ival * Nval) * hpi_sq

private lemma iteratedDeriv_cosMoment {x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ =>
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * u * t)) =
    fun u : ℝ =>
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (2 * Real.pi * t) ^ k * Real.cos (Real.pi * t) ^ (x / 2) *
          Real.exp (2 * Real.pi * u * t) := by
  induction k with
  | zero =>
    ext u
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    let F : ℝ → ℝ → ℝ := fun v t =>
      (2 * Real.pi * t) ^ k * Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * v * t)
    let F' : ℝ → ℝ → ℝ := fun v t =>
      (2 * Real.pi * t) ^ (k + 1) * Real.cos (Real.pi * t) ^ (x / 2) *
        Real.exp (2 * Real.pi * v * t)
    have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    have hcos_cont : ContinuousOn (fun t : ℝ => Real.cos (Real.pi * t) ^ (x / 2))
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine ContinuousOn.rpow_const (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn ?_
      intro _ _; right; linarith
    let B : ℝ := Real.pi ^ (k + 1) * Real.exp (Real.pi * (|u| + 1))
    have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := -1 / 2) (b := 1 / 2)
      (F := F) (F' := F') (x₀ := u) (s := Metric.ball u 1) (bound := fun _ => B)
      (Metric.ball_mem_nhds u one_pos)
      (Eventually.of_forall fun v => by
        have hc : ContinuousOn (F v) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
          (((continuous_const.mul continuous_id).pow k).continuousOn.mul hcos_cont).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        rw [Set.uIoc_of_le hle]
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        have hc : ContinuousOn (F u) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
          (((continuous_const.mul continuous_id).pow k).continuousOn.mul hcos_cont).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        exact hc.intervalIntegrable_of_Icc hle)
      (by
        have hc : ContinuousOn (F' u) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
          (((continuous_const.mul continuous_id).pow (k + 1)).continuousOn.mul hcos_cont).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        rw [Set.uIoc_of_le hle]
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun t ht v hv => by
        rw [Set.uIoc_of_le hle] at ht
        have ht_Icc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_Icc.1], ht_Icc.2⟩
        have hπt_Icc : Real.pi * t ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
          ⟨by nlinarith [ht_Icc.1, Real.pi_pos], by nlinarith [ht_Icc.2, Real.pi_pos]⟩
        have hcos_le : |Real.cos (Real.pi * t) ^ (x / 2)| ≤ 1 := by
          rw [abs_of_nonneg (Real.rpow_nonneg (cos_nonneg_of_mem_Icc hπt_Icc) (x / 2))]
          exact Real.rpow_le_one (cos_nonneg_of_mem_Icc hπt_Icc) (Real.cos_le_one _) (by linarith)
        have hv_abs : |v| ≤ |u| + 1 := by
          have hdist : |v - u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
          calc |v| = |(v - u) + u| := by ring_nf
            _ ≤ |v - u| + |u| := abs_add_le _ _
            _ ≤ |u| + 1 := by linarith
        have h2πt : |2 * Real.pi * t| ≤ Real.pi := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        have hexp_le : 2 * Real.pi * v * t ≤ Real.pi * (|u| + 1) := by
          calc 2 * Real.pi * v * t ≤ |2 * Real.pi * v * t| := le_abs_self _
            _ = 2 * Real.pi * |v| * |t| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos]
            _ ≤ 2 * Real.pi * (|u| + 1) * (1 / 2) := by
              have := abs_nonneg v; have := abs_nonneg t
              gcongr
            _ = Real.pi * (|u| + 1) := by ring
        dsimp only [F', B]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        calc |2 * Real.pi * t| ^ (k + 1) * |Real.cos (Real.pi * t) ^ (x / 2)| *
              Real.exp (2 * Real.pi * v * t)
            ≤ Real.pi ^ (k + 1) * 1 * Real.exp (Real.pi * (|u| + 1)) := by
              gcongr
          _ = Real.pi ^ (k + 1) * Real.exp (Real.pi * (|u| + 1)) := by ring)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ v _ => by
        dsimp only [F, F']
        have hlin : HasDerivAt (fun w : ℝ => 2 * Real.pi * w * t) (2 * Real.pi * t) v := by
          have h := ((hasDerivAt_id v).const_mul (2 * Real.pi)).mul_const t
          exact h.congr_deriv (by ring)
        have hexp := hlin.exp
        have hmul := hexp.const_mul ((2 * Real.pi * t) ^ k * Real.cos (Real.pi * t) ^ (x / 2))
        exact hmul.congr_deriv (by rw [pow_succ]; ring))
    exact hd.2.deriv

private lemma gammaMoment_eq_integral (j : ℕ) {x : ℝ} (hx : 0 < x) :
    gammaMoment j x =
      Real.sqrt (Real.pi * x) * ((2 * Real.pi) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2) := by
  unfold gammaMoment
  have hfun : (fun u : ℝ =>
      Real.sqrt x * Real.Gamma (x / 4 + 1 / 2) * Real.Gamma (x / 4 + 1) /
        Complex.normSq (Complex.Gamma (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) =
      fun u : ℝ => Real.sqrt (Real.pi * x) *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (2 * Real.pi * u * t) := by
    ext u; exact cosMoment_eq_gamma_quot hx u
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_cosMoment hx (2 * j)]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  have hpull : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (2 * Real.pi * t) ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) =
      (2 * Real.pi) ^ (2 * j) *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_pow]; ring
  rw [hpull]
  ring

/-! ## Part 2: Real Morse Substitution and All-Order Laplace Expansion -/

private lemma pow_two_mul_nonneg (s : ℝ) (m : ℕ) : 0 ≤ s ^ (2 * m) :=
  (even_two_mul m).pow_nonneg s

private lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ⊤ f x) :
    ContDiffAt ℝ ⊤ (deriv f) x := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := ⊤) (by simp))
  exact h

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ⊤ f x) (k : ℕ) :
    ContDiffAt ℝ ⊤ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact contDiffAt_deriv ih

private lemma exp_neg_mul_le_inv_pow {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-c * x) ≤ C / x ^ K := by
  refine ⟨(K.factorial : ℝ) / c ^ K, by positivity, fun x hx => ?_⟩
  have hcx : 0 ≤ c * x := by positivity
  have hpow := Real.pow_div_factorial_le_exp (c * x) hcx K
  have hexp_pos : 0 < Real.exp (c * x) := Real.exp_pos _
  have hxK : 0 < x ^ K := pow_pos (by linarith) K
  have hcK : 0 < c ^ K := pow_pos hc K
  have hfac : (0 : ℝ) < (K.factorial : ℝ) := by positivity
  rw [show -c * x = -(c * x) by ring, Real.exp_neg]
  rw [inv_eq_one_div, div_le_div_iff₀ hexp_pos hxK, one_mul]
  calc x ^ K = ((c * x) ^ K / (K.factorial : ℝ)) * ((K.factorial : ℝ) / c ^ K) := by
        rw [mul_pow]; field_simp [hcK.ne', hfac.ne']
    _ ≤ Real.exp (c * x) * ((K.factorial : ℝ) / c ^ K) := by
        gcongr
    _ = ((K.factorial : ℝ) / c ^ K) * Real.exp (c * x) := mul_comm _ _

private lemma iteratedDeriv_odd_zero_of_even {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (heven : ∀ s ∈ Icc (-η) η, f (-s) = f s) (m : ℕ) :
    iteratedDeriv (2 * m + 1) f 0 = 0 := by
  have heq : (fun s : ℝ => f (-s)) =ᶠ[𝓝 (0 : ℝ)] f := by
    filter_upwards [Icc_mem_nhds (by linarith : -η < 0) hη] with s hs
    exact heven s hs
  have h1 : iteratedDeriv (2 * m + 1) (fun s : ℝ => f (-s)) 0 = iteratedDeriv (2 * m + 1) f 0 :=
    heq.iteratedDeriv_eq (2 * m + 1)
  rw [iteratedDeriv_comp_neg (2 * m + 1) f 0, neg_zero] at h1
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow, neg_one_smul] at h1
  linarith

private lemma taylorWithinEval_Icc_eq {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcd : ∀ s ∈ Icc (0 : ℝ) b, ContDiffAt ℝ ⊤ f s) (n : ℕ) (x : ℝ) :
    taylorWithinEval f n (Icc (0 : ℝ) b) 0 x =
      ∑ r ∈ Finset.range (n + 1), (iteratedDeriv r f 0 / (r.factorial : ℝ)) * x ^ r := by
  induction n with
  | zero =>
    simp [taylor_within_zero_eval]
  | succ n ih =>
    rw [taylorWithinEval_succ, ih, sub_zero, smul_eq_mul]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    have hEq : iteratedDerivWithin (n + 1) f (Icc (0 : ℝ) b) 0 = iteratedDeriv (n + 1) f 0 := by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_refl 0, hb.le⟩
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
        ((hcd 0 h0).of_le le_top) h0
    rw [hEq, Nat.factorial_succ]
    push_cast
    ring

private lemma even_taylor_bound {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hcd : ∀ s ∈ Icc (-η) η, ContDiffAt ℝ ⊤ f s)
    (heven : ∀ s ∈ Icc (-η) η, f (-s) = f s) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-η) η,
      |f s - ∑ k ∈ Finset.range (K + 1),
        (iteratedDeriv (2 * k) f 0 / ((2 * k).factorial : ℝ)) * s ^ (2 * k)| ≤
      M * |s| ^ (2 * K + 2) := by
  have hcd_pos : ContDiffOn ℝ ((2 * K + 1 : ℕ) + 1 : ℕ) f (Icc (0 : ℝ) η) := fun s hs =>
    ((hcd s ⟨by linarith [hs.1], hs.2⟩).of_le le_top).contDiffWithinAt
  have hcont_deriv : ContinuousOn (iteratedDeriv (2 * K + 2) f) (Icc (0 : ℝ) η) := fun s hs =>
    (contDiffAt_iteratedDeriv (hcd s ⟨by linarith [hs.1], hs.2⟩) (2 * K + 2)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨C' / ((2 * K + 1).factorial : ℝ), by positivity, fun s hs => ?_⟩
  have habs_mem : |s| ∈ Icc (0 : ℝ) η := ⟨abs_nonneg s, abs_le.mpr hs⟩
  have hfeq : f s = f |s| := by
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, heven s hs]
  have hsum_eq :
      (∑ k ∈ Finset.range (K + 1),
        (iteratedDeriv (2 * k) f 0 / ((2 * k).factorial : ℝ)) * s ^ (2 * k)) =
      taylorWithinEval f (2 * K + 1) (Icc (0 : ℝ) η) 0 |s| := by
    rw [taylorWithinEval_Icc_eq hη (fun t ht => hcd t ⟨by linarith [ht.1], ht.2⟩)]
    have hsplit : ∀ n : ℕ,
        (∑ r ∈ Finset.range (2 * n),
          (iteratedDeriv r f 0 / (r.factorial : ℝ)) * |s| ^ r) =
        ∑ k ∈ Finset.range n,
          (iteratedDeriv (2 * k) f 0 / ((2 * k).factorial : ℝ)) * |s| ^ (2 * k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ihn, Finset.sum_range_succ]
        rw [iteratedDeriv_odd_zero_of_even hη heven n]
        simp
    have h2 : 2 * K + 1 + 1 = 2 * (K + 1) := by ring
    rw [h2, hsplit (K + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_mul, pow_mul, sq_abs]
  rw [hfeq, hsum_eq]
  have hrem := taylor_mean_remainder_bound (f := f) (a := (0 : ℝ)) (b := η)
    (C := C') (x := |s|) (n := 2 * K + 1) hη.le
    (by exact_mod_cast hcd_pos) habs_mem
    (fun y hy => by
      have hEq : iteratedDerivWithin (2 * K + 1 + 1) f (Icc (0 : ℝ) η) y =
          iteratedDeriv (2 * K + 2) f y :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hη)
          ((hcd y ⟨by linarith [hy.1], hy.2⟩).of_le le_top) hy
      rw [hEq]
      exact (hC y hy).trans (le_max_left _ _))
  simpa only [Real.norm_eq_abs, sub_zero, div_mul_eq_mul_div] using hrem

private lemma gaussian_moment_integrable (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun s : ℝ => s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)) := by
  have hIoi : IntegrableOn (fun s : ℝ => s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)) (Ioi 0) := by
    have hdom := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2 * m : ℝ)) (p := (2 : ℝ))
      (b := x / 4) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num) (by linarith)
    refine hdom.congr_fun (fun s _ => ?_) measurableSet_Ioi
    rw [← Real.rpow_natCast s (2 * m), ← Real.rpow_natCast s 2]
    push_cast
    congr 2; ring
  have hIic : IntegrableOn (fun s : ℝ => s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)) (Iic 0) := by
    have h := hIoi.comp_neg
    have hpre : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext t; simp
    rw [hpre] at h
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine h.congr_fun (fun s _ => ?_) measurableSet_Iio
    dsimp only
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma gaussian_moment_eq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ s : ℝ, s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)) =
      2 * (4 : ℝ) ^ m * Real.Gamma ((m : ℝ) + 1 / 2) / (x ^ m * Real.sqrt x) := by
  let f : ℝ → ℝ := fun s => s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)
  have heven : ∀ s : ℝ, f (-s) = f s := fun s => by
    dsimp only [f]; rw [pow_mul, neg_sq, ← pow_mul]
  have hint_half := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ))
    (q := (2 * m : ℝ)) (b := x / 4) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
  have hIoi : (∫ s in Ioi (0 : ℝ), f s) =
      (x / 4) ^ (-(2 * (m : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    have hcongr : (∫ s in Ioi (0 : ℝ), f s) =
        ∫ s in Ioi (0 : ℝ), s ^ ((2 * m : ℝ)) * Real.exp (-(x / 4) * s ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      dsimp only [f]
      rw [← Real.rpow_natCast s (2 * m), ← Real.rpow_natCast s 2]
      push_cast
      congr 2; ring
    rw [hcongr, hint_half]
    congr 2; ring
  have hIic : (∫ s in Iic (0 : ℝ), f s) = ∫ s in Ioi (0 : ℝ), f s := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left (fun s : ℝ => (Iio (0 : ℝ)).indicator f s) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
    rw [← hcomp]
    congr 1; ext s
    by_cases hs : 0 < s
    · have hns : -s ∈ Iio (0 : ℝ) := by simp [hs]
      have hs' : s ∈ Ioi (0 : ℝ) := hs
      rw [Set.indicator_of_mem hns, Set.indicator_of_mem hs', heven s]
    · have hns : -s ∉ Iio (0 : ℝ) := by simp [hs]
      have hs' : s ∉ Ioi (0 : ℝ) := hs
      rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hs']
  have hfull : (∫ s : ℝ, f s) = 2 * ∫ s in Ioi (0 : ℝ), f s := by
    have hsplit := MeasureTheory.integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (gaussian_moment_integrable m hx)
    rw [Set.compl_Ioi, hIic] at hsplit
    linarith
  change (∫ s : ℝ, f s) = _
  rw [hfull, hIoi]
  have hpow_simp : (x / 4) ^ (-(2 * (m : ℝ) + 1) / 2) =
      2 * (4 : ℝ) ^ m / (x ^ m * Real.sqrt x) := by
    rw [show -(2 * (m : ℝ) + 1) / 2 = -((m : ℝ) + 1 / 2) by ring,
      Real.rpow_neg (by linarith), Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 4),
      inv_div, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_add hx,
      Real.rpow_natCast, Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]; ring
  rw [hpow_simp]
  ring

private lemma gaussian_moment_tail_bound (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∫ s in (-η)..η, s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)) -
        2 * (4 : ℝ) ^ m * Real.Gamma ((m : ℝ) + 1 / 2) / (x ^ m * Real.sqrt x)| ≤
      C * Real.exp (-x * η ^ 2 / 8) := by
  let C : ℝ := ∫ s : ℝ, s ^ (2 * m) * Real.exp (-1 * s ^ 2 / 4)
  have hC0 : 0 ≤ C := integral_nonneg fun s =>
    mul_nonneg (pow_two_mul_nonneg s m) (Real.exp_pos _).le
  refine ⟨C, hC0, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  rw [← gaussian_moment_eq m hxpos]
  let f : ℝ → ℝ := fun s => s ^ (2 * m) * Real.exp (-x * s ^ 2 / 4)
  have hf_int : Integrable f := gaussian_moment_integrable m hxpos
  have hf_nn : ∀ s, 0 ≤ f s := fun s =>
    mul_nonneg (pow_two_mul_nonneg s m) (Real.exp_pos _).le
  have hsub : (∫ s in (-η)..η, f s) - (∫ s : ℝ, f s) =
      -(∫ s in (Ioc (-η) η)ᶜ, f s) := by
    rw [intervalIntegral.integral_of_le (by linarith : -η ≤ η)]
    have hadd := MeasureTheory.integral_add_compl (s := Ioc (-η) η) measurableSet_Ioc hf_int
    linarith
  rw [hsub, abs_neg, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc.compl fun s _ => hf_nn s)]
  have hle : (∫ s in (Ioc (-η) η)ᶜ, f s) ≤
      ∫ s in (Ioc (-η) η)ᶜ, Real.exp (-x * η ^ 2 / 8) * (s ^ (2 * m) * Real.exp (-1 * s ^ 2 / 4)) := by
    refine setIntegral_mono_on hf_int.integrableOn
      ((gaussian_moment_integrable m one_pos).const_mul _).integrableOn
      measurableSet_Ioc.compl fun s hs => ?_
    have hs_sq : η ^ 2 ≤ s ^ 2 := by
      have hnot : ¬(-η < s ∧ s ≤ η) := hs
      rcases le_or_gt s (-η) with h1 | h1
      · nlinarith
      · have h2 : η < s := by linarith [not_and.mp hnot h1]
        nlinarith
    dsimp only [f]
    rw [mul_left_comm, ← Real.exp_add]
    have hexp_le : -x * s ^ 2 / 4 ≤ -x * η ^ 2 / 8 + -1 * s ^ 2 / 4 := by
      have : x * s ^ 2 / 8 ≥ x * η ^ 2 / 8 := by nlinarith
      have : x * s ^ 2 / 8 ≥ 1 * s ^ 2 / 4 := by nlinarith [sq_nonneg s]
      linarith
    have hs2m : 0 ≤ s ^ (2 * m) := pow_two_mul_nonneg s m
    gcongr
  calc ∫ s in (Ioc (-η) η)ᶜ, f s
      ≤ ∫ s in (Ioc (-η) η)ᶜ, Real.exp (-x * η ^ 2 / 8) *
          (s ^ (2 * m) * Real.exp (-1 * s ^ 2 / 4)) := hle
    _ = Real.exp (-x * η ^ 2 / 8) *
          ∫ s in (Ioc (-η) η)ᶜ, s ^ (2 * m) * Real.exp (-1 * s ^ 2 / 4) := integral_const_mul _ _
    _ ≤ Real.exp (-x * η ^ 2 / 8) * C := by
        gcongr
        exact setIntegral_le_integral (gaussian_moment_integrable m one_pos)
          (Eventually.of_forall fun s => mul_nonneg (pow_two_mul_nonneg s m) (Real.exp_pos _).le)
    _ = C * Real.exp (-x * η ^ 2 / 8) := mul_comm _ _

private lemma gamma_add_nat_eq_prod {s : ℝ} (hs : 0 < s) (r : ℕ) :
    Real.Gamma (s + (r : ℝ)) = (∏ l ∈ Finset.range r, (s + (l : ℝ))) * Real.Gamma s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

/-! ### Morse coordinates `logCos`, `morseG`, `morseQ`, `morsePhi`, `morsePsi` -/

private noncomputable def logCos (t : ℝ) : ℝ :=
  Real.log (Real.cos (Real.pi * t))

private noncomputable def morseG (t : ℝ) : ℝ :=
  -2 * logCos t

private noncomputable def morseQ : ℝ → ℝ :=
  (Function.swap dslope (0 : ℝ))^[2] morseG

private noncomputable def morsePhi (t : ℝ) : ℝ :=
  t * Real.sqrt (morseQ t)

private lemma cos_pi_mul_pos {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    0 < Real.cos (Real.pi * t) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩

private lemma morseG_zero : morseG 0 = 0 := by
  simp [morseG, logCos]

private lemma morseG_neg (t : ℝ) : morseG (-t) = morseG t := by
  simp [morseG, logCos]

private lemma morseG_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    HasDerivAt morseG (2 * Real.pi * Real.sin (Real.pi * t) / Real.cos (Real.pi * t)) t := by
  have hcos : Real.cos (Real.pi * t) ≠ 0 := (cos_pi_mul_pos ht).ne'
  have hlin : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hcos_d : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u))
      (-Real.sin (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin
  have hlog_d : HasDerivAt logCos ((-Real.sin (Real.pi * t) * Real.pi) / Real.cos (Real.pi * t)) t :=
    hcos_d.log hcos
  exact (hlog_d.const_mul (-2 : ℝ)).congr_deriv (by ring)

private lemma morseG_deriv_zero : deriv morseG 0 = 0 := by
  have h := morseG_hasDerivAt (t := 0) (by norm_num)
  rw [h.deriv]; simp

private lemma morseG_analyticAt_zero : AnalyticAt ℝ morseG 0 := by
  have hlin : AnalyticAt ℝ (fun t : ℝ => Real.pi * t) 0 :=
    analyticAt_const.mul analyticAt_id
  have hcos : AnalyticAt ℝ (fun t : ℝ => Real.cos (Real.pi * t)) 0 :=
    Real.analyticAt_cos.comp hlin
  have hlog : AnalyticAt ℝ logCos 0 :=
    hcos.log (by simp)
  exact analyticAt_const.mul hlog

private lemma morseQ_analyticAt_zero : AnalyticAt ℝ morseQ 0 := by
  obtain ⟨p, hp⟩ := morseG_analyticAt_zero
  exact ⟨FormalMultilinearSeries.fslope^[2] p, hp.has_fpower_series_iterate_dslope_fslope 2⟩

private lemma morseQ_eq_div {t : ℝ} (ht : t ≠ 0) : morseQ t = morseG t / t ^ 2 := by
  change dslope (dslope morseG 0) 0 t = morseG t / t ^ 2
  rw [dslope_of_ne _ ht, slope_def_field, dslope_of_ne _ ht, dslope_same, morseG_deriv_zero,
    slope_def_field, morseG_zero]
  field_simp [ht]; ring

private lemma morseG_eq_sq_mul_morseQ (t : ℝ) : morseG t = t ^ 2 * morseQ t := by
  by_cases ht : t = 0
  · subst ht; simp [morseG_zero]
  · rw [morseQ_eq_div ht]; field_simp [ht]

private lemma morseQ_neg (t : ℝ) : morseQ (-t) = morseQ t := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [morseQ_eq_div (neg_ne_zero.mpr ht), morseQ_eq_div ht, morseG_neg, neg_sq]

private lemma morseQ_zero : morseQ 0 = Real.pi ^ 2 := by
  have hcdQ : ContDiffAt ℝ ⊤ morseQ 0 := morseQ_analyticAt_zero.contDiffAt
  have hdQ : DifferentiableAt ℝ morseQ 0 := hcdQ.differentiableAt (by simp)
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv morseG t = 2 * t * morseQ t + t ^ 2 * deriv morseQ t := by
    filter_upwards [(hcdQ.eventually (by simp : (⊤ : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono
      fun t ht => ht.differentiableAt (by simp)] with t htQ
    have hmul : HasDerivAt (fun u : ℝ => u ^ 2 * morseQ u)
        ((2 * t ^ (2 - 1)) * morseQ t + t ^ 2 * deriv morseQ t) t :=
      (hasDerivAt_pow 2 t).mul htQ.hasDerivAt
    have hEq : morseG = fun u : ℝ => u ^ 2 * morseQ u := funext morseG_eq_sq_mul_morseQ
    rw [hEq, hmul.deriv]; ring
  have h2 : HasDerivAt (deriv morseG) (2 * morseQ 0) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t * morseQ t) (2 * morseQ 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      exact (ha.mul hdQ.hasDerivAt).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 * deriv morseQ t) 0 0 := by
      have hdQ' : DifferentiableAt ℝ (deriv morseQ) 0 :=
        (contDiffAt_deriv hcdQ).differentiableAt (by simp)
      exact ((hasDerivAt_pow 2 (0 : ℝ)).mul hdQ'.hasDerivAt).congr_deriv (by simp)
    exact ((hd1.add hd2).congr_deriv (by ring)).congr_of_eventuallyEq h1
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv morseG t = 2 * Real.pi * Real.sin (Real.pi * t) / Real.cos (Real.pi * t) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with t ht
    exact (morseG_hasDerivAt ht).deriv
  have h4 : HasDerivAt (deriv morseG) (2 * Real.pi ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ => 2 * Real.pi * Real.sin (Real.pi * t))
        (2 * Real.pi ^ 2) 0 := by
      have hs := ((Real.hasDerivAt_sin (Real.pi * 0)).comp 0 hlin).const_mul (2 * Real.pi)
      exact hs.congr_deriv (by simp; ring)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t)) 0 0 := by
      have hc := (Real.hasDerivAt_cos (Real.pi * 0)).comp 0 hlin
      exact hc.congr_deriv (by simp)
    have hdiv : HasDerivAt (fun t : ℝ => 2 * Real.pi * Real.sin (Real.pi * t) / Real.cos (Real.pi * t))
        (2 * Real.pi ^ 2) 0 :=
      (hsin.div hcos (by simp)).congr_deriv (by simp)
    exact hdiv.congr_of_eventuallyEq h3
  linarith [h2.unique h4]

private lemma morseQ_pos {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) : 0 < morseQ t := by
  by_cases ht0 : t = 0
  · subst ht0; rw [morseQ_zero]; positivity
  · rw [morseQ_eq_div ht0]
    have hcos_pos : 0 < Real.cos (Real.pi * t) := cos_pi_mul_pos ht
    have hcos_lt1 : Real.cos (Real.pi * t) < 1 := by
      have hne : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht0
      have hsin_ne : Real.sin (Real.pi * t) ≠ 0 := by
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have : Real.sin (-(Real.pi * t)) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [ht.1, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith
        · have : Real.sin (Real.pi * t) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
          linarith
      have hsq : Real.cos (Real.pi * t) ^ 2 < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), sq_pos_of_ne_zero hsin_ne]
      nlinarith
    have hlog_neg : Real.log (Real.cos (Real.pi * t)) < 0 := Real.log_neg hcos_pos hcos_lt1
    have hG_pos : 0 < morseG t := by unfold morseG logCos; linarith
    exact div_pos hG_pos (sq_pos_of_ne_zero ht0)

private lemma morseQ_contDiffAt {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ContDiffAt ℝ ⊤ morseQ t := by
  by_cases ht0 : t = 0
  · subst ht0; exact morseQ_analyticAt_zero.contDiffAt
  · have hcos_cd : ContDiffAt ℝ ⊤ (fun u : ℝ => Real.cos (Real.pi * u)) t :=
      Real.contDiff_cos.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_id)
    have hG_cd : ContDiffAt ℝ ⊤ morseG t :=
      contDiffAt_const.mul (hcos_cd.log (cos_pi_mul_pos ht).ne')
    have hdiv_cd : ContDiffAt ℝ ⊤ (fun u : ℝ => morseG u / u ^ 2) t :=
      hG_cd.div (contDiffAt_id.pow 2) (pow_ne_zero 2 ht0)
    refine hdiv_cd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht0] with u hu
    exact morseQ_eq_div hu

private lemma morsePhi_contDiffAt {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ContDiffAt ℝ ⊤ morsePhi t :=
  contDiffAt_id.mul ((Real.contDiffAt_sqrt (morseQ_pos ht).ne').comp t (morseQ_contDiffAt ht))

private lemma morsePhi_zero : morsePhi 0 = 0 := by
  simp [morsePhi]

private lemma morsePhi_neg (t : ℝ) : morsePhi (-t) = -morsePhi t := by
  simp [morsePhi, morseQ_neg]

private lemma morsePhi_sq {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    morsePhi t ^ 2 = -2 * logCos t := by
  unfold morsePhi
  rw [mul_pow, Real.sq_sqrt (morseQ_pos ht).le, ← morseG_eq_sq_mul_morseQ]
  rfl

private lemma morsePhi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ morsePhi t := by
  unfold morsePhi; positivity

private lemma morsePhi_eq_sqrt_of_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2 : ℝ)) :
    morsePhi t = Real.sqrt (-2 * logCos t) := by
  rw [← morsePhi_sq ⟨by linarith [ht.1], ht.2⟩, Real.sqrt_sq (morsePhi_nonneg ht.1)]

private lemma morsePhi_strictMono : StrictMonoOn morsePhi (Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
  have hpos_mono : StrictMonoOn morsePhi (Ico (0 : ℝ) (1 / 2 : ℝ)) := by
    intro a ha b hb hab
    rw [morsePhi_eq_sqrt_of_nonneg ha, morsePhi_eq_sqrt_of_nonneg hb]
    have hcos_lt : Real.cos (Real.pi * b) < Real.cos (Real.pi * a) := by
      refine Real.strictAntiOn_cos ⟨by nlinarith [ha.1, Real.pi_pos], by nlinarith [ha.2, Real.pi_pos]⟩
        ⟨by nlinarith [hb.1, Real.pi_pos], by nlinarith [hb.2, Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos])
    have hlog_lt : logCos b < logCos a :=
      Real.log_lt_log (cos_pi_mul_pos ⟨by linarith [hb.1], hb.2⟩) hcos_lt
    have hnn : 0 ≤ -2 * logCos a := by
      have h1 : Real.cos (Real.pi * a) ≤ 1 := Real.cos_le_one _
      have h2 : Real.log (Real.cos (Real.pi * a)) ≤ 0 :=
        Real.log_nonpos (cos_pi_mul_pos ⟨by linarith [ha.1], ha.2⟩).le h1
      unfold logCos; linarith
    exact Real.sqrt_lt_sqrt hnn (by linarith)
  intro a ha b hb hab
  rcases le_or_gt 0 a with ha0 | ha0
  · exact hpos_mono ⟨ha0, ha.2⟩ ⟨by linarith, hb.2⟩ hab
  · rcases le_or_gt 0 b with hb0 | hb0
    · have hna : 0 < -a := by linarith
      have hlt0 : morsePhi a < 0 := by
        have h := hpos_mono ⟨le_refl 0, by norm_num⟩ ⟨hna.le, by linarith [ha.1]⟩ hna
        rw [morsePhi_zero, morsePhi_neg] at h; linarith
      have hge0 : 0 ≤ morsePhi b := morsePhi_nonneg hb0
      linarith
    · have h := hpos_mono ⟨by linarith, by linarith [hb.1]⟩ ⟨by linarith, by linarith [ha.1]⟩
        (by linarith : -b < -a)
      rw [morsePhi_neg, morsePhi_neg] at h
      linarith

private lemma morsePhi_hasDerivAt_zero : HasDerivAt morsePhi Real.pi 0 := by
  have hdQ : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (morseQ t)) 0 :=
    ((Real.contDiffAt_sqrt (n := ⊤) (by rw [morseQ_zero]; positivity)).comp 0
      morseQ_analyticAt_zero.contDiffAt).differentiableAt (by simp)
  have h := (hasDerivAt_id (0 : ℝ)).mul hdQ.hasDerivAt
  refine h.congr_deriv ?_
  simp [morseQ_zero, Real.sqrt_sq Real.pi_pos.le]

private noncomputable def morsePhiEquiv : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 Real.pi Real.pi_ne_zero)

private lemma morsePhi_hasFDerivAt_zero :
    HasFDerivAt morsePhi (morsePhiEquiv : ℝ →L[ℝ] ℝ) 0 := by
  have h := morsePhi_hasDerivAt_zero.hasFDerivAt
  have heq : (morsePhiEquiv : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Real.pi := by
    ext
    simp [morsePhiEquiv, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
  rw [heq]
  exact h

private lemma morsePhi_contDiffAt_zero : ContDiffAt ℝ ⊤ morsePhi 0 :=
  morsePhi_contDiffAt (by norm_num)

private noncomputable def morsePsi : ℝ → ℝ :=
  morsePhi_contDiffAt_zero.localInverse morsePhi_hasFDerivAt_zero (by simp)

private lemma morsePsi_contDiffAt_zero : ContDiffAt ℝ ⊤ morsePsi 0 := by
  have h := morsePhi_contDiffAt_zero.to_localInverse morsePhi_hasFDerivAt_zero (by simp)
  unfold morsePsi
  simpa only [morsePhi_zero] using h

private lemma morsePhi_morsePsi_eventually :
    ∀ᶠ s in 𝓝 (0 : ℝ), morsePhi (morsePsi s) = s := by
  have hstrict := morsePhi_contDiffAt_zero.hasStrictFDerivAt' morsePhi_hasFDerivAt_zero (by simp)
  have hr := hstrict.eventually_right_inverse
  simpa only [morsePhi_zero, morsePsi, ContDiffAt.localInverse] using hr

private lemma morsePsi_zero : morsePsi 0 = 0 := by
  have h := morsePhi_contDiffAt_zero.localInverse_apply_image morsePhi_hasFDerivAt_zero (by simp)
  unfold morsePsi
  simpa only [morsePhi_zero] using h

private lemma exists_morseEta :
    ∃ η : ℝ, 0 < η ∧
      (∀ s ∈ Ioo (-2 * η) (2 * η), ContDiffAt ℝ ⊤ morsePsi s) ∧
      (∀ s ∈ Ioo (-2 * η) (2 * η), morsePhi (morsePsi s) = s) ∧
      (∀ s ∈ Ioo (-2 * η) (2 * η), |morsePsi s| < 1 / 8) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ⊤ morsePsi s :=
    morsePsi_contDiffAt_zero.eventually (by simp)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), morsePhi (morsePsi s) = s := morsePhi_morsePsi_eventually
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), |morsePsi s| < 1 / 8 := by
    have hcont : ContinuousAt (fun s : ℝ => |morsePsi s|) 0 :=
      continuous_abs.continuousAt.comp morsePsi_contDiffAt_zero.continuousAt
    have h0 : |morsePsi 0| < 1 / 8 := by rw [morsePsi_zero, abs_zero]; norm_num
    exact hcont.eventually (gt_mem_nhds h0)
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ),
      ContDiffAt ℝ ⊤ morsePsi s ∧ morsePhi (morsePsi s) = s ∧ |morsePsi s| < 1 / 8 :=
    h1.and (h2.and h3)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r / 2, half_pos hr_pos, ?_, ?_, ?_⟩
  · intro s hs
    have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hr hdist).1
  · intro s hs
    have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hr hdist).2.1
  · intro s hs
    have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hr hdist).2.2

private noncomputable def morseEta : ℝ := Classical.choose exists_morseEta
private noncomputable def morseDelta : ℝ := morsePsi morseEta

private lemma morseEta_pos : 0 < morseEta := (Classical.choose_spec exists_morseEta).1

private lemma morsePsi_contDiffAt_open {s : ℝ} (hs : s ∈ Ioo (-2 * morseEta) (2 * morseEta)) :
    ContDiffAt ℝ ⊤ morsePsi s :=
  (Classical.choose_spec exists_morseEta).2.1 s hs

private lemma morsePhi_morsePsi_open {s : ℝ} (hs : s ∈ Ioo (-2 * morseEta) (2 * morseEta)) :
    morsePhi (morsePsi s) = s :=
  (Classical.choose_spec exists_morseEta).2.2.1 s hs

private lemma abs_morsePsi_lt_open {s : ℝ} (hs : s ∈ Ioo (-2 * morseEta) (2 * morseEta)) :
    |morsePsi s| < 1 / 8 :=
  (Classical.choose_spec exists_morseEta).2.2.2 s hs

private lemma mem_open_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (-morseEta) morseEta) :
    s ∈ Ioo (-2 * morseEta) (2 * morseEta) :=
  ⟨by linarith [hs.1, morseEta_pos], by linarith [hs.2, morseEta_pos]⟩

private lemma morsePsi_neg_open {s : ℝ} (hs : s ∈ Ioo (-2 * morseEta) (2 * morseEta)) :
    morsePsi (-s) = -morsePsi s := by
  have hns : -s ∈ Ioo (-2 * morseEta) (2 * morseEta) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 : morsePsi (-s) ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have := abs_lt.mp (abs_morsePsi_lt_open hns); constructor <;> linarith
  have h2 : -morsePsi s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have := abs_lt.mp (abs_morsePsi_lt_open hs); constructor <;> linarith
  refine morsePhi_strictMono.injOn h1 h2 ?_
  rw [morsePhi_morsePsi_open hns, morsePhi_neg, morsePhi_morsePsi_open hs]

private lemma morseDelta_pos : 0 < morseDelta := by
  have hmem : morseEta ∈ Ioo (-2 * morseEta) (2 * morseEta) :=
    mem_open_of_mem_Icc ⟨by linarith [morseEta_pos], le_refl _⟩
  have h1 : morseDelta ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have hlt : |morseDelta| < 1 / 8 := abs_morsePsi_lt_open hmem
    have := abs_lt.mp hlt; constructor <;> linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hneg
  · have := morsePhi_morsePsi_open hmem
    change morsePhi morseDelta = morseEta at this
    rw [h0, morsePhi_zero] at this
    linarith [morseEta_pos]
  · have hlt := morsePhi_strictMono h1 (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) hneg
    have hval := morsePhi_morsePsi_open hmem
    change morsePhi morseDelta = morseEta at hval
    rw [hval, morsePhi_zero] at hlt
    linarith [morseEta_pos]

private lemma morseDelta_lt : morseDelta < 1 / 8 := by
  have hmem : morseEta ∈ Ioo (-2 * morseEta) (2 * morseEta) :=
    mem_open_of_mem_Icc ⟨by linarith [morseEta_pos], le_refl _⟩
  exact (abs_lt.mp (abs_morsePsi_lt_open hmem)).2

private lemma morsePsi_neg_eta : morsePsi (-morseEta) = -morseDelta :=
  morsePsi_neg_open (mem_open_of_mem_Icc ⟨by linarith [morseEta_pos], le_refl _⟩)

private lemma deriv_morsePsi_neg {s : ℝ} (hs : s ∈ Icc (-morseEta) morseEta) :
    deriv morsePsi (-s) = deriv morsePsi s := by
  have hns : -s ∈ Ioo (-2 * morseEta) (2 * morseEta) :=
    mem_open_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hEq : (fun u : ℝ => morsePsi (-u)) =ᶠ[𝓝 s] (fun u : ℝ => -morsePsi u) := by
    filter_upwards [isOpen_Ioo.mem_nhds (mem_open_of_mem_Icc hs)] with u hu
    exact morsePsi_neg_open hu
  have hd : HasDerivAt (fun u : ℝ => morsePsi (-u)) (-deriv morsePsi (-s)) s := by
    have h1 := ((morsePsi_contDiffAt_open hns).differentiableAt (by simp)).hasDerivAt
    exact (h1.comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ => -morsePsi u) (-deriv morsePsi s) s :=
    ((morsePsi_contDiffAt_open (mem_open_of_mem_Icc hs)).differentiableAt (by simp)).hasDerivAt.neg
  have heq := (hd.congr_of_eventuallyEq hEq.symm).unique hd2
  linarith

private noncomputable def morseH (j : ℕ) (s : ℝ) : ℝ :=
  morsePsi s ^ (2 * j) * deriv morsePsi s

private lemma morseH_contDiffAt (j : ℕ) {s : ℝ} (hs : s ∈ Icc (-morseEta) morseEta) :
    ContDiffAt ℝ ⊤ (morseH j) s := by
  have hcd := morsePsi_contDiffAt_open (mem_open_of_mem_Icc hs)
  exact (hcd.pow (2 * j)).mul (contDiffAt_deriv hcd)

private lemma morseH_even (j : ℕ) {s : ℝ} (hs : s ∈ Icc (-morseEta) morseEta) :
    morseH j (-s) = morseH j s := by
  unfold morseH
  rw [morsePsi_neg_open (mem_open_of_mem_Icc hs), deriv_morsePsi_neg hs, pow_mul, neg_sq, ← pow_mul]

private noncomputable def coeffA (k j : ℕ) : ℝ :=
  Real.sqrt Real.pi * ((2 * Real.pi) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
    (2 * (4 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2)) *
    (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ))

private lemma iteratedDeriv_morsePsi_pow_mul_zero (m : ℕ) :
    ∀ (u : ℝ → ℝ), ContDiffAt ℝ ⊤ u 0 → ∀ r : ℕ, r < m →
      iteratedDeriv r (fun s : ℝ => morsePsi s ^ m * u s) 0 = 0 := by
  induction m with
  | zero =>
    intro _ _ r hr; exact absurd hr (Nat.not_lt_zero r)
  | succ m ih =>
    intro u hu r hr
    have hsplit : (fun s : ℝ => morsePsi s ^ (m + 1) * u s) =
        morsePsi * (fun s : ℝ => morsePsi s ^ m * u s) := by
      ext s; simp [pow_succ, mul_left_comm, mul_comm]
    rw [hsplit]
    have hcd1 : ContDiffAt ℝ r morsePsi 0 := morsePsi_contDiffAt_zero.of_le le_top
    have hcd2 : ContDiffAt ℝ r (fun s : ℝ => morsePsi s ^ m * u s) 0 :=
      ((morsePsi_contDiffAt_zero.pow m).mul hu).of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [iteratedDeriv_zero, morsePsi_zero]
    · have hlt : r - i < m := by omega
      rw [ih u hu (r - i) hlt, mul_zero]

private lemma coeffA_eq_zero_of_lt {k j : ℕ} (hkj : k < j) : coeffA k j = 0 := by
  unfold coeffA
  have hzero : iteratedDeriv (2 * k) (morseH j) 0 = 0 :=
    iteratedDeriv_morsePsi_pow_mul_zero (2 * j) (deriv morsePsi)
      (contDiffAt_deriv morsePsi_contDiffAt_zero) (2 * k) (by omega)
  rw [hzero]; ring

private lemma change_of_var_morse {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-morseDelta) morseDelta)) :
    (∫ t in (-morseDelta)..morseDelta, F t) =
      ∫ s in (-morseEta)..morseEta, F (morsePsi s) * deriv morsePsi s := by
  have hle : -morseEta ≤ morseEta := by linarith [morseEta_pos]
  have hderiv : ∀ s ∈ uIcc (-morseEta) morseEta, HasDerivAt morsePsi (deriv morsePsi s) s := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    exact ((morsePsi_contDiffAt_open (mem_open_of_mem_Icc hs)).differentiableAt (by simp)).hasDerivAt
  have hcont' : ContinuousOn (deriv morsePsi) (uIcc (-morseEta) morseEta) := by
    rw [Set.uIcc_of_le hle]
    intro s hs
    exact (contDiffAt_deriv (morsePsi_contDiffAt_open (mem_open_of_mem_Icc hs))).continuousAt.continuousWithinAt
  have hmd : morsePhi morseDelta = morseEta :=
    morsePhi_morsePsi_open (mem_open_of_mem_Icc ⟨by linarith [morseEta_pos], le_refl _⟩)
  have himg : morsePsi '' uIcc (-morseEta) morseEta ⊆ Icc (-morseDelta) morseDelta := by
    rw [Set.uIcc_of_le hle]
    rintro _ ⟨s, hs, rfl⟩
    have hsmem : s ∈ Ioo (-2 * morseEta) (2 * morseEta) := mem_open_of_mem_Icc hs
    have hpmem : morsePsi s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      have := abs_lt.mp (abs_morsePsi_lt_open hsmem); constructor <;> linarith
    have hdmem : morseDelta ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      ⟨by linarith [morseDelta_pos], by linarith [morseDelta_lt]⟩
    have hndmem : -morseDelta ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      ⟨by linarith [morseDelta_lt], by linarith [morseDelta_pos]⟩
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 := morsePhi_strictMono hpmem hndmem hlt
      rw [morsePhi_morsePsi_open hsmem, morsePhi_neg, hmd] at h1
      linarith [hs.1]
    · by_contra hlt
      push Not at hlt
      have h1 := morsePhi_strictMono hdmem hpmem hlt
      rw [morsePhi_morsePsi_open hsmem, hmd] at h1
      linarith [hs.2]
  have hcov := intervalIntegral.integral_comp_mul_deriv' (f := morsePsi) (f' := deriv morsePsi)
    (g := F) hderiv hcont' (hF.mono himg)
  rw [morsePsi_neg_eta] at hcov
  exact hcov.symm

private lemma cos_pi_morsePsi_rpow {s : ℝ} (hs : s ∈ Icc (-morseEta) morseEta) (x : ℝ) :
    Real.cos (Real.pi * morsePsi s) ^ (x / 2) = Real.exp (-x * s ^ 2 / 4) := by
  have hsmem := mem_open_of_mem_Icc hs
  have hpmem : morsePsi s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have := abs_lt.mp (abs_morsePsi_lt_open hsmem); constructor <;> linarith
  have hcos_pos : 0 < Real.cos (Real.pi * morsePsi s) := cos_pi_mul_pos hpmem
  rw [Real.rpow_def_of_pos hcos_pos]
  congr 1
  have hsq := morsePhi_sq hpmem
  rw [morsePhi_morsePsi_open hsmem] at hsq
  unfold logCos at hsq
  linear_combination (x / 4) * hsq

private lemma logCos_morsePsi {s : ℝ} (hs : s ∈ Icc (-morseEta) morseEta) :
    logCos (morsePsi s) = -s ^ 2 / 2 := by
  have hsmem := mem_open_of_mem_Icc hs
  have hpmem : morsePsi s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have := abs_lt.mp (abs_morsePsi_lt_open hsmem); constructor <;> linarith
  have hsq := morsePhi_sq hpmem
  rw [morsePhi_morsePsi_open hsmem] at hsq
  linarith

private lemma morse_core_laplace_bound (j p K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∫ s in (-morseEta)..morseEta,
          morseH j s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) -
        ∑ k ∈ Finset.range (K + 1),
          (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
          (2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
            (x ^ (k + p) * Real.sqrt x))| ≤
      C / (x ^ (K + 1 + p) * Real.sqrt x) := by
  obtain ⟨M, hM0, hM⟩ := even_taylor_bound morseEta_pos (fun s hs => morseH_contDiffAt j hs)
    (fun s hs => morseH_even j hs) K
  obtain ⟨Cexp, hCexp0, hCexp⟩ := exp_neg_mul_le_inv_pow
    (c := morseEta ^ 2 / 8) (div_pos (sq_pos_of_pos morseEta_pos) (by norm_num)) (K + 2 + p)
  let c : ℕ → ℝ := fun k => iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)
  have htails' : ∀ k : ℕ, ∃ Ck' : ℝ, 0 ≤ Ck' ∧ ∀ x : ℝ, 2 ≤ x →
      |(∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) -
        2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
          (x ^ (k + p) * Real.sqrt x)| ≤
      Ck' * Real.exp (-x * morseEta ^ 2 / 8) :=
    fun k => gaussian_moment_tail_bound (k + p) morseEta_pos
  choose Ck' hCk'0 hCk' using htails'
  let Ctot : ℝ :=
    M * (2 * (4 : ℝ) ^ (K + 1 + p) * Real.Gamma (((K + 1 + p : ℕ) : ℝ) + 1 / 2)) +
    (∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * Cexp
  have hGamma_pos : 0 < Real.Gamma (((K + 1 + p : ℕ) : ℝ) + 1 / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hCtot0 : 0 ≤ Ctot := by
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range (K + 1), |c k| * Ck' k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hCk'0 k)
    dsimp only [Ctot]
    positivity
  refine ⟨Ctot, hCtot0, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hle : -morseEta ≤ morseEta := by linarith [morseEta_pos]
  let P : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (K + 1), c k * s ^ (2 * k)
  -- Split integral into (morseH j - P) and P
  have hint_H : IntervalIntegrable
      (fun s => morseH j s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4))
      volume (-morseEta) morseEta := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    have hcH : ContinuousOn (morseH j) (Icc (-morseEta) morseEta) :=
      fun s hs => (morseH_contDiffAt j hs).continuousAt.continuousWithinAt
    exact (hcH.mul (continuous_pow (2 * p)).continuousOn).mul
      (Real.continuous_exp.comp (by fun_prop)).continuousOn
  have hint_P : IntervalIntegrable
      (fun s => P s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4))
      volume (-morseEta) morseEta := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    have hcP : Continuous P := by
      dsimp only [P]; fun_prop
    exact (hcP.continuousOn.mul (continuous_pow (2 * p)).continuousOn).mul
      (Real.continuous_exp.comp (by fun_prop)).continuousOn
  have hP_int : (∫ s in (-morseEta)..morseEta, P s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) =
      ∑ k ∈ Finset.range (K + 1), c k *
        ∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4) := by
    have hrew : ∀ s : ℝ, P s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4) =
        ∑ k ∈ Finset.range (K + 1), c k * (s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) := by
      intro s
      dsimp only [P]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show 2 * (k + p) = 2 * k + 2 * p by ring, pow_add]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
    · intro k _
      refine Continuous.intervalIntegrable (by fun_prop) _ _
  -- Triangle inequality: remainder part + tail part
  have hsplit : (∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) -
      ∑ k ∈ Finset.range (K + 1), c k *
        (2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
          (x ^ (k + p) * Real.sqrt x)) =
      (∫ s in (-morseEta)..morseEta, (morseH j s - P s) * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) +
      ∑ k ∈ Finset.range (K + 1), c k *
        ((∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) -
          2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
            (x ^ (k + p) * Real.sqrt x)) := by
    have hsub_int : (∫ s in (-morseEta)..morseEta, (morseH j s - P s) * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) =
        (∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) -
        (∫ s in (-morseEta)..morseEta, P s * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)) := by
      rw [← intervalIntegral.integral_sub hint_H hint_P]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hsub_int, hP_int]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hrem_bd : |∫ s in (-morseEta)..morseEta, (morseH j s - P s) * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)| ≤
      M * (2 * (4 : ℝ) ^ (K + 1 + p) * Real.Gamma (((K + 1 + p : ℕ) : ℝ) + 1 / 2)) /
        (x ^ (K + 1 + p) * Real.sqrt x) := by
    have h1 : |∫ s in (-morseEta)..morseEta, (morseH j s - P s) * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)| ≤
        ∫ s in (-morseEta)..morseEta, M * (s ^ (2 * (K + 1 + p)) * Real.exp (-x * s ^ 2 / 4)) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine Eventually.of_forall fun s hs => ?_
      have hs_Icc : s ∈ Icc (-morseEta) morseEta := ⟨hs.1.le, hs.2⟩
      have hsp0 : 0 ≤ s ^ (2 * p) := pow_two_mul_nonneg s p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hsp0]
      have hMs : |morseH j s - P s| ≤ M * |s| ^ (2 * K + 2) := hM s hs_Icc
      have habs_pow : |s| ^ (2 * K + 2) * s ^ (2 * p) = s ^ (2 * (K + 1 + p)) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul, sq_abs, ← pow_mul, ← pow_add]
        congr 1; ring
      calc |morseH j s - P s| * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)
          ≤ (M * |s| ^ (2 * K + 2)) * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4) := by gcongr
        _ = M * (s ^ (2 * (K + 1 + p)) * Real.exp (-x * s ^ 2 / 4)) := by
            rw [mul_assoc, mul_assoc, ← mul_assoc (|s| ^ (2 * K + 2)), habs_pow]
    calc _ ≤ ∫ s in (-morseEta)..morseEta, M * (s ^ (2 * (K + 1 + p)) * Real.exp (-x * s ^ 2 / 4)) := h1
      _ = M * ∫ s in (-morseEta)..morseEta, s ^ (2 * (K + 1 + p)) * Real.exp (-x * s ^ 2 / 4) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ M * ∫ s : ℝ, s ^ (2 * (K + 1 + p)) * Real.exp (-x * s ^ 2 / 4) := by
          gcongr
          rw [intervalIntegral.integral_of_le hle]
          exact setIntegral_le_integral (gaussian_moment_integrable (K + 1 + p) hxpos)
            (Eventually.of_forall fun s =>
              mul_nonneg (pow_two_mul_nonneg s (K + 1 + p)) (Real.exp_pos _).le)
      _ = M * (2 * (4 : ℝ) ^ (K + 1 + p) * Real.Gamma (((K + 1 + p : ℕ) : ℝ) + 1 / 2)) /
            (x ^ (K + 1 + p) * Real.sqrt x) := by
          rw [gaussian_moment_eq (K + 1 + p) hxpos]; ring
  have htail_bd : |∑ k ∈ Finset.range (K + 1), c k *
        ((∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) -
          2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
            (x ^ (k + p) * Real.sqrt x))| ≤
      ((∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * Cexp) / (x ^ (K + 1 + p) * Real.sqrt x) := by
    have hsum_le : |∑ k ∈ Finset.range (K + 1), c k *
          ((∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) -
            2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
              (x ^ (k + p) * Real.sqrt x))| ≤
        (∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * Real.exp (-x * morseEta ^ 2 / 8) := by
      calc _ ≤ ∑ k ∈ Finset.range (K + 1), |c k *
              ((∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) -
                2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
                  (x ^ (k + p) * Real.sqrt x))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1), |c k| * (Ck' k * Real.exp (-x * morseEta ^ 2 / 8)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]; gcongr; exact hCk' k x hx
        _ = (∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * Real.exp (-x * morseEta ^ 2 / 8) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hexp_x : Real.exp (-x * morseEta ^ 2 / 8) ≤ Cexp / (x ^ (K + 1 + p) * Real.sqrt x) := by
      have h1 := hCexp x (by linarith)
      rw [show -(morseEta ^ 2 / 8) * x = -x * morseEta ^ 2 / 8 by ring] at h1
      have hsq_le : Real.sqrt x ≤ x := by
        have hx1 : (1 : ℝ) ≤ x := by linarith
        nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x]
      have hden_le : x ^ (K + 1 + p) * Real.sqrt x ≤ x ^ (K + 2 + p) := by
        rw [show K + 2 + p = (K + 1 + p) + 1 by ring, pow_succ]
        gcongr
      calc Real.exp (-x * morseEta ^ 2 / 8)
          ≤ Cexp / x ^ (K + 2 + p) := h1
        _ ≤ Cexp / (x ^ (K + 1 + p) * Real.sqrt x) := by gcongr
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range (K + 1), |c k| * Ck' k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hCk'0 k)
    calc _ ≤ (∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * Real.exp (-x * morseEta ^ 2 / 8) := hsum_le
      _ ≤ (∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * (Cexp / (x ^ (K + 1 + p) * Real.sqrt x)) := by
          gcongr
      _ = ((∑ k ∈ Finset.range (K + 1), |c k| * Ck' k) * Cexp) / (x ^ (K + 1 + p) * Real.sqrt x) := by
          ring
  calc _ ≤ |∫ s in (-morseEta)..morseEta, (morseH j s - P s) * s ^ (2 * p) * Real.exp (-x * s ^ 2 / 4)| +
        |∑ k ∈ Finset.range (K + 1), c k *
          ((∫ s in (-morseEta)..morseEta, s ^ (2 * (k + p)) * Real.exp (-x * s ^ 2 / 4)) -
            2 * (4 : ℝ) ^ (k + p) * Real.Gamma (((k + p : ℕ) : ℝ) + 1 / 2) /
              (x ^ (k + p) * Real.sqrt x))| := abs_add_le _ _
    _ ≤ Ctot / (x ^ (K + 1 + p) * Real.sqrt x) := by
        dsimp only [Ctot]; rw [add_div]; linarith

private lemma cos_tail_bound {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), d ≤ |t| →
      ∀ x : ℝ, 0 < x → Real.cos (Real.pi * t) ^ (x / 2) ≤ Real.exp (-c * x) := by
  have hcosd_pos : 0 < Real.cos (Real.pi * d) := cos_pi_mul_pos ⟨by linarith, hd1⟩
  have hcosd_lt1 : Real.cos (Real.pi * d) < 1 := by
    have hsin_pos : 0 < Real.sin (Real.pi * d) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsq : Real.cos (Real.pi * d) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * d), sq_pos_of_pos hsin_pos]
    nlinarith
  let c : ℝ := -Real.log (Real.cos (Real.pi * d)) / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    have := Real.log_neg hcosd_pos hcosd_lt1
    linarith
  refine ⟨c, hc_pos, fun t ht hdt x hx => ?_⟩
  have habs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hcos_eq : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
    cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * d) := by
    rw [hcos_eq]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  calc Real.cos (Real.pi * t) ^ (x / 2)
      ≤ Real.cos (Real.pi * d) ^ (x / 2) := Real.rpow_le_rpow hcos_nn hcos_le (by linarith)
    _ = Real.exp (-c * x) := by
        rw [Real.rpow_def_of_pos hcosd_pos]
        congr 1; dsimp only [c]; ring

private lemma gammaMoment_asymp (j K : ℕ) :
    Tendsto (fun x : ℝ =>
      x ^ K * (gammaMoment j x - ∑ k ∈ Finset.range (K + 1), coeffA k j / x ^ k))
      atTop (nhds 0) := by
  obtain ⟨Ccore, hCcore0, hCcore⟩ := morse_core_laplace_bound j 0 K
  obtain ⟨ctail, hctail_pos, hctail⟩ := cos_tail_bound morseDelta_pos (by linarith [morseDelta_lt])
  obtain ⟨Cexp, hCexp0, hCexp⟩ := exp_neg_mul_le_inv_pow hctail_pos (K + 2)
  let pref : ℝ := Real.sqrt Real.pi * ((2 * Real.pi) ^ (2 * j) / ((2 * j).factorial : ℝ))
  have hpref0 : 0 ≤ pref := by dsimp only [pref]; positivity
  let C : ℝ := pref * (Ccore + Cexp)
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hbound : ∀ x : ℝ, 2 ≤ x →
      |x ^ K * (gammaMoment j x - ∑ k ∈ Finset.range (K + 1), coeffA k j / x ^ k)| ≤ C / x := by
    intro x hx
    have hxpos : 0 < x := by linarith
    rw [gammaMoment_eq_integral j hxpos]
    have hsqrt_split : Real.sqrt (Real.pi * x) * ((2 * Real.pi) ^ (2 * j) / ((2 * j).factorial : ℝ)) =
        pref * Real.sqrt x := by
      rw [Real.sqrt_mul Real.pi_pos.le]; dsimp only [pref]; ring
    rw [hsqrt_split]
    -- Split [-1/2, 1/2] into [-1/2, -δ], [-δ, δ], [δ, 1/2]
    let f : ℝ → ℝ := fun t => t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)
    have hf_cont : ContinuousOn f (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      refine (continuous_pow (2 * j)).continuousOn.mul ?_
      refine ContinuousOn.rpow_const
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn ?_
      intro _ _; right; linarith
    have hi1 : IntervalIntegrable f volume (-1 / 2 : ℝ) (-morseDelta) :=
      (hf_cont.mono (Icc_subset_Icc_right (by linarith [morseDelta_pos, morseDelta_lt]))).intervalIntegrable_of_Icc
        (by linarith [morseDelta_lt])
    have hi2 : IntervalIntegrable f volume (-morseDelta) morseDelta :=
      (hf_cont.mono (Icc_subset_Icc (by linarith [morseDelta_lt]) (by linarith [morseDelta_lt]))).intervalIntegrable_of_Icc
        (by linarith [morseDelta_pos])
    have hi3 : IntervalIntegrable f volume morseDelta (1 / 2 : ℝ) :=
      (hf_cont.mono (Icc_subset_Icc_left (by linarith [morseDelta_pos, morseDelta_lt]))).intervalIntegrable_of_Icc
        (by linarith [morseDelta_lt])
    have hsplit : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t) =
        (∫ t in (-morseDelta)..morseDelta, f t) +
        ((∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t) + (∫ t in morseDelta..(1 / 2 : ℝ), f t)) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
      linarith
    have hcore_eq : (∫ t in (-morseDelta)..morseDelta, f t) =
        ∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * 0) * Real.exp (-x * s ^ 2 / 4) := by
      rw [change_of_var_morse (hf_cont.mono (Icc_subset_Icc (by linarith [morseDelta_lt])
        (by linarith [morseDelta_lt])))]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [morseEta_pos] : -morseEta ≤ morseEta)] at hs
      dsimp only [f, morseH]
      rw [cos_pi_morsePsi_rpow hs x]
      simp [mul_left_comm, mul_comm]
    have hsum_eq : (∑ k ∈ Finset.range (K + 1), coeffA k j / x ^ k) =
        pref * Real.sqrt x *
          ∑ k ∈ Finset.range (K + 1),
            (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
            (2 * (4 : ℝ) ^ (k + 0) * Real.Gamma (((k + 0 : ℕ) : ℝ) + 1 / 2) /
              (x ^ (k + 0) * Real.sqrt x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [coeffA, pref]
      have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      simp only [add_zero]
      field_simp [hsq]
    have htail_bd : |(∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t) +
        (∫ t in morseDelta..(1 / 2 : ℝ), f t)| ≤ Real.exp (-ctail * x) := by
      have hb1 : |∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t| ≤
          Real.exp (-ctail * x) * (1 / 2 - morseDelta) := by
        rw [← Real.norm_eq_abs]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
          (a := -1 / 2) (b := -morseDelta) (C := Real.exp (-ctail * x)) fun t ht => by
          rw [Set.uIoc_of_le (by linarith [morseDelta_lt])] at ht
          have ht_Icc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
            ⟨ht.1.le, by linarith [ht.2, morseDelta_pos]⟩
          have hdt : morseDelta ≤ |t| := by
            rw [abs_of_neg (by linarith [ht.2, morseDelta_pos])]; linarith [ht.2]
          have ht1 : |t| ≤ 1 := by
            have := abs_le.mpr ⟨by linarith [ht_Icc.1], ht_Icc.2⟩; linarith
          have hcos_nn : 0 ≤ Real.cos (Real.pi * t) ^ (x / 2) :=
            Real.rpow_nonneg (cos_nonneg_of_mem_Icc
              ⟨by nlinarith [ht_Icc.1, Real.pi_pos], by nlinarith [ht_Icc.2, Real.pi_pos]⟩) _
          dsimp only [f]
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hcos_nn]
          calc |t| ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)
              ≤ 1 ^ (2 * j) * Real.exp (-ctail * x) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht1 (2 * j))
                  (hctail t ht_Icc hdt x hxpos) hcos_nn (by norm_num)
            _ = Real.exp (-ctail * x) := by simp
        have hlen : |-morseDelta - (-1 / 2 : ℝ)| = 1 / 2 - morseDelta := by
          rw [show -morseDelta - (-1 / 2 : ℝ) = 1 / 2 - morseDelta by ring,
            abs_of_pos (by linarith [morseDelta_lt])]
        rwa [hlen] at h
      have hb2 : |∫ t in morseDelta..(1 / 2 : ℝ), f t| ≤
          Real.exp (-ctail * x) * (1 / 2 - morseDelta) := by
        rw [← Real.norm_eq_abs]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
          (a := morseDelta) (b := 1 / 2) (C := Real.exp (-ctail * x)) fun t ht => by
          rw [Set.uIoc_of_le (by linarith [morseDelta_lt])] at ht
          have ht_Icc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
            ⟨by linarith [ht.1, morseDelta_pos], ht.2⟩
          have hdt : morseDelta ≤ |t| := by
            rw [abs_of_pos (by linarith [ht.1, morseDelta_pos])]; linarith [ht.1]
          have ht1 : |t| ≤ 1 := by
            have := abs_le.mpr ⟨by linarith [ht_Icc.1], ht_Icc.2⟩; linarith
          have hcos_nn : 0 ≤ Real.cos (Real.pi * t) ^ (x / 2) :=
            Real.rpow_nonneg (cos_nonneg_of_mem_Icc
              ⟨by nlinarith [ht_Icc.1, Real.pi_pos], by nlinarith [ht_Icc.2, Real.pi_pos]⟩) _
          dsimp only [f]
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hcos_nn]
          calc |t| ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)
              ≤ 1 ^ (2 * j) * Real.exp (-ctail * x) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht1 (2 * j))
                  (hctail t ht_Icc hdt x hxpos) hcos_nn (by norm_num)
            _ = Real.exp (-ctail * x) := by simp
        have hlen : |1 / 2 - morseDelta| = 1 / 2 - morseDelta :=
          abs_of_pos (by linarith [morseDelta_lt])
        rwa [hlen] at h
      calc _ ≤ |∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t| + |∫ t in morseDelta..(1 / 2 : ℝ), f t| :=
            abs_add_le _ _
        _ ≤ Real.exp (-ctail * x) * (1 / 2 - morseDelta) +
              Real.exp (-ctail * x) * (1 / 2 - morseDelta) := by linarith
        _ = Real.exp (-ctail * x) * (1 - 2 * morseDelta) := by ring
        _ ≤ Real.exp (-ctail * x) * 1 := by
            gcongr; linarith [morseDelta_pos]
        _ = Real.exp (-ctail * x) := mul_one _
    have hdiff_eq :
        pref * Real.sqrt x * (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t) -
          ∑ k ∈ Finset.range (K + 1), coeffA k j / x ^ k =
        pref * Real.sqrt x *
          (((∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * 0) * Real.exp (-x * s ^ 2 / 4)) -
            ∑ k ∈ Finset.range (K + 1),
              (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
              (2 * (4 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / (x ^ k * Real.sqrt x))) +
           ((∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t) + (∫ t in morseDelta..(1 / 2 : ℝ), f t))) := by
      rw [hsum_eq, hsplit, hcore_eq]
      simp only [add_zero]
      ring
    rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hxpos.le K),
      abs_of_nonneg hpref0, abs_of_nonneg (Real.sqrt_nonneg x)]
    have hcore_x := hCcore x hx
    simp only [add_zero] at hcore_x
    have hexp_x : Real.exp (-ctail * x) ≤ Cexp / (x ^ (K + 1) * Real.sqrt x) := by
      have h1 := hCexp x (by linarith)
      have hsq_le : Real.sqrt x ≤ x := by
        nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x]
      have hden_le : x ^ (K + 1) * Real.sqrt x ≤ x ^ (K + 2) := by
        rw [show K + 2 = (K + 1) + 1 by ring, pow_succ x (K + 1)]
        exact mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hxpos.le (K + 1))
      exact h1.trans (div_le_div_of_nonneg_left hCexp0 (by positivity) hden_le)
    have hinner :
        |((∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * 0) * Real.exp (-x * s ^ 2 / 4)) -
            ∑ k ∈ Finset.range (K + 1),
              (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
              (2 * (4 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / (x ^ k * Real.sqrt x))) +
          ((∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t) + (∫ t in morseDelta..(1 / 2 : ℝ), f t))| ≤
        (Ccore + Cexp) / (x ^ (K + 1) * Real.sqrt x) := by
      calc _ ≤ |(∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * 0) * Real.exp (-x * s ^ 2 / 4)) -
                ∑ k ∈ Finset.range (K + 1),
                  (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
                  (2 * (4 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / (x ^ k * Real.sqrt x))| +
              |(∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t) + (∫ t in morseDelta..(1 / 2 : ℝ), f t)| :=
            abs_add_le _ _
        _ ≤ Ccore / (x ^ (K + 1) * Real.sqrt x) + Cexp / (x ^ (K + 1) * Real.sqrt x) := by
            linarith [hcore_x, htail_bd, hexp_x]
        _ = (Ccore + Cexp) / (x ^ (K + 1) * Real.sqrt x) := by rw [add_div]
    calc x ^ K * (pref * Real.sqrt x *
            |((∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * 0) * Real.exp (-x * s ^ 2 / 4)) -
              ∑ k ∈ Finset.range (K + 1),
                (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
                (2 * (4 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / (x ^ k * Real.sqrt x))) +
             ((∫ t in (-1 / 2 : ℝ)..(-morseDelta), f t) + (∫ t in morseDelta..(1 / 2 : ℝ), f t))|)
        ≤ x ^ K * (pref * Real.sqrt x * ((Ccore + Cexp) / (x ^ (K + 1) * Real.sqrt x))) := by
          gcongr
      _ = C / x := by
          dsimp only [C]
          have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
          rw [pow_succ]
          field_simp [hsq, hxpos.ne']
  refine squeeze_zero_norm' (a := fun x => C / x) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    simpa only [Real.norm_eq_abs] using hbound x hx
  · simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero

private lemma central_moment_asymp (j J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          (∫ t in (-morseDelta)..morseDelta,
            t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
        (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
          ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
            (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
            coeffA k j / Real.pi ^ (2 * j)| ≤
      C / (x ^ (J + 1) * Real.sqrt x) := by
  obtain ⟨Ccore, hCcore0, hCcore⟩ := morse_core_laplace_bound j (2 * j) J
  let C : ℝ := Ccore / (((2 * j).factorial : ℝ) * (4 : ℝ) ^ j)
  refine ⟨C, by positivity, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hcont : ContinuousOn
      (fun t : ℝ => t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2))
      (Icc (-morseDelta) morseDelta) := by
    have hlog_cont : ContinuousOn logCos (Icc (-morseDelta) morseDelta) := by
      intro t ht
      have ht_oo : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
        ⟨by linarith [ht.1, morseDelta_lt], by linarith [ht.2, morseDelta_lt]⟩
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.log
        (cos_pi_mul_pos ht_oo).ne').continuousWithinAt
    refine ((continuous_pow (2 * j)).continuousOn.mul (hlog_cont.pow (2 * j))).mul ?_
    refine ContinuousOn.rpow_const
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn ?_
    intro _ _; right; linarith
  have hcov : (∫ t in (-morseDelta)..morseDelta,
        t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) =
      (1 / (4 : ℝ) ^ j) *
        ∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * (2 * j)) * Real.exp (-x * s ^ 2 / 4) := by
    rw [change_of_var_morse hcont, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith [morseEta_pos] : -morseEta ≤ morseEta)] at hs
    rw [logCos_morsePsi hs, cos_pi_morsePsi_rpow hs x]
    dsimp only [morseH]
    have hpow : (-s ^ 2 / 2) ^ (2 * j) = (1 / (4 : ℝ) ^ j) * s ^ (2 * (2 * j)) := by
      rw [show -s ^ 2 / 2 = -(s ^ 2 / 2) by ring, pow_mul, neg_sq, div_pow, ← pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow, ← pow_mul]
      ring
    rw [hpow]; ring
  have hsum_eq : (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
        ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
          (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
          coeffA k j / Real.pi ^ (2 * j) =
      (x ^ (2 * j) / (((2 * j).factorial : ℝ) * (4 : ℝ) ^ j)) *
        ∑ k ∈ Finset.range (J + 1),
          (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
          (2 * (4 : ℝ) ^ (k + 2 * j) * Real.Gamma (((k + 2 * j : ℕ) : ℝ) + 1 / 2) /
            (x ^ (k + 2 * j) * Real.sqrt x)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [coeffA]
    have hG : Real.Gamma (((k + 2 * j : ℕ) : ℝ) + 1 / 2) =
        (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) * Real.Gamma ((k : ℝ) + 1 / 2) := by
      rw [show ((k + 2 * j : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + ((2 * j : ℕ) : ℝ) by
        push_cast; ring]
      exact gamma_add_nat_eq_prod (by positivity) (2 * j)
    rw [hG, pow_add, pow_add, mul_pow, show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by
      rw [pow_mul]; norm_num, show (4 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j * (4 : ℝ) ^ j by
      rw [two_mul, pow_add]]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfac : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hx2j : x ^ (2 * j) ≠ 0 := pow_ne_zero _ hxpos.ne'
    have hxk : x ^ k ≠ 0 := pow_ne_zero _ hxpos.ne'
    field_simp [hsqpi, hsqx, hpi, hfac, h4, hx2j, hxk]
  rw [hcov, hsum_eq]
  have hfactor :
      (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          ((1 / (4 : ℝ) ^ j) *
            ∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * (2 * j)) * Real.exp (-x * s ^ 2 / 4)) -
        (x ^ (2 * j) / (((2 * j).factorial : ℝ) * (4 : ℝ) ^ j)) *
          ∑ k ∈ Finset.range (J + 1),
            (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
            (2 * (4 : ℝ) ^ (k + 2 * j) * Real.Gamma (((k + 2 * j : ℕ) : ℝ) + 1 / 2) /
              (x ^ (k + 2 * j) * Real.sqrt x)) =
      (x ^ (2 * j) / (((2 * j).factorial : ℝ) * (4 : ℝ) ^ j)) *
        ((∫ s in (-morseEta)..morseEta, morseH j s * s ^ (2 * (2 * j)) * Real.exp (-x * s ^ 2 / 4)) -
          ∑ k ∈ Finset.range (J + 1),
            (iteratedDeriv (2 * k) (morseH j) 0 / ((2 * k).factorial : ℝ)) *
            (2 * (4 : ℝ) ^ (k + 2 * j) * Real.Gamma (((k + 2 * j : ℕ) : ℝ) + 1 / 2) /
              (x ^ (k + 2 * j) * Real.sqrt x))) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (2 * j) / (((2 * j).factorial : ℝ) * (4 : ℝ) ^ j))]
  calc _ ≤ (x ^ (2 * j) / (((2 * j).factorial : ℝ) * (4 : ℝ) ^ j)) *
          (Ccore / (x ^ (J + 1 + 2 * j) * Real.sqrt x)) := by
        gcongr; exact hCcore x hx
    _ = C / (x ^ (J + 1) * Real.sqrt x) := by
        dsimp only [C]
        rw [pow_add]
        have hx2j : x ^ (2 * j) ≠ 0 := pow_ne_zero _ hxpos.ne'
        have hfac : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hx2j, hfac, h4]

/-! ## Part 3: Central Cut-Off Integral Expansion -/

private noncomputable def bumpObj : ContDiffBump (0 : ℝ) where
  rIn := morseDelta / 4
  rOut := morseDelta / 2
  rIn_pos := by linarith [morseDelta_pos]
  rIn_lt_rOut := by linarith [morseDelta_pos]

private noncomputable def chi (t : ℝ) : ℝ :=
  (bumpObj t + bumpObj (-t)) / 2

private lemma chi_neg (t : ℝ) : chi (-t) = chi t := by
  unfold chi; ring

private lemma chi_nonneg (t : ℝ) : 0 ≤ chi t := by
  unfold chi; linarith [bumpObj.nonneg' t, bumpObj.nonneg' (-t)]

private lemma chi_le_one (t : ℝ) : chi t ≤ 1 := by
  unfold chi; linarith [bumpObj.le_one (x := t), bumpObj.le_one (x := -t)]

private lemma chi_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) chi := by
  unfold chi
  exact (bumpObj.contDiff.add (bumpObj.contDiff.comp contDiff_neg)).div_const 2

private lemma chi_eq_one {t : ℝ} (ht : |t| ≤ morseDelta / 4) : chi t = 1 := by
  have h1 : t ∈ Metric.closedBall (0 : ℝ) bumpObj.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, bumpObj] using ht
  have h2 : -t ∈ Metric.closedBall (0 : ℝ) bumpObj.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, bumpObj] using ht
  unfold chi
  rw [bumpObj.one_of_mem_closedBall h1, bumpObj.one_of_mem_closedBall h2]
  norm_num

private lemma chi_eq_zero {t : ℝ} (ht : morseDelta / 2 ≤ |t|) : chi t = 0 := by
  have h1 : t ∉ Function.support bumpObj := by
    rw [bumpObj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    change ¬|t| < morseDelta / 2
    linarith
  have h2 : -t ∉ Function.support bumpObj := by
    rw [bumpObj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg]
    change ¬|t| < morseDelta / 2
    linarith
  rw [Function.notMem_support] at h1 h2
  unfold chi
  rw [h1, h2]
  norm_num

private noncomputable def Phi (t : ℝ) : ℝ :=
  (1 / 2 + t) * logCos t

private noncomputable def centralF (x t : ℝ) : ℝ :=
  chi t * Real.exp (x * Phi t)

private lemma logCos_bounds :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ 0 < cHi ∧ ∀ t ∈ Icc (-morseDelta) morseDelta,
      cLo * t ^ 2 ≤ -logCos t ∧ -logCos t ≤ cHi * t ^ 2 := by
  have hQcont : ContinuousOn morseQ (Icc (-morseDelta) morseDelta) := fun t ht =>
    (morseQ_contDiffAt ⟨by linarith [ht.1, morseDelta_lt],
      by linarith [ht.2, morseDelta_lt]⟩).continuousAt.continuousWithinAt
  have hne : (Icc (-morseDelta) morseDelta).Nonempty :=
    ⟨0, by linarith [morseDelta_pos], morseDelta_pos.le⟩
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn hne hQcont
  obtain ⟨tmax, htmax_mem, htmax⟩ := isCompact_Icc.exists_isMaxOn hne hQcont
  have hQmin : 0 < morseQ tmin :=
    morseQ_pos ⟨by linarith [htmin_mem.1, morseDelta_lt], by linarith [htmin_mem.2, morseDelta_lt]⟩
  have hQmax : 0 < morseQ tmax :=
    morseQ_pos ⟨by linarith [htmax_mem.1, morseDelta_lt], by linarith [htmax_mem.2, morseDelta_lt]⟩
  refine ⟨morseQ tmin / 2, morseQ tmax / 2, half_pos hQmin, half_pos hQmax, fun t ht => ?_⟩
  have hsq : -logCos t = t ^ 2 * (morseQ t / 2) := by
    have h := morseG_eq_sq_mul_morseQ t
    unfold morseG at h
    linarith
  have hlo : morseQ tmin ≤ morseQ t := htmin ht
  have hhi : morseQ t ≤ morseQ tmax := htmax ht
  rw [hsq]
  constructor
  · nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg t]

private lemma exp_taylor_remainder (w : ℝ) (N : ℕ) :
    |Real.exp w - ∑ r ∈ Finset.range (N + 1), w ^ r / (r.factorial : ℝ)| ≤
      |w| ^ (N + 1) / ((N + 1).factorial : ℝ) * Real.exp |w| := by
  have hsum_w : HasSum (fun k : ℕ => w ^ k / (k.factorial : ℝ)) (Real.exp w) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℝ) w).hasSum
  have htail := (hasSum_nat_add_iff' (N + 1)).mpr hsum_w
  have hsum_abs : HasSum (fun k : ℕ => |w| ^ k / (k.factorial : ℝ)) (Real.exp |w|) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℝ) |w|).hasSum
  have hdom_hasSum : HasSum
      (fun k : ℕ => (|w| ^ (N + 1) / ((N + 1).factorial : ℝ)) * (|w| ^ k / (k.factorial : ℝ)))
      ((|w| ^ (N + 1) / ((N + 1).factorial : ℝ)) * Real.exp |w|) :=
    hsum_abs.mul_left _
  have hle : ∀ k : ℕ, ‖w ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)‖ ≤
      (|w| ^ (N + 1) / ((N + 1).factorial : ℝ)) * (|w| ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((k + (N + 1)).factorial : ℝ)),
      pow_add]
    have hfac_nat : k.factorial * (N + 1).factorial ≤ (k + (N + 1)).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k (N + 1))
      rw [Nat.add_sub_cancel_left] at hch
      have hpos : 1 ≤ (k + (N + 1)).choose k := Nat.choose_pos (Nat.le_add_right k (N + 1))
      calc k.factorial * (N + 1).factorial
          = 1 * k.factorial * (N + 1).factorial := by ring
        _ ≤ (k + (N + 1)).choose k * k.factorial * (N + 1).factorial := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
        _ = (k + (N + 1)).factorial := hch
    have hfac_le : (k.factorial : ℝ) * ((N + 1).factorial : ℝ) ≤ ((k + (N + 1)).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hnum_nn : 0 ≤ |w| ^ (N + 1) * |w| ^ k := by positivity
    calc |w| ^ k * |w| ^ (N + 1) / ((k + (N + 1)).factorial : ℝ)
        = (|w| ^ (N + 1) * |w| ^ k) / ((k + (N + 1)).factorial : ℝ) := by ring
      _ ≤ (|w| ^ (N + 1) * |w| ^ k) / ((k.factorial : ℝ) * ((N + 1).factorial : ℝ)) := by
          exact div_le_div_of_nonneg_left hnum_nn (by positivity) hfac_le
      _ = (|w| ^ (N + 1) / ((N + 1).factorial : ℝ)) * (|w| ^ k / (k.factorial : ℝ)) := by ring
  have hbd := norm_tsum_le_tsum_norm (htail.summable.norm)
  have hnorm_le : ∑' k : ℕ, ‖w ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)‖ ≤
      (|w| ^ (N + 1) / ((N + 1).factorial : ℝ)) * Real.exp |w| := by
    rw [← hdom_hasSum.tsum_eq]
    exact htail.summable.norm.tsum_le_tsum hle hdom_hasSum.summable
  rw [htail.tsum_eq, Real.norm_eq_abs] at hbd
  exact hbd.trans hnorm_le

private lemma integral_centralF_eq_Icc (x : ℝ) :
    (∫ t : ℝ, centralF x t) = ∫ t in (-morseDelta)..morseDelta, centralF x t := by
  have hle : -morseDelta ≤ morseDelta := by linarith [morseDelta_pos]
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1; ext t
  by_cases ht : t ∈ Ioc (-morseDelta) morseDelta
  · simp [Set.indicator_of_mem ht]
  · simp only [Set.indicator_of_notMem ht]
    have habs : morseDelta / 2 ≤ |t| := by
      rw [mem_Ioc] at ht
      rcases le_or_gt t (-morseDelta) with h1 | h1
      · rw [abs_of_neg (by linarith [morseDelta_pos])]; linarith [morseDelta_pos]
      · have h2 : morseDelta < t := by linarith [not_and.mp ht h1]
        rw [abs_of_pos (by linarith [morseDelta_pos])]; linarith [morseDelta_pos]
    unfold centralF
    rw [chi_eq_zero habs, zero_mul]

private lemma centralF_exp_decomp {t : ℝ} (ht : t ∈ Icc (-morseDelta) morseDelta) (x : ℝ) :
    Real.exp (x * Phi t) = Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (x * t * logCos t) := by
  have ht_oo : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    ⟨by linarith [ht.1, morseDelta_lt], by linarith [ht.2, morseDelta_lt]⟩
  rw [Real.rpow_def_of_pos (cos_pi_mul_pos ht_oo), ← Real.exp_add]
  congr 1; unfold Phi logCos; ring

private lemma central_integral_asymp_x (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∫ t : ℝ, centralF x t) -
        (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
          ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
              coeffA k j / Real.pi ^ (2 * j)| ≤
      C / (x ^ (J + 1) * Real.sqrt x) := by
  obtain ⟨cLo, cHi, hcLo, hcHi, hLbd⟩ := logCos_bounds
  -- Bound for each even term j ∈ 0..J from Part 2
  have hmom : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x : ℝ, 2 ≤ x →
      |(x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          (∫ t in (-morseDelta)..morseDelta,
            t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
        (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
          ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
            (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
            coeffA k j / Real.pi ^ (2 * j)| ≤
      Cj / (x ^ (J + 1) * Real.sqrt x) := fun j => central_moment_asymp j J
  choose Cj hCj0 hCj using hmom
  -- Tail bound for (chi t - 1) on morseDelta / 4 ≤ |t| ≤ morseDelta
  obtain ⟨cCut, hcCut_pos, hcCut⟩ := cos_tail_bound (d := morseDelta / 4)
    (by linarith [morseDelta_pos]) (by linarith [morseDelta_lt])
  have hcut_term : ∀ j : ℕ, ∃ Dj : ℝ, 0 ≤ Dj ∧ ∀ x : ℝ, 2 ≤ x →
      |(x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          (∫ t in (-morseDelta)..morseDelta,
            (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2))| ≤
      Dj / (x ^ (J + 1) * Real.sqrt x) := by
    intro j
    obtain ⟨Cexp, hCexp0, hCexp⟩ := exp_neg_mul_le_inv_pow hcCut_pos (J + 2 + 2 * j)
    let Mj : ℝ := (2 * morseDelta) * (cHi ^ (2 * j) / ((2 * j).factorial : ℝ)) * Cexp
    have hMd : 0 < morseDelta := morseDelta_pos
    refine ⟨Mj, by positivity, fun x hx => ?_⟩
    have hxpos : 0 < x := by linarith
    have hle : -morseDelta ≤ morseDelta := by linarith [morseDelta_pos]
    have hint_bd : |∫ t in (-morseDelta)..morseDelta,
          (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)| ≤
        (cHi ^ (2 * j) * Real.exp (-cCut * x)) * (2 * morseDelta) := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -morseDelta) (b := morseDelta) (C := cHi ^ (2 * j) * Real.exp (-cCut * x))
        (f := fun t => (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2))
        fun t ht => by
          rw [Set.uIoc_of_le hle] at ht
          have ht_Icc : t ∈ Icc (-morseDelta) morseDelta := ⟨ht.1.le, ht.2⟩
          by_cases hsmall : |t| ≤ morseDelta / 4
          · rw [chi_eq_one hsmall, sub_self, zero_mul, zero_mul, zero_mul, norm_zero]
            positivity
          · push Not at hsmall
            have hchi1 : |chi t - 1| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [chi_nonneg t, chi_le_one t]
            have ht1 : |t| ≤ 1 := by
              have := abs_le.mpr ht_Icc; linarith [morseDelta_lt]
            have hLle : |logCos t| ≤ cHi := by
              have hnegL : 0 ≤ -logCos t := le_trans (by positivity) (hLbd t ht_Icc).1
              rw [← abs_neg, abs_of_nonneg hnegL]
              calc -logCos t ≤ cHi * t ^ 2 := (hLbd t ht_Icc).2
                _ ≤ cHi * 1 := by
                    have htsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
                    nlinarith
                _ = cHi := mul_one _
            have hcos_nn : 0 ≤ Real.cos (Real.pi * t) ^ (x / 2) :=
              Real.rpow_nonneg (cos_pi_mul_pos ⟨by linarith [ht_Icc.1, morseDelta_lt],
                by linarith [ht_Icc.2, morseDelta_lt]⟩).le _
            have hcos_bd : Real.cos (Real.pi * t) ^ (x / 2) ≤ Real.exp (-cCut * x) :=
              hcCut t ⟨by linarith [ht_Icc.1, morseDelta_lt], by linarith [ht_Icc.2, morseDelta_lt]⟩
                hsmall.le x hxpos
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hcos_nn]
            calc |chi t - 1| * |t| ^ (2 * j) * |logCos t| ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)
                ≤ 1 * 1 ^ (2 * j) * cHi ^ (2 * j) * Real.exp (-cCut * x) := by gcongr
              _ = cHi ^ (2 * j) * Real.exp (-cCut * x) := by simp
      have hlen : |morseDelta - (-morseDelta)| = 2 * morseDelta := by
        rw [show morseDelta - (-morseDelta) = 2 * morseDelta by ring,
          abs_of_pos (by linarith [morseDelta_pos])]
      rwa [hlen] at h
    have hexp_bd : x ^ (2 * j) * Real.exp (-cCut * x) ≤ Cexp / (x ^ (J + 1) * Real.sqrt x) := by
      have h1 := hCexp x (by linarith)
      have hsq_le : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x]
      have hden_le : x ^ (J + 1) * Real.sqrt x * x ^ (2 * j) ≤ x ^ (J + 2 + 2 * j) := by
        rw [show J + 2 + 2 * j = (J + 1 + 1) + 2 * j by ring,
          pow_add x (J + 1 + 1) (2 * j), pow_succ x (J + 1)]
        have h1' : x ^ (J + 1) * Real.sqrt x ≤ x ^ (J + 1) * x :=
          mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hxpos.le _)
        exact mul_le_mul_of_nonneg_right h1' (pow_nonneg hxpos.le _)
      have h2 : Real.exp (-cCut * x) ≤ Cexp / (x ^ (J + 1) * Real.sqrt x * x ^ (2 * j)) :=
        h1.trans (div_le_div_of_nonneg_left hCexp0 (by positivity) hden_le)
      have hx2j : x ^ (2 * j) ≠ 0 := pow_ne_zero _ hxpos.ne'
      calc x ^ (2 * j) * Real.exp (-cCut * x)
          ≤ x ^ (2 * j) * (Cexp / (x ^ (J + 1) * Real.sqrt x * x ^ (2 * j))) := by gcongr
        _ = Cexp / (x ^ (J + 1) * Real.sqrt x) := by field_simp [hx2j]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (2 * j) / ((2 * j).factorial : ℝ))]
    calc (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          |∫ t in (-morseDelta)..morseDelta,
            (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)|
        ≤ (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
            ((cHi ^ (2 * j) * Real.exp (-cCut * x)) * (2 * morseDelta)) := by gcongr
      _ = (2 * morseDelta) * (cHi ^ (2 * j) / ((2 * j).factorial : ℝ)) *
            (x ^ (2 * j) * Real.exp (-cCut * x)) := by ring
      _ ≤ (2 * morseDelta) * (cHi ^ (2 * j) / ((2 * j).factorial : ℝ)) *
            (Cexp / (x ^ (J + 1) * Real.sqrt x)) := by
          have : 0 ≤ 2 * morseDelta * (cHi ^ (2 * j) / ((2 * j).factorial : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_left hexp_bd this
      _ = Mj / (x ^ (J + 1) * Real.sqrt x) := by dsimp only [Mj]; ring
  choose Dj hDj0 hDj using hcut_term
  -- Remainder constant from Taylor expansion of exp(x * t * logCos t)
  let Crem : ℝ :=
    (cHi ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
    (2 * (4 : ℝ) ^ (3 * J + 3) * Real.Gamma (((3 * J + 3 : ℕ) : ℝ) + 1 / 2) /
      (((3 / 2 : ℝ) * cLo) ^ (3 * J + 3) * Real.sqrt ((3 / 2 : ℝ) * cLo)))
  have hCrem0 : 0 ≤ Crem := by
    have hG : 0 < Real.Gamma (((3 * J + 3 : ℕ) : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [Crem]; positivity
  let Ctot : ℝ := Crem + ∑ j ∈ Finset.range (J + 1), (Dj j + Cj j)
  have hCtot0 : 0 ≤ Ctot := by
    have hs : 0 ≤ ∑ j ∈ Finset.range (J + 1), (Dj j + Cj j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hDj0 j) (hCj0 j)
    linarith
  refine ⟨Ctot, hCtot0, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hle : -morseDelta ≤ morseDelta := by linarith [morseDelta_pos]
  rw [integral_centralF_eq_Icc x]
  -- Swap double sum in center
  have hcenter_swap :
      (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
        ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
          ∑ j ∈ Finset.range (k + 1),
            (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
            coeffA k j / Real.pi ^ (2 * j) =
      ∑ j ∈ Finset.range (J + 1),
        (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
          ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
            (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
            coeffA k j / Real.pi ^ (2 * j) := by
    have hinner : ∀ k ∈ Finset.range (J + 1),
        (∑ j ∈ Finset.range (k + 1),
          (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
          coeffA k j / Real.pi ^ (2 * j)) =
        ∑ j ∈ Finset.range (J + 1),
          (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
          coeffA k j / Real.pi ^ (2 * j) := by
      intro k hk
      have hkJ : k + 1 ≤ J + 1 := by
        have := Finset.mem_range.mp hk; omega
      refine Finset.sum_subset (Finset.range_mono hkJ) fun j _ hj => ?_
      have hkj : k < j := by
        simp only [Finset.mem_range] at hj; omega
      rw [coeffA_eq_zero_of_lt hkj]; ring
    calc _ = (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
            ∑ k ∈ Finset.range (J + 1),
              ∑ j ∈ Finset.range (J + 1), (1 / x ^ k) *
                (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
                coeffA k j / Real.pi ^ (2 * j) := by
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hinner k hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
            ∑ j ∈ Finset.range (J + 1),
              ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
                (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
                coeffA k j / Real.pi ^ (2 * j) := by
          rw [Finset.sum_comm]
      _ = _ := Finset.mul_sum _ _ _
  -- Odd terms integrate to 0
  have hlog_cont : ContinuousOn logCos (Icc (-morseDelta) morseDelta) := fun t ht => by
    have ht_oo : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      ⟨by linarith [ht.1, morseDelta_lt], by linarith [ht.2, morseDelta_lt]⟩
    have hc : ContinuousAt (fun u : ℝ => Real.cos (Real.pi * u)) t :=
      Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    exact (hc.log (cos_pi_mul_pos ht_oo).ne').continuousWithinAt
  have hcos_cont : ContinuousOn (fun t : ℝ => Real.cos (Real.pi * t) ^ (x / 2))
      (Icc (-morseDelta) morseDelta) := by
    refine ContinuousOn.rpow_const
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn ?_
    intro _ _; right; linarith
  have hterm_int : ∀ r : ℕ, IntervalIntegrable
      (fun t => chi t * ((x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2))
      volume (-morseDelta) morseDelta := by
    intro r
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    exact ((chi_contDiff.continuous.continuousOn.mul
      (((continuousOn_const.mul continuousOn_id).mul hlog_cont).pow r |>.div_const _)).mul hcos_cont)
  have hodd_zero : ∀ j : ℕ,
      ∫ t in (-morseDelta)..morseDelta,
        chi t * ((x * t * logCos t) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) *
          Real.cos (Real.pi * t) ^ (x / 2) = 0 := by
    intro j
    let g : ℝ → ℝ := fun t =>
      chi t * ((x * t * logCos t) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) *
        Real.cos (Real.pi * t) ^ (x / 2)
    have hneg : ∫ t in (-morseDelta)..morseDelta, g t = ∫ t in (-morseDelta)..morseDelta, g (-t) := by
      have h := intervalIntegral.integral_comp_neg (f := g) (a := -morseDelta) (b := morseDelta)
      simp only [neg_neg] at h
      exact h.symm
    have hg_odd : ∀ t, g (-t) = -g t := by
      intro t
      dsimp only [g]
      have hLneg : logCos (-t) = logCos t := by simp [logCos]
      have hodd : (-t) ^ (2 * j + 1) = -(t ^ (2 * j + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [chi_neg, hLneg, mul_neg Real.pi t, Real.cos_neg]
      have hmul : (x * -t * logCos t) ^ (2 * j + 1) = -((x * t * logCos t) ^ (2 * j + 1)) := by
        rw [show x * -t * logCos t = -(x * t * logCos t) by ring, pow_succ, pow_mul, neg_sq,
          ← pow_mul]; ring
      rw [hmul]; ring
    simp_rw [hg_odd, intervalIntegral.integral_neg] at hneg
    linarith
  have hsum_terms :
      (∫ t in (-morseDelta)..morseDelta,
        chi t * (∑ r ∈ Finset.range (2 * J + 2),
          (x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2)) =
      ∑ j ∈ Finset.range (J + 1), (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        ∫ t in (-morseDelta)..morseDelta,
          chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2) := by
    have hrew : ∀ t,
        chi t * (∑ r ∈ Finset.range (2 * J + 2), (x * t * logCos t) ^ r / (r.factorial : ℝ)) *
          Real.cos (Real.pi * t) ^ (x / 2) =
        ∑ r ∈ Finset.range (2 * J + 2),
          chi t * ((x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2) := by
      intro t; rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum (fun r _ => hterm_int r)]
    have hdrop : ∀ n : ℕ,
        (∑ r ∈ Finset.range (2 * n),
          ∫ t in (-morseDelta)..morseDelta,
            chi t * ((x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2)) =
        ∑ j ∈ Finset.range n,
          ∫ t in (-morseDelta)..morseDelta,
            chi t * ((x * t * logCos t) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
              Real.cos (Real.pi * t) ^ (x / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ihn, Finset.sum_range_succ, hodd_zero n, add_zero]
    rw [show 2 * J + 2 = 2 * (J + 1) by ring, hdrop (J + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_pow, mul_pow]; ring
  -- Remainder integral bound
  have hrem_bd :
      |(∫ t in (-morseDelta)..morseDelta, centralF x t) -
        ∑ j ∈ Finset.range (J + 1), (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          ∫ t in (-morseDelta)..morseDelta,
            chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)| ≤
      Crem / (x ^ (J + 1) * Real.sqrt x) := by
    rw [← hsum_terms]
    have hint_F : IntervalIntegrable (centralF x) volume (-morseDelta) morseDelta := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      unfold centralF Phi
      exact chi_contDiff.continuous.continuousOn.mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hlog_cont)))
    have hint_S : IntervalIntegrable (fun t =>
        chi t * (∑ r ∈ Finset.range (2 * J + 2),
          (x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2))
        volume (-morseDelta) morseDelta := by
      have hrew : (fun t => chi t * (∑ r ∈ Finset.range (2 * J + 2),
            (x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2)) =
          ∑ r ∈ Finset.range (2 * J + 2), fun t =>
            chi t * ((x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2) := by
        ext t; rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hrew]
      exact IntervalIntegrable.sum _ fun r _ => hterm_int r
    rw [← intervalIntegral.integral_sub hint_F hint_S]
    let x' : ℝ := (3 / 2 : ℝ) * cLo * x
    have hx'pos : 0 < x' := by dsimp only [x']; positivity
    have hbd1 : |∫ t in (-morseDelta)..morseDelta,
          (centralF x t - chi t * (∑ r ∈ Finset.range (2 * J + 2),
            (x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2))| ≤
        ∫ t in (-morseDelta)..morseDelta,
          (cHi ^ (2 * J + 2) * x ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
            (t ^ (2 * (3 * J + 3)) * Real.exp (-x' * t ^ 2 / 4)) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine Eventually.of_forall fun t ht => ?_
      have ht_Icc : t ∈ Icc (-morseDelta) morseDelta := ⟨ht.1.le, ht.2⟩
      unfold centralF
      rw [centralF_exp_decomp ht_Icc x]
      have hfactor : chi t * (Real.cos (Real.pi * t) ^ (x / 2) * Real.exp (x * t * logCos t)) -
          chi t * (∑ r ∈ Finset.range (2 * J + 2),
            (x * t * logCos t) ^ r / (r.factorial : ℝ)) * Real.cos (Real.pi * t) ^ (x / 2) =
          chi t * Real.cos (Real.pi * t) ^ (x / 2) *
            (Real.exp (x * t * logCos t) - ∑ r ∈ Finset.range (2 * J + 1 + 1),
              (x * t * logCos t) ^ r / (r.factorial : ℝ)) := by ring
      rw [hfactor, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (chi_nonneg t)]
      have hcos_pos : 0 < Real.cos (Real.pi * t) :=
        cos_pi_mul_pos ⟨by linarith [ht_Icc.1, morseDelta_lt], by linarith [ht_Icc.2, morseDelta_lt]⟩
      rw [abs_of_pos (Real.rpow_pos_of_pos hcos_pos _)]
      have hnegL : 0 ≤ -logCos t := le_trans (by positivity) (hLbd t ht_Icc).1
      have habs_t : |t| ≤ 1 / 8 := by
        have := abs_le.mpr ht_Icc; linarith [morseDelta_lt]
      have habs_w : |x * t * logCos t| = x * |t| * (-logCos t) := by
        rw [abs_mul, abs_mul, abs_of_pos hxpos, ← abs_neg (logCos t), abs_of_nonneg hnegL]
      have hw_le1 : |x * t * logCos t| ≤ cHi * x * |t| ^ 3 := by
        rw [habs_w]
        calc x * |t| * (-logCos t) ≤ x * |t| * (cHi * t ^ 2) := by
              gcongr; exact (hLbd t ht_Icc).2
          _ = cHi * x * (|t| * |t| ^ 2) := by rw [sq_abs]; ring
          _ = cHi * x * |t| ^ 3 := by ring
      have hw_le2 : |x * t * logCos t| ≤ (1 / 8) * x * (-logCos t) := by
        rw [habs_w]
        have : 0 ≤ x * (-logCos t) := by positivity
        nlinarith [habs_t]
      have hexp_prod : Real.cos (Real.pi * t) ^ (x / 2) * Real.exp |x * t * logCos t| ≤
          Real.exp (-x' * t ^ 2 / 4) := by
        rw [Real.rpow_def_of_pos hcos_pos, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : Real.log (Real.cos (Real.pi * t)) * (x / 2) + |x * t * logCos t| ≤
            -(3 / 8) * x * (-logCos t) := by
          unfold logCos at *; linarith [hw_le2]
        have h2 : -(3 / 8) * x * (-logCos t) ≤ -(3 / 8) * x * (cLo * t ^ 2) := by
          have := (hLbd t ht_Icc).1; nlinarith
        dsimp only [x']; linarith
      have hrem := exp_taylor_remainder (x * t * logCos t) (2 * J + 1)
      have hpow_w : |x * t * logCos t| ^ (2 * J + 2) ≤
          cHi ^ (2 * J + 2) * x ^ (2 * J + 2) * t ^ (2 * (3 * J + 3)) := by
        calc |x * t * logCos t| ^ (2 * J + 2)
            ≤ (cHi * x * |t| ^ 3) ^ (2 * J + 2) :=
              pow_le_pow_left₀ (abs_nonneg _) hw_le1 _
          _ = cHi ^ (2 * J + 2) * x ^ (2 * J + 2) * (|t| ^ 2) ^ (3 * J + 3) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
          _ = cHi ^ (2 * J + 2) * x ^ (2 * J + 2) * t ^ (2 * (3 * J + 3)) := by
              rw [sq_abs, ← pow_mul]
      calc chi t * Real.cos (Real.pi * t) ^ (x / 2) *
            |Real.exp (x * t * logCos t) - ∑ r ∈ Finset.range (2 * J + 1 + 1),
              (x * t * logCos t) ^ r / (r.factorial : ℝ)|
          ≤ 1 * Real.cos (Real.pi * t) ^ (x / 2) *
              (|x * t * logCos t| ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ) *
                Real.exp |x * t * logCos t|) := by
            have hchi1 := chi_le_one t
            have hcos_nn : 0 ≤ Real.cos (Real.pi * t) ^ (x / 2) :=
              (Real.rpow_pos_of_pos hcos_pos _).le
            have habs_nn : 0 ≤ |Real.exp (x * t * logCos t) - ∑ r ∈ Finset.range (2 * J + 1 + 1),
              (x * t * logCos t) ^ r / (r.factorial : ℝ)| := abs_nonneg _
            calc _ ≤ 1 * Real.cos (Real.pi * t) ^ (x / 2) * _ := by gcongr
              _ ≤ _ := by gcongr
        _ = (|x * t * logCos t| ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
              (Real.cos (Real.pi * t) ^ (x / 2) * Real.exp |x * t * logCos t|) := by ring
        _ ≤ (cHi ^ (2 * J + 2) * x ^ (2 * J + 2) * t ^ (2 * (3 * J + 3)) /
              ((2 * J + 2).factorial : ℝ)) * Real.exp (-x' * t ^ 2 / 4) := by
            have ht2 : 0 ≤ t ^ (2 * (3 * J + 3)) := pow_two_mul_nonneg t (3 * J + 3)
            gcongr
        _ = (cHi ^ (2 * J + 2) * x ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
              (t ^ (2 * (3 * J + 3)) * Real.exp (-x' * t ^ 2 / 4)) := by ring
    calc _ ≤ ∫ t in (-morseDelta)..morseDelta,
            (cHi ^ (2 * J + 2) * x ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
              (t ^ (2 * (3 * J + 3)) * Real.exp (-x' * t ^ 2 / 4)) := hbd1
      _ = (cHi ^ (2 * J + 2) * x ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
            ∫ t in (-morseDelta)..morseDelta, t ^ (2 * (3 * J + 3)) * Real.exp (-x' * t ^ 2 / 4) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (cHi ^ (2 * J + 2) * x ^ (2 * J + 2) / ((2 * J + 2).factorial : ℝ)) *
            ∫ t : ℝ, t ^ (2 * (3 * J + 3)) * Real.exp (-x' * t ^ 2 / 4) := by
          gcongr
          rw [intervalIntegral.integral_of_le hle]
          exact setIntegral_le_integral (gaussian_moment_integrable (3 * J + 3) hx'pos)
            (Eventually.of_forall fun t =>
              mul_nonneg (pow_two_mul_nonneg t (3 * J + 3)) (Real.exp_pos _).le)
      _ = Crem / (x ^ (J + 1) * Real.sqrt x) := by
          rw [gaussian_moment_eq (3 * J + 3) hx'pos]
          dsimp only [Crem, x']
          rw [mul_pow, Real.sqrt_mul (by positivity : 0 ≤ (3 / 2 : ℝ) * cLo)]
          have hpowx : x ^ (3 * J + 3) = x ^ (2 * J + 2) * x ^ (J + 1) := by
            rw [← pow_add]; congr 1; ring
          rw [hpowx]
          have h1 : x ^ (2 * J + 2) ≠ 0 := pow_ne_zero _ hxpos.ne'
          have h2 : x ^ (J + 1) ≠ 0 := pow_ne_zero _ hxpos.ne'
          have h3 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
          have h4 : ((3 / 2 : ℝ) * cLo) ^ (3 * J + 3) ≠ 0 := by positivity
          have h5 : Real.sqrt ((3 / 2 : ℝ) * cLo) ≠ 0 := by positivity
          have h6 : ((2 * J + 2).factorial : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3, h4, h5, h6]
  -- Combine remainder + cutoff diff + Part 2 central moments
  rw [hcenter_swap]
  have hsum_diff :
      (∑ j ∈ Finset.range (J + 1), (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        ∫ t in (-morseDelta)..morseDelta,
          chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
      (∑ j ∈ Finset.range (J + 1),
        (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
          ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
            (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
            coeffA k j / Real.pi ^ (2 * j)) =
      ∑ j ∈ Finset.range (J + 1),
        ((x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
            (∫ t in (-morseDelta)..morseDelta,
              (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) +
          ((x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
              (∫ t in (-morseDelta)..morseDelta,
                t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
            (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
              ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
                (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
                coeffA k j / Real.pi ^ (2 * j))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi1 : IntervalIntegrable
        (fun t => chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2))
        volume (-morseDelta) morseDelta :=
      ContinuousOn.intervalIntegrable_of_Icc hle
        (((chi_contDiff.continuous.continuousOn.mul (continuous_pow (2 * j)).continuousOn).mul
          (hlog_cont.pow (2 * j))).mul hcos_cont)
    have hi2 : IntervalIntegrable
        (fun t => t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2))
        volume (-morseDelta) morseDelta :=
      ContinuousOn.intervalIntegrable_of_Icc hle
        (((continuous_pow (2 * j)).continuousOn.mul (hlog_cont.pow (2 * j))).mul hcos_cont)
    have hsub_i : (∫ t in (-morseDelta)..morseDelta,
          (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) =
        (∫ t in (-morseDelta)..morseDelta,
          chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
        (∫ t in (-morseDelta)..morseDelta,
          t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hsub_i]; ring
  have hsum_bd :
      |(∑ j ∈ Finset.range (J + 1), (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          ∫ t in (-morseDelta)..morseDelta,
            chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
        (∑ j ∈ Finset.range (J + 1),
          (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
            ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
              (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
              coeffA k j / Real.pi ^ (2 * j))| ≤
      (∑ j ∈ Finset.range (J + 1), (Dj j + Cj j)) / (x ^ (J + 1) * Real.sqrt x) := by
    rw [hsum_diff, Finset.sum_div]
    calc _ ≤ ∑ j ∈ Finset.range (J + 1),
            |(x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
                (∫ t in (-morseDelta)..morseDelta,
                  (chi t - 1) * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) +
              ((x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
                  (∫ t in (-morseDelta)..morseDelta,
                    t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)) -
                (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
                  ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
                    (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
                    coeffA k j / Real.pi ^ (2 * j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (J + 1), (Dj j + Cj j) / (x ^ (J + 1) * Real.sqrt x) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [add_div]
          exact (abs_add_le _ _).trans (add_le_add (hDj j x hx) (hCj j x hx))
  set A := ∫ t in (-morseDelta)..morseDelta, centralF x t
  set B := ∑ j ∈ Finset.range (J + 1), (x ^ (2 * j) / ((2 * j).factorial : ℝ)) *
    ∫ t in (-morseDelta)..morseDelta,
      chi t * t ^ (2 * j) * logCos t ^ (2 * j) * Real.cos (Real.pi * t) ^ (x / 2)
  set D := ∑ j ∈ Finset.range (J + 1),
    (1 / (Real.sqrt Real.pi * Real.sqrt x)) *
      ∑ k ∈ Finset.range (J + 1), (1 / x ^ k) *
        (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
        coeffA k j / Real.pi ^ (2 * j)
  calc |A - D| = |(A - B) + (B - D)| := by ring_nf
    _ ≤ Crem / (x ^ (J + 1) * Real.sqrt x) +
          (∑ j ∈ Finset.range (J + 1), (Dj j + Cj j)) / (x ^ (J + 1) * Real.sqrt x) :=
        (abs_add_le _ _).trans (add_le_add hrem_bd hsum_bd)
    _ = Ctot / (x ^ (J + 1) * Real.sqrt x) := by dsimp only [Ctot]; rw [add_div]

private lemma central_integral_asymp (m : ℕ) (hm : 1 ≤ m) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(n : ℝ) * (∫ t : ℝ, centralF ((m : ℝ) * n) t) - OMA.S_mo_513723.center coeffA m n J| ≤
        C / ((n : ℝ) ^ J * Real.sqrt n) := by
  obtain ⟨Cx, hCx0, hCx⟩ := central_integral_asymp_x J
  refine ⟨Cx, hCx0, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx_ge2 : (2 : ℝ) ≤ (m : ℝ) * n := by
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hcenter_eq : OMA.S_mo_513723.center coeffA m n J =
      (n : ℝ) * ((1 / (Real.sqrt Real.pi * Real.sqrt ((m : ℝ) * n))) *
        ∑ k ∈ Finset.range (J + 1), (1 / ((m : ℝ) * n) ^ k) *
          ∑ j ∈ Finset.range (k + 1),
            (∏ l ∈ Finset.range (2 * j), ((k : ℝ) + 1 / 2 + l)) *
            coeffA k j / Real.pi ^ (2 * j)) := by
    unfold OMA.S_mo_513723.center; ring
  rw [hcenter_eq, ← mul_sub, abs_mul, abs_of_pos hn_pos]
  have h1 := hCx ((m : ℝ) * n) hx_ge2
  have hden_ge : (n : ℝ) ^ (J + 1) * Real.sqrt n ≤ ((m : ℝ) * n) ^ (J + 1) * Real.sqrt ((m : ℝ) * n) := by
    have hmn : (n : ℝ) ≤ (m : ℝ) * n := by nlinarith
    have hpow : (n : ℝ) ^ (J + 1) ≤ ((m : ℝ) * n) ^ (J + 1) :=
      pow_le_pow_left₀ hn_pos.le hmn _
    have hsq : Real.sqrt n ≤ Real.sqrt ((m : ℝ) * n) := Real.sqrt_le_sqrt hmn
    exact mul_le_mul hpow hsq (Real.sqrt_nonneg _) (by positivity)
  calc (n : ℝ) * _ ≤ (n : ℝ) * (Cx / (((m : ℝ) * n) ^ (J + 1) * Real.sqrt ((m : ℝ) * n))) := by
        gcongr
    _ ≤ (n : ℝ) * (Cx / ((n : ℝ) ^ (J + 1) * Real.sqrt n)) := by
        gcongr
    _ = Cx / ((n : ℝ) ^ J * Real.sqrt n) := by
        rw [pow_succ]
        field_simp [hn_pos.ne']

/-! ## Part 4: Poisson Summation on the Central Sum -/

private noncomputable def phiSlope : ℝ → ℝ :=
  dslope (deriv Phi) 0

private lemma Phi_contDiffAt {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ContDiffAt ℝ ⊤ Phi t := by
  have hcos : ContDiffAt ℝ ⊤ (fun u : ℝ => Real.cos (Real.pi * u)) t :=
    Real.contDiff_cos.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_id)
  exact (contDiffAt_const.add contDiffAt_id).mul (hcos.log (cos_pi_mul_pos ht).ne')

private lemma deriv_Phi_zero : deriv Phi 0 = 0 := by
  have hcos_d : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u)) 0 0 := by
    have hlin : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
    exact ((Real.hasDerivAt_cos (Real.pi * 0)).comp 0 hlin).congr_deriv (by simp)
  have hlog_d : HasDerivAt logCos 0 0 := (hcos_d.log (by simp)).congr_deriv (by simp)
  have hlin : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
  have hPhi : HasDerivAt Phi 0 0 := by
    refine (hlin.mul hlog_d).congr_deriv ?_
    simp [logCos]
  exact hPhi.deriv

private lemma deriv_Phi_eq_mul_phiSlope (t : ℝ) : deriv Phi t = t * phiSlope t := by
  have h := sub_smul_dslope (deriv Phi) (0 : ℝ) t
  rw [sub_zero, deriv_Phi_zero, sub_zero, smul_eq_mul] at h
  exact h.symm

private lemma phiSlope_contDiffAt {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ContDiffAt ℝ ⊤ phiSlope t := by
  by_cases ht0 : t = 0
  · subst ht0
    have hPhi_an : AnalyticAt ℝ Phi 0 := by
      have hlin : AnalyticAt ℝ (fun u : ℝ => Real.pi * u) 0 := analyticAt_const.mul analyticAt_id
      have hcos : AnalyticAt ℝ (fun u : ℝ => Real.cos (Real.pi * u)) 0 := Real.analyticAt_cos.comp hlin
      exact (analyticAt_const.add analyticAt_id).mul (hcos.log (by simp))
    have hdPhi_an : AnalyticAt ℝ (deriv Phi) 0 := hPhi_an.deriv
    obtain ⟨p, hp⟩ := hdPhi_an
    have hps : AnalyticAt ℝ phiSlope 0 := ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    exact hps.contDiffAt
  · have hdPhi : ContDiffAt ℝ ⊤ (deriv Phi) t := contDiffAt_deriv (Phi_contDiffAt ht)
    have hdiv : ContDiffAt ℝ ⊤ (fun u : ℝ => deriv Phi u / u) t := hdPhi.div contDiffAt_id ht0
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht0] with u hu
    unfold phiSlope
    rw [dslope_of_ne _ hu, slope_def_field, deriv_Phi_zero, sub_zero, sub_zero]

private lemma contDiff_mul_of_support {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hsupp : ∀ t : ℝ, morseDelta / 2 ≤ |t| → u t = 0)
    (hv : ∀ t ∈ Ioo (-morseDelta) morseDelta, ContDiffAt ℝ ⊤ v t) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => u t * v t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t| < morseDelta
  · have ht_oo : t ∈ Ioo (-morseDelta) morseDelta := abs_lt.mp ht
    exact hu.contDiffAt.mul ((hv t ht_oo).of_le le_top)
  · push Not at ht
    have hopen : IsOpen {s : ℝ | morseDelta / 2 < |s|} :=
      isOpen_lt continuous_const continuous_abs
    have ht_mem : t ∈ {s : ℝ | morseDelta / 2 < |s|} := by
      change morseDelta / 2 < |t|; linarith [morseDelta_pos]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht_mem] with s hs
    have h0 : u s = 0 := hsupp s (le_of_lt hs)
    simp [h0]

private lemma deriv_u_pow_exp_Phi {u : ℝ → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hsupp : ∀ t : ℝ, morseDelta / 2 ≤ |t| → u t = 0) (q : ℕ) (x : ℝ) :
    deriv (fun s : ℝ => u s * s ^ q * Real.exp (x * Phi s)) =
      fun s : ℝ =>
        deriv u s * s ^ q * Real.exp (x * Phi s) +
        (if q = 0 then 0 else (q : ℝ) * u s * s ^ (q - 1) * Real.exp (x * Phi s)) +
        x * ((u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) := by
  ext t
  by_cases ht : |t| < morseDelta
  · have ht_oo : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      have := abs_lt.mp ht; constructor <;> linarith [morseDelta_lt]
    have hdu : HasDerivAt u (deriv u t) t := (hu.differentiable (by simp) t).hasDerivAt
    have hdPhi : HasDerivAt Phi (deriv Phi t) t :=
      ((Phi_contDiffAt ht_oo).differentiableAt (by simp)).hasDerivAt
    have hdexp : HasDerivAt (fun s => Real.exp (x * Phi s))
        (Real.exp (x * Phi t) * (x * deriv Phi t)) t :=
      (hdPhi.const_mul x).exp
    have hdpow : HasDerivAt (fun s : ℝ => s ^ q) ((q : ℝ) * t ^ (q - 1)) t :=
      hasDerivAt_pow q t
    have hprod := (hdu.mul hdpow).mul hdexp
    change deriv ((u * fun s => s ^ q) * fun s => Real.exp (x * Phi s)) t = _
    rw [hprod.deriv, deriv_Phi_eq_mul_phiSlope t]
    simp only [Pi.mul_apply]
    by_cases hq : q = 0
    · subst hq; simp; ring
    · simp only [hq, ↓reduceIte, pow_succ]; ring
  · push Not at ht
    have hopen : IsOpen {s : ℝ | morseDelta / 2 < |s|} :=
      isOpen_lt continuous_const continuous_abs
    have ht_mem : t ∈ {s : ℝ | morseDelta / 2 < |s|} := by
      change morseDelta / 2 < |t|; linarith [morseDelta_pos]
    have hu0 : u =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      exact hsupp s (le_of_lt hs)
    have hf0 : (fun s : ℝ => u s * s ^ q * Real.exp (x * Phi s)) =ᶠ[𝓝 t] 0 := by
      filter_upwards [hu0] with s hs
      simp [hs]
    have hdu0 : deriv u t = 0 := by
      rw [hu0.deriv_eq]; simp
    have hut0 : u t = 0 := hsupp t (by linarith [morseDelta_pos])
    rw [hf0.deriv_eq]
    simp [hdu0, hut0]

private lemma supp_deriv_of_supp_gen {u : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ t : ℝ, R ≤ |t| → u t = 0) :
    ∀ t : ℝ, R ≤ |t| → deriv u t = 0 := by
  intro t ht
  by_cases hlt : R < |t|
  · have hopen : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
    have hu0 : u =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with s hs
      exact hsupp s (le_of_lt hs)
    rw [hu0.deriv_eq]; simp
  · have heq : |t| = R := le_antisymm (not_lt.mp hlt) ht
    by_cases hdiff : DifferentiableAt ℝ u t
    · have hhd := hdiff.hasDerivAt
      have hseq : ∃ seq : ℕ → ℝ, Tendsto seq atTop (𝓝 t) ∧
          (∀ k, seq k ≠ t) ∧ ∀ k, R < |seq k| := by
        rcases le_or_gt 0 t with ht0 | ht0
        · refine ⟨fun k => t + 1 / ((k : ℝ) + 1), ?_, fun k => by
              have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
              linarith, fun k => ?_⟩
          · simpa only [add_zero] using
              tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          · have h1 : t = R := by rw [abs_of_nonneg ht0] at heq; exact heq
            have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            rw [abs_of_pos (by linarith)]; linarith
        · refine ⟨fun k => t - 1 / ((k : ℝ) + 1), ?_, fun k => by
              have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
              linarith, fun k => ?_⟩
          · simpa only [sub_zero] using
              tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          · have h1 : -t = R := by rw [abs_of_neg ht0] at heq; exact heq
            have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            rw [abs_of_neg (by linarith)]; linarith
      obtain ⟨seq, hlim, hne, hout⟩ := hseq
      have hsl2 := (hasDerivAt_iff_tendsto_slope.mp hhd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k => hne k))
      have hzero : (fun k => slope u t (seq k)) = fun _ => 0 := by
        ext k
        rw [slope_def_field, hsupp (seq k) (hout k).le, hsupp t ht]
        simp
      rw [show (slope u t ∘ seq) = fun _ => 0 from hzero] at hsl2
      exact tendsto_nhds_unique hsl2 tendsto_const_nhds
    · exact deriv_zero_of_not_differentiableAt hdiff

private lemma supp_deriv_of_supp {u : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, morseDelta / 2 ≤ |t| → u t = 0) :
    ∀ t : ℝ, morseDelta / 2 ≤ |t| → deriv u t = 0 :=
  supp_deriv_of_supp_gen (half_pos morseDelta_pos) hsupp

private lemma iteratedDeriv_u_pow_exp_Phi_bound (p : ℕ) :
    ∀ (u : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) u → (∀ t : ℝ, morseDelta / 2 ≤ |t| → u t = 0) →
    ∀ (q : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      Real.sqrt x ^ q * |iteratedDeriv p (fun s => u s * s ^ q * Real.exp (x * Phi s)) t| ≤
        C * Real.sqrt x ^ p * (1 + Real.sqrt x * |t|) ^ (p + q) * Real.exp (x * Phi t) := by
  induction p with
  | zero =>
    intro u hu hsupp q
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-morseDelta) morseDelta) hu.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx t => ?_⟩
    rw [iteratedDeriv_zero, pow_zero, mul_one, zero_add]
    by_cases ht : morseDelta / 2 ≤ |t|
    · rw [hsupp t ht, zero_mul, zero_mul, abs_zero, mul_zero]
      positivity
    · push Not at ht
      have ht_Icc : t ∈ Icc (-morseDelta) morseDelta := by
        have := abs_lt.mp ht; constructor <;> linarith [morseDelta_pos]
      have hu_le : |u t| ≤ max M 0 := (hM t ht_Icc).trans (le_max_left _ _)
      have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hpow_le : (Real.sqrt x * |t|) ^ q ≤ (1 + Real.sqrt x * |t|) ^ q :=
        pow_le_pow_left₀ (by positivity) (by linarith) q
      calc Real.sqrt x ^ q * (|u t| * |t| ^ q * Real.exp (x * Phi t))
          = |u t| * (Real.sqrt x * |t|) ^ q * Real.exp (x * Phi t) := by rw [mul_pow]; ring
        _ ≤ max M 0 * (1 + Real.sqrt x * |t|) ^ q * Real.exp (x * Phi t) := by gcongr
  | succ p ih =>
    intro u hu hsupp q
    have hdu_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv u) := hu.deriv'
    have hdu_supp : ∀ t : ℝ, morseDelta / 2 ≤ |t| → deriv u t = 0 := supp_deriv_of_supp hsupp
    have hup_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s => u s * phiSlope s) :=
      contDiff_mul_of_support hu hsupp fun s hs =>
        phiSlope_contDiffAt ⟨by linarith [hs.1, morseDelta_lt], by linarith [hs.2, morseDelta_lt]⟩
    have hup_supp : ∀ t : ℝ, morseDelta / 2 ≤ |t| → u t * phiSlope t = 0 := by
      intro t ht; rw [hsupp t ht, zero_mul]
    obtain ⟨C1, hC1, hbd1⟩ := ih (deriv u) hdu_cd hdu_supp q
    obtain ⟨C2, hC2, hbd2⟩ := ih u hu hsupp (q - 1)
    obtain ⟨C3, hC3, hbd3⟩ := ih (fun s => u s * phiSlope s) hup_cd hup_supp (q + 1)
    refine ⟨C1 + (q : ℝ) * C2 + C3, by positivity, fun x hx t => ?_⟩
    have hsq_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    have hsq_pos : 0 < Real.sqrt x := by linarith
    have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    have h1r_ge1 : 1 ≤ 1 + Real.sqrt x * |t| := by linarith [mul_nonneg hsq_pos.le (abs_nonneg t)]
    -- Continuity / smoothness of the three summands so iteratedDeriv distributes
    have hcd_term : ∀ (v : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) v →
        (∀ s : ℝ, morseDelta / 2 ≤ |s| → v s = 0) → ∀ k : ℕ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s => v s * s ^ k * Real.exp (x * Phi s)) := by
      intro v hv hvs k
      have hv_pow : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s => v s * s ^ k) := hv.mul (contDiff_id.pow k)
      have hv_supp : ∀ s : ℝ, morseDelta / 2 ≤ |s| → v s * s ^ k = 0 := by
        intro s hs; rw [hvs s hs, zero_mul]
      exact contDiff_mul_of_support hv_pow hv_supp fun s hs =>
        (Real.contDiff_exp.contDiffAt.comp s
          (contDiffAt_const.mul (Phi_contDiffAt ⟨by linarith [hs.1, morseDelta_lt],
            by linarith [hs.2, morseDelta_lt]⟩)))
    let f1 : ℝ → ℝ := fun s => deriv u s * s ^ q * Real.exp (x * Phi s)
    let f2 : ℝ → ℝ := fun s => if q = 0 then 0 else (q : ℝ) * u s * s ^ (q - 1) * Real.exp (x * Phi s)
    let f3 : ℝ → ℝ := fun s => x * ((u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s))
    have hp_le : (p : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hcd1 : ContDiffAt ℝ p f1 t :=
      (hcd_term (deriv u) hdu_cd hdu_supp q).contDiffAt.of_le hp_le
    have hcd2 : ContDiffAt ℝ p f2 t := by
      dsimp only [f2]
      by_cases hq : q = 0
      · simp only [hq, ↓reduceIte]; exact contDiffAt_const
      · simp only [hq, ↓reduceIte]
        have h : (fun s => (q : ℝ) * u s * s ^ (q - 1) * Real.exp (x * Phi s)) =
            fun s => (q : ℝ) * (u s * s ^ (q - 1) * Real.exp (x * Phi s)) := by ext s; ring
        rw [h]
        exact (contDiffAt_const.mul ((hcd_term u hu hsupp (q - 1)).contDiffAt.of_le hp_le))
    have hcd3 : ContDiffAt ℝ p f3 t :=
      contDiffAt_const.mul ((hcd_term _ hup_cd hup_supp (q + 1)).contDiffAt.of_le hp_le)
    rw [iteratedDeriv_succ', deriv_u_pow_exp_Phi hu hsupp q x]
    have hadd1 := iteratedDeriv_add (n := p) (f := f1 + f2) (g := f3) (hcd1.add hcd2) hcd3
    have hadd2 := iteratedDeriv_add (n := p) (f := f1) (g := f2) hcd1 hcd2
    have hrew_add :
        iteratedDeriv p
          (fun s => deriv u s * s ^ q * Real.exp (x * Phi s) +
            (if q = 0 then 0 else (q : ℝ) * u s * s ^ (q - 1) * Real.exp (x * Phi s)) +
            x * ((u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s))) t =
        iteratedDeriv p f1 t + iteratedDeriv p f2 t +
        x * iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t := by
      change iteratedDeriv p ((f1 + f2) + f3) t = _
      rw [hadd1, hadd2]
      dsimp only [f3]
      rw [iteratedDeriv_const_mul_field]
    rw [hrew_add]
    have ht1 : Real.sqrt x ^ q * |iteratedDeriv p f1 t| ≤
        C1 * Real.sqrt x ^ (p + 1) * (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
      have h := hbd1 x hx t
      have hrp : Real.sqrt x ^ p ≤ Real.sqrt x ^ (p + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg hsq_pos.le p]
      have h1r : (1 + Real.sqrt x * |t|) ^ (p + q) ≤ (1 + Real.sqrt x * |t|) ^ (p + 1 + q) := by
        exact pow_le_pow_right₀ h1r_ge1 (by omega)
      calc _ ≤ C1 * Real.sqrt x ^ p * (1 + Real.sqrt x * |t|) ^ (p + q) * Real.exp (x * Phi t) := h
        _ ≤ C1 * Real.sqrt x ^ (p + 1) * (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
            gcongr
    have ht2 : Real.sqrt x ^ q * |iteratedDeriv p f2 t| ≤
        ((q : ℝ) * C2) * Real.sqrt x ^ (p + 1) * (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
      dsimp only [f2]
      by_cases hq : q = 0
      · subst hq
        simp only [↓reduceIte, Nat.cast_zero, zero_mul]
        have hz : ∀ k : ℕ, iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k' ih' => rw [iteratedDeriv_succ']; simp [ih']
        rw [hz p, abs_zero, mul_zero]
      · simp only [hq, ↓reduceIte]
        have hrew2 : (fun s => (q : ℝ) * u s * s ^ (q - 1) * Real.exp (x * Phi s)) =
            fun s => (q : ℝ) * (u s * s ^ (q - 1) * Real.exp (x * Phi s)) := by ext s; ring
        rw [hrew2, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        have hq_eq : Real.sqrt x ^ q = Real.sqrt x * Real.sqrt x ^ (q - 1) := by
          cases q with
          | zero => exact absurd rfl hq
          | succ q' => simp [pow_succ, mul_comm]
        have h := hbd2 x hx t
        have h1r : (1 + Real.sqrt x * |t|) ^ (p + (q - 1)) ≤ (1 + Real.sqrt x * |t|) ^ (p + 1 + q) :=
          pow_le_pow_right₀ h1r_ge1 (by omega)
        calc Real.sqrt x ^ q * ((q : ℝ) * |iteratedDeriv p (fun s => u s * s ^ (q - 1) * Real.exp (x * Phi s)) t|)
            = (q : ℝ) * Real.sqrt x *
                (Real.sqrt x ^ (q - 1) * |iteratedDeriv p (fun s => u s * s ^ (q - 1) * Real.exp (x * Phi s)) t|) := by
              rw [hq_eq]; ring
          _ ≤ (q : ℝ) * Real.sqrt x *
                (C2 * Real.sqrt x ^ p * (1 + Real.sqrt x * |t|) ^ (p + (q - 1)) * Real.exp (x * Phi t)) := by
              gcongr
          _ = ((q : ℝ) * C2) * Real.sqrt x ^ (p + 1) *
                (1 + Real.sqrt x * |t|) ^ (p + (q - 1)) * Real.exp (x * Phi t) := by
              rw [pow_succ]; ring
          _ ≤ ((q : ℝ) * C2) * Real.sqrt x ^ (p + 1) *
                (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
              gcongr
    have ht3 : Real.sqrt x ^ q *
          |x * iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t| ≤
        C3 * Real.sqrt x ^ (p + 1) * (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
      have h := hbd3 x hx t
      set D3 := |iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t|
      calc Real.sqrt x ^ q * (x * D3)
          = Real.sqrt x * (Real.sqrt x ^ (q + 1) * D3) := by
            rw [pow_succ]; linear_combination -(Real.sqrt x ^ q * D3) * hsq_sq
        _ ≤ Real.sqrt x *
              (C3 * Real.sqrt x ^ p * (1 + Real.sqrt x * |t|) ^ (p + (q + 1)) * Real.exp (x * Phi t)) := by
            gcongr
        _ = C3 * Real.sqrt x ^ (p + 1) * (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
            rw [pow_succ, show p + (q + 1) = p + 1 + q by omega]; ring
    have htri : |iteratedDeriv p f1 t + iteratedDeriv p f2 t +
          x * iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t| ≤
        |iteratedDeriv p f1 t| + |iteratedDeriv p f2 t| +
        |x * iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    calc Real.sqrt x ^ q * _
        ≤ Real.sqrt x ^ q *
            (|iteratedDeriv p f1 t| + |iteratedDeriv p f2 t| +
             |x * iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t|) := by
          gcongr
      _ = Real.sqrt x ^ q * |iteratedDeriv p f1 t| +
          Real.sqrt x ^ q * |iteratedDeriv p f2 t| +
          Real.sqrt x ^ q * |x * iteratedDeriv p (fun s => (u s * phiSlope s) * s ^ (q + 1) * Real.exp (x * Phi s)) t| := by
          ring
      _ ≤ (C1 + (q : ℝ) * C2 + C3) * Real.sqrt x ^ (p + 1) *
            (1 + Real.sqrt x * |t|) ^ (p + 1 + q) * Real.exp (x * Phi t) := by
          linarith [ht1, ht2, ht3]

private lemma centralF_contDiff (x : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (centralF x) :=
  contDiff_mul_of_support chi_contDiff (fun _ ht => chi_eq_zero ht) fun t ht =>
    Real.contDiff_exp.contDiffAt.comp t
      (contDiffAt_const.mul (Phi_contDiffAt ⟨by linarith [ht.1, morseDelta_lt],
        by linarith [ht.2, morseDelta_lt]⟩))

private lemma centralF_supp (x : ℝ) {t : ℝ} (ht : morseDelta / 2 ≤ |t|) : centralF x t = 0 := by
  unfold centralF; rw [chi_eq_zero ht, zero_mul]

private lemma centralF_L1_deriv_bound (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ∫ t : ℝ, |iteratedDeriv p (centralF x) t| ≤ C * Real.sqrt x ^ p / Real.sqrt x := by
  obtain ⟨C0, hC0, hbd0⟩ := iteratedDeriv_u_pow_exp_Phi_bound p chi chi_contDiff
    (fun _ ht => chi_eq_zero ht) 0
  obtain ⟨cLo, _, hcLo, _, hLbd⟩ := logCos_bounds
  -- Bound (1 + |v|)^p ≤ 2^p * (1 + v^(2*p)) so we can use gaussian_moment_eq!
  let x0 : ℝ := (3 / 2 : ℝ) * cLo
  have hx0_pos : 0 < x0 := by dsimp only [x0]; positivity
  let I0 : ℝ := (∫ v : ℝ, v ^ (2 * 0) * Real.exp (-x0 * v ^ 2 / 4)) +
    (∫ v : ℝ, v ^ (2 * p) * Real.exp (-x0 * v ^ 2 / 4))
  have hI0_nn : 0 ≤ I0 := by
    dsimp only [I0]
    exact add_nonneg
      (integral_nonneg fun v => mul_nonneg (pow_two_mul_nonneg v 0) (Real.exp_pos _).le)
      (integral_nonneg fun v => mul_nonneg (pow_two_mul_nonneg v p) (Real.exp_pos _).le)
  refine ⟨C0 * (2 : ℝ) ^ p * I0, by positivity, fun x hx => ?_⟩
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hle : -morseDelta ≤ morseDelta := by linarith [morseDelta_pos]
  -- iteratedDeriv p (centralF x) vanishes for |t| ≥ morseDelta / 2
  have hsupp_p : ∀ k : ℕ, ∀ t : ℝ, morseDelta / 2 ≤ |t| →
      iteratedDeriv k (centralF x) t = 0 := by
    intro k
    induction k with
    | zero => intro t ht; rw [iteratedDeriv_zero]; exact centralF_supp x ht
    | succ k ihk => intro t ht; rw [iteratedDeriv_succ]; exact supp_deriv_of_supp ihk t ht
  have hint_lhs : Integrable (fun t : ℝ => |iteratedDeriv p (centralF x) t|) := by
    have hcont : Continuous (fun t : ℝ => |iteratedDeriv p (centralF x) t|) :=
      continuous_abs.comp ((centralF_contDiff x).continuous_iteratedDeriv p (WithTop.coe_le_coe.mpr le_top))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -morseDelta) (b := morseDelta)) ?_
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    have habs : morseDelta / 2 ≤ |t| := by
      rw [mem_Icc] at hnot
      rcases le_or_gt (-morseDelta) t with h1 | h1
      · have h2 : morseDelta < t := by linarith [not_and.mp hnot h1]
        rw [abs_of_pos (by linarith [morseDelta_pos])]; linarith [morseDelta_pos]
      · rw [abs_of_neg (by linarith [morseDelta_pos])]; linarith [morseDelta_pos]
    exact ht (by rw [hsupp_p p t habs, abs_zero])
  -- Upper bound function integrable on ℝ
  let g : ℝ → ℝ := fun t =>
    C0 * (2 : ℝ) ^ p * Real.sqrt x ^ p *
      ((1 + (Real.sqrt x * t) ^ (2 * p)) * Real.exp (-x0 * (Real.sqrt x * t) ^ 2 / 4))
  have hg_int : Integrable g := by
    have h1 : Integrable (fun t : ℝ => t ^ (2 * 0) * Real.exp (-(x0 * x) * t ^ 2 / 4)) :=
      gaussian_moment_integrable 0 (by positivity)
    have h2 : Integrable (fun t : ℝ => t ^ (2 * p) * Real.exp (-(x0 * x) * t ^ 2 / 4)) :=
      gaussian_moment_integrable p (by positivity)
    have hrew : g = fun t : ℝ =>
        (C0 * (2 : ℝ) ^ p * Real.sqrt x ^ p) * (t ^ (2 * 0) * Real.exp (-(x0 * x) * t ^ 2 / 4)) +
        (C0 * (2 : ℝ) ^ p * Real.sqrt x ^ p * Real.sqrt x ^ (2 * p)) *
          (t ^ (2 * p) * Real.exp (-(x0 * x) * t ^ 2 / 4)) := by
      ext t
      dsimp only [g]
      have hsq2 : (Real.sqrt x * t) ^ 2 = x * t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      rw [hsq2, mul_pow]
      simp only [mul_zero, pow_zero, one_mul]
      ring
    rw [hrew]
    exact (h1.const_mul _).add (h2.const_mul _)
  have hpt : ∀ t : ℝ, |iteratedDeriv p (centralF x) t| ≤ g t := by
    intro t
    by_cases ht : morseDelta / 2 ≤ |t|
    · rw [hsupp_p p t ht, abs_zero]
      dsimp only [g]
      have h1 : 0 ≤ (Real.sqrt x * t) ^ (2 * p) := pow_two_mul_nonneg _ p
      positivity
    · push Not at ht
      have ht_Icc : t ∈ Icc (-morseDelta) morseDelta := by
        have := abs_lt.mp ht; constructor <;> linarith [morseDelta_pos]
      have hbd := hbd0 x hx t
      simp only [pow_zero, one_mul, add_zero] at hbd
      have hPhi_le : x * Phi t ≤ -x0 * (Real.sqrt x * t) ^ 2 / 4 := by
        have h12 : 3 / 8 ≤ 1 / 2 + t := by
          have := abs_lt.mp ht; linarith [morseDelta_lt]
        have hL : cLo * t ^ 2 ≤ -logCos t := (hLbd t ht_Icc).1
        have hsq2 : (Real.sqrt x * t) ^ 2 = x * t ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
        rw [hsq2]
        have hprod : (3 / 8 : ℝ) * (cLo * t ^ 2) ≤ (1 / 2 + t) * (-logCos t) :=
          mul_le_mul h12 hL (by positivity) (by linarith)
        unfold Phi; dsimp only [x0]
        nlinarith [hprod]
      have hpoly : (1 + Real.sqrt x * |t|) ^ p ≤ (2 : ℝ) ^ p * (1 + (Real.sqrt x * t) ^ (2 * p)) := by
        let u : ℝ := Real.sqrt x * |t|
        have hu0 : 0 ≤ u := by dsimp only [u]; positivity
        have hle_max : 1 + u ≤ 2 * max 1 u := by
          linarith [le_max_left 1 u, le_max_right 1 u]
        have hmax_pow : (max 1 u) ^ p ≤ 1 + u ^ (2 * p) := by
          rcases le_total u 1 with hu1 | hu1
          · rw [max_eq_left hu1, one_pow]; linarith [pow_nonneg hu0 (2 * p)]
          · rw [max_eq_right hu1]
            have hup : u ^ p ≤ u ^ (2 * p) := pow_le_pow_right₀ hu1 (by omega)
            linarith
        have hu2p : u ^ (2 * p) = (Real.sqrt x * t) ^ (2 * p) := by
          dsimp only [u]
          rw [mul_pow, mul_pow]
          congr 1
          rw [pow_mul, pow_mul, sq_abs]
        calc (1 + u) ^ p ≤ (2 * max 1 u) ^ p := pow_le_pow_left₀ (by linarith) hle_max p
          _ = (2 : ℝ) ^ p * (max 1 u) ^ p := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ p * (1 + u ^ (2 * p)) := by gcongr
          _ = (2 : ℝ) ^ p * (1 + (Real.sqrt x * t) ^ (2 * p)) := by rw [hu2p]
      have hcentral_eq : (fun s => chi s * 1 * Real.exp (x * Phi s)) = centralF x := by
        ext s; unfold centralF; simp
      rw [hcentral_eq] at hbd
      dsimp only [g]
      calc |iteratedDeriv p (centralF x) t|
          ≤ C0 * Real.sqrt x ^ p * (1 + Real.sqrt x * |t|) ^ p * Real.exp (x * Phi t) := hbd
        _ ≤ C0 * Real.sqrt x ^ p * ((2 : ℝ) ^ p * (1 + (Real.sqrt x * t) ^ (2 * p))) *
              Real.exp (-x0 * (Real.sqrt x * t) ^ 2 / 4) := by
            have h0p : 0 ≤ (Real.sqrt x * t) ^ (2 * p) := pow_two_mul_nonneg _ p
            have h1 : 0 ≤ (1 + Real.sqrt x * |t|) ^ p := by positivity
            have h2 : 0 ≤ Real.exp (x * Phi t) := (Real.exp_pos _).le
            have h3 : Real.exp (x * Phi t) ≤ Real.exp (-x0 * (Real.sqrt x * t) ^ 2 / 4) :=
              Real.exp_le_exp.mpr hPhi_le
            have h4 : 0 ≤ C0 * Real.sqrt x ^ p * ((2 : ℝ) ^ p * (1 + (Real.sqrt x * t) ^ (2 * p))) := by
              positivity
            gcongr
        _ = C0 * (2 : ℝ) ^ p * Real.sqrt x ^ p *
              ((1 + (Real.sqrt x * t) ^ (2 * p)) * Real.exp (-x0 * (Real.sqrt x * t) ^ 2 / 4)) := by
            ring
  have hint_le := integral_mono hint_lhs hg_int hpt
  have hg_eval : ∫ t : ℝ, g t = C0 * (2 : ℝ) ^ p * I0 * Real.sqrt x ^ p / Real.sqrt x := by
    have hcomp := Measure.integral_comp_mul_left
      (fun v : ℝ => (1 + v ^ (2 * p)) * Real.exp (-x0 * v ^ 2 / 4)) (Real.sqrt x)
    rw [abs_of_pos (inv_pos.mpr hsq_pos), smul_eq_mul] at hcomp
    have hI0_eq : ∫ v : ℝ, (1 + v ^ (2 * p)) * Real.exp (-x0 * v ^ 2 / 4) = I0 := by
      have hrew : (fun v : ℝ => (1 + v ^ (2 * p)) * Real.exp (-x0 * v ^ 2 / 4)) =
          fun v : ℝ => v ^ (2 * 0) * Real.exp (-x0 * v ^ 2 / 4) +
            v ^ (2 * p) * Real.exp (-x0 * v ^ 2 / 4) := by
        ext v; simp [add_mul]
      rw [hrew, integral_add (gaussian_moment_integrable 0 hx0_pos) (gaussian_moment_integrable p hx0_pos)]
    dsimp only [g]
    rw [integral_const_mul, hcomp, hI0_eq]
    ring
  linarith

private lemma fourier_ibp_bound (p : ℕ) :
    ∀ (f : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
    ∀ {R : ℝ}, 0 < R → (∀ t : ℝ, R ≤ |t| → f t = 0) →
    ∀ {ξ : ℝ}, ξ ≠ 0 →
      (2 * Real.pi * |ξ|) ^ p * ‖𝓕 (fun t : ℝ => (f t : ℂ)) ξ‖ ≤
        ∫ t : ℝ, |iteratedDeriv p f t| := by
  induction p with
  | zero =>
    intro f _ _ _ _ ξ _
    rw [pow_zero, one_mul, Real.fourier_real_eq_integral_exp_smul]
    calc ‖∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • (f v : ℂ)‖
        ≤ ∫ v : ℝ, ‖Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • (f v : ℂ)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, |iteratedDeriv 0 f v| := by
          congr 1; ext v
          rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, iteratedDeriv_zero]
  | succ p ih =>
    intro f hf R hR hsupp ξ hξ
    have hdsupp : ∀ t : ℝ, R ≤ |t| → deriv f t = 0 := supp_deriv_of_supp_gen hR hsupp
    have hstep : 2 * Real.pi * |ξ| * ‖𝓕 (fun t : ℝ => (f t : ℂ)) ξ‖ =
        ‖𝓕 (fun t : ℝ => ((deriv f t : ℝ) : ℂ)) ξ‖ := by
      have hF_eq : ∀ (g : ℝ → ℝ), (∀ t : ℝ, R ≤ |t| → g t = 0) →
          𝓕 (fun t : ℝ => (g t : ℂ)) ξ =
          ∫ t in (-R)..R, (g t : ℂ) * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) := by
        intro g hgs
        rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by linarith),
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; ext t
        by_cases ht : t ∈ Ioc (-R) R
        · simp [Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
        · simp only [Set.indicator_of_notMem ht]
          have habs : R ≤ |t| := by
            rw [mem_Ioc] at ht
            rcases le_or_gt t (-R) with h1 | h1
            · rw [abs_of_neg (by linarith)]; linarith
            · have h2 : R < t := by linarith [not_and.mp ht h1]
              rw [abs_of_pos (by linarith)]; linarith
          simp [hgs t habs]
      let c : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
      have hderiv_u : ∀ t ∈ uIcc (-R) R, HasDerivAt (fun s : ℝ => (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
        fun t _ => ((hf.differentiable (by simp) t).hasDerivAt).ofReal_comp
      have hderiv_v : ∀ t ∈ uIcc (-R) R,
          HasDerivAt (fun s : ℝ => Complex.exp (((-2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I))
            (c * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => (((-2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I)) c t := by
          have h1 : HasDerivAt (fun s : ℝ => -2 * Real.pi * s * ξ) (-2 * Real.pi * ξ) t := by
            have := ((hasDerivAt_id t).const_mul (-2 * Real.pi)).mul_const ξ
            exact this.congr_deriv (by ring)
          simpa [c] using h1.ofReal_comp.mul_const Complex.I
        exact hlin.cexp.congr_deriv (by ring)
      have hcd_df : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv f) := hf.deriv'
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
        ((Complex.continuous_ofReal.comp hcd_df.continuous).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hfR : f R = 0 := hsupp R (by rw [abs_of_pos hR])
      have hfmR : f (-R) = 0 := hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
      rw [hfR, hfmR, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp
      have hpull : (∫ t in (-R)..R, (f t : ℂ) * (c * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I))) =
          c * ∫ t in (-R)..R, (f t : ℂ) * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hpull] at hibp
      rw [hF_eq f hsupp, hF_eq (deriv f) hdsupp]
      have hnorm_c : ‖c‖ = 2 * Real.pi * |ξ| := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      calc 2 * Real.pi * |ξ| * ‖∫ t in (-R)..R, (f t : ℂ) * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)‖
          = ‖c * ∫ t in (-R)..R, (f t : ℂ) * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)‖ := by
            rw [norm_mul, hnorm_c]
        _ = ‖-(∫ t in (-R)..R, ((deriv f t : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I))‖ := by
            rw [hibp]
        _ = ‖∫ t in (-R)..R, ((deriv f t : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)‖ :=
            norm_neg _
    have hih := ih (deriv f) hf.deriv' hR hdsupp hξ
    rw [pow_succ, mul_assoc, hstep]
    simpa only [iteratedDeriv_succ'] using hih

private lemma central_sum_sub_integral_asymp (m : ℕ) (hm : 1 ≤ m) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(∑ i ∈ Finset.Icc 1 n, centralF ((m : ℝ) * n) ((i : ℝ) / n - 1 / 2)) -
        (n : ℝ) * (∫ t : ℝ, centralF ((m : ℝ) * n) t)| ≤
      C / ((n : ℝ) ^ J * Real.sqrt n) := by
  let p : ℕ := 2 * J + 4
  obtain ⟨Cp, hCp0, hCp⟩ := centralF_L1_deriv_bound p
  have hsum2 : Summable (fun r : ℤ => if r = 0 then (0 : ℝ) else (|(r : ℝ)| ^ (2 : ℕ))⁻¹) := by
    have hs : Summable (fun r : ℤ => |(r : ℝ)| ^ (-(2 : ℝ))) :=
      Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)
    refine hs.of_nonneg_of_le (fun r => by split_ifs <;> positivity) fun r => ?_
    split_ifs with hr
    · positivity
    · rw [← Real.rpow_natCast, ← Real.rpow_neg (abs_nonneg _)]; norm_num
  let S2 : ℝ := ∑' r : ℤ, if r = 0 then (0 : ℝ) else (|(r : ℝ)| ^ (2 : ℕ))⁻¹
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun r => by split_ifs <;> positivity
  let Ctot : ℝ := Cp * (m : ℝ) ^ (J + 2) / ((2 * Real.pi) ^ p * Real.sqrt m) * S2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨Ctot, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := (m : ℝ) * n
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    dsimp only [x]; nlinarith
  let g : ℝ → ℂ := fun y => (centralF x ((y - (n : ℝ) / 2) / n) : ℂ)
  -- Express Fourier transform of g in terms of Fourier transform of centralF x
  have hFg : ∀ ξ : ℝ,
      𝓕 g ξ = (n : ℂ) * Complex.exp (((-Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
        𝓕 (fun t : ℝ => (centralF x t : ℂ)) ((n : ℝ) * ξ) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    let h : ℝ → ℂ := fun u =>
      Complex.exp (((-2 * Real.pi * (u + (n : ℝ) / 2) * ξ : ℝ) : ℂ) * Complex.I) •
        (centralF x (u / n) : ℂ)
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun y : ℝ => Complex.exp (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I) • g y) ((n : ℝ) / 2)
    have h1 : (∫ y : ℝ, Complex.exp (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I) • g y) =
        ∫ u : ℝ, h u := by
      rw [← hshift]
      congr 1; ext u; dsimp only [g, h]
      simp [add_sub_cancel_right]
    have hscale := Measure.integral_comp_mul_left h (n : ℝ)
    rw [abs_of_pos (inv_pos.mpr hn_pos)] at hscale
    have h2 : ∫ u : ℝ, h u = (n : ℂ) * ∫ t : ℝ, h ((n : ℝ) * t) := by
      have hmul := congr_arg (fun z : ℂ => (n : ℂ) * z) hscale
      have hreal_smul : (n : ℂ) * (((n : ℝ)⁻¹ : ℝ) • ∫ u : ℝ, h u) = ∫ u : ℝ, h u := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hn_pos.ne', Complex.ofReal_one, one_mul]
      rw [hreal_smul] at hmul
      exact hmul.symm
    rw [h1, h2, ← integral_const_mul, ← integral_const_mul]
    congr 1; ext t
    dsimp only [h]
    rw [mul_div_cancel_left₀ t hn_pos.ne', smul_eq_mul, smul_eq_mul]
    have hexp : Complex.exp (((-2 * Real.pi * ((n : ℝ) * t + (n : ℝ) / 2) * ξ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-2 * Real.pi * t * ((n : ℝ) * ξ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  -- Bound ‖𝓕 g ξ‖ for ξ ≠ 0 using p-fold IBP
  have hFg_bd : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 g ξ‖ ≤ Cp * (m : ℝ) ^ (J + 2) / ((2 * Real.pi) ^ p * Real.sqrt m) /
        ((n : ℝ) ^ (J + 1) * Real.sqrt n) / |ξ| ^ p := by
    intro ξ hξ
    rw [hFg ξ, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_natCast]
    have hnξ : (n : ℝ) * ξ ≠ 0 := mul_ne_zero hn_pos.ne' hξ
    have hibp := fourier_ibp_bound p (centralF x) (centralF_contDiff x)
      (R := morseDelta / 2) (by linarith [morseDelta_pos])
      (fun t ht => centralF_supp x ht) hnξ
    have hL1 := hCp x hx_ge1
    have hden_pos : 0 < (2 * Real.pi * |(n : ℝ) * ξ|) ^ p := by
      have : 0 < |(n : ℝ) * ξ| := abs_pos.mpr hnξ
      positivity
    have hF_le : ‖𝓕 (fun t : ℝ => (centralF x t : ℂ)) ((n : ℝ) * ξ)‖ ≤
        (Cp * Real.sqrt x ^ p / Real.sqrt x) / (2 * Real.pi * |(n : ℝ) * ξ|) ^ p := by
      rw [le_div_iff₀' hden_pos]
      exact hibp.trans hL1
    have hsqp : Real.sqrt x ^ p = x ^ (J + 2) := by
      dsimp only [p]
      rw [show 2 * J + 4 = 2 * (J + 2) by ring, pow_mul, Real.sq_sqrt (by linarith)]
    calc (n : ℝ) * ‖𝓕 (fun t : ℝ => (centralF x t : ℂ)) ((n : ℝ) * ξ)‖
        ≤ (n : ℝ) * ((Cp * Real.sqrt x ^ p / Real.sqrt x) / (2 * Real.pi * |(n : ℝ) * ξ|) ^ p) := by
          gcongr
      _ = Cp * (m : ℝ) ^ (J + 2) / ((2 * Real.pi) ^ p * Real.sqrt m) /
            ((n : ℝ) ^ (J + 1) * Real.sqrt n) / |ξ| ^ p := by
          rw [hsqp, abs_mul, abs_of_pos hn_pos, show 2 * Real.pi * ((n : ℝ) * |ξ|) =
              (2 * Real.pi) * (n : ℝ) * |ξ| by ring, mul_pow, mul_pow]
          dsimp only [x]
          rw [mul_pow, Real.sqrt_mul hm_pos.le]
          have hnp : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (J + 2) * (n : ℝ) ^ (J + 1) := by
            rw [← pow_succ', ← pow_add]; congr 1; dsimp only [p]; omega
          rw [hnp]
          have h1 : (2 * Real.pi) ^ p ≠ 0 := by positivity
          have h2 : Real.sqrt m ≠ 0 := by positivity
          have h3 : Real.sqrt n ≠ 0 := by positivity
          have h4 : (n : ℝ) ^ (J + 2) ≠ 0 := by positivity
          have h5 : (n : ℝ) ^ (J + 1) ≠ 0 := by positivity
          have h6 : |ξ| ^ p ≠ 0 := pow_ne_zero p (abs_ne_zero.mpr hξ)
          field_simp [hn_pos.ne', h1, h2, h3, h4, h5, h6]
  -- Apply Poisson summation to g at 0
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact Complex.continuous_ofReal.comp ((centralF_contDiff x).continuous.comp (by fun_prop))
  have hg_decay : g =O[cocompact ℝ] fun y : ℝ => |y| ^ (-(2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have hcomp : ∀ᶠ y : ℝ in cocompact ℝ, (n : ℝ) ≤ |y| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
      refine ⟨(Filter.eventually_le_atBot (-(n : ℝ))).mono fun y hy => ?_,
        (Filter.eventually_ge_atTop (n : ℝ)).mono fun y hy => ?_⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact hy
    filter_upwards [hcomp] with y hy
    have hgt : morseDelta / 2 ≤ |(y - (n : ℝ) / 2) / n| := by
      have h1 : (n : ℝ) / 2 ≤ |y - (n : ℝ) / 2| := by
        have htri := abs_sub_abs_le_abs_sub y ((n : ℝ) / 2)
        rw [abs_of_pos (half_pos hn_pos)] at htri
        linarith
      rw [abs_div, abs_of_pos hn_pos]
      have h2 : (1 / 2 : ℝ) ≤ |y - (n : ℝ) / 2| / n := by
        rw [le_div_iff₀ hn_pos]; linarith
      linarith [morseDelta_lt]
    dsimp only [g]
    rw [centralF_supp x hgt, Complex.ofReal_zero, norm_zero, zero_mul]
  have hFg_decay : (𝓕 g) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := by
    let K : ℝ := Cp * (m : ℝ) ^ (J + 2) / ((2 * Real.pi) ^ p * Real.sqrt m) /
      ((n : ℝ) ^ (J + 1) * Real.sqrt n)
    refine Asymptotics.IsBigO.of_bound K ?_
    have hcomp : ∀ᶠ ξ : ℝ in cocompact ℝ, (1 : ℝ) ≤ |ξ| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
      refine ⟨(Filter.eventually_le_atBot (-1 : ℝ)).mono fun ξ hξ => ?_,
        (Filter.eventually_ge_atTop (1 : ℝ)).mono fun ξ hξ => ?_⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact hξ
    filter_upwards [hcomp] with ξ hξ
    have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hξ; linarith
    have hpow_le : |ξ| ^ (2 : ℕ) ≤ |ξ| ^ p := pow_le_pow_right₀ hξ (by dsimp only [p]; omega)
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    calc ‖𝓕 g ξ‖ ≤ K / |ξ| ^ p := hFg_bd ξ hξ0
      _ ≤ K / |ξ| ^ (2 : ℕ) := div_le_div_of_nonneg_left hK0 (by positivity) hpow_le
      _ = K * ‖|ξ| ^ (-(2 : ℝ))‖ := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, div_eq_mul_inv]
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont (b := 2) (by norm_num)
    hg_decay hFg_decay 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
  -- LHS tsum equals the finite sum over Icc 1 n
  have hlhs_eq : (∑' k : ℤ, g (k : ℝ)) =
      ((∑ i ∈ Finset.Icc 1 n, centralF x ((i : ℝ) / n - 1 / 2) : ℝ) : ℂ) := by
    have hfin : ∀ k : ℤ, k ∉ Finset.Icc (1 : ℤ) (n : ℤ) → g (k : ℝ) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hgt : morseDelta / 2 ≤ |((k : ℝ) - (n : ℝ) / 2) / n| := by
        rw [abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
        rcases le_or_gt (1 : ℤ) k with h1 | h1
        · have h2 : (n : ℤ) < k := by omega
          have h2r : (n : ℝ) < (k : ℝ) := by exact_mod_cast h2
          rw [abs_of_pos (by linarith)]; nlinarith [morseDelta_lt]
        · have h1r : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
          rw [abs_of_neg (by linarith)]; nlinarith [morseDelta_lt]
      dsimp only [g]; rw [centralF_supp x hgt, Complex.ofReal_zero]
    rw [tsum_eq_sum hfin, Complex.ofReal_sum]
    refine Finset.sum_bij (fun (k : ℤ) _ => k.toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      dsimp only [g]
      congr 1; congr 1
      rw [hk_eq]; field_simp [hn_pos.ne']
  -- Term r = 0 in RHS equals n * ∫ centralF x
  have hFg0 : 𝓕 g 0 = (((n : ℝ) * ∫ t : ℝ, centralF x t : ℝ) : ℂ) := by
    rw [hFg 0]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.fourier_real_eq_integral_exp_smul, one_smul]
    have hofR : (∫ t : ℝ, (centralF x t : ℂ)) = ((∫ t : ℝ, centralF x t : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofR, Complex.ofReal_mul, Complex.ofReal_natCast]
  -- Subtract r = 0 term from RHS
  have hsumm_Fg : Summable (fun r : ℤ => 𝓕 g (r : ℝ)) := by
    refine summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      (hFg_decay.comp_tendsto Int.tendsto_coe_cofinite)
  have hsub_eq : (∑' r : ℤ, 𝓕 g (r : ℝ)) - 𝓕 g 0 =
      ∑' r : ℤ, if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ) := by
    have hsplit_pt : ∀ r : ℤ,
        (if r = 0 then 𝓕 g 0 else (0 : ℂ)) + (if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)) =
        𝓕 g (r : ℝ) := by
      intro r; split_ifs <;> simp [*]
    have hs1 : Summable (fun r : ℤ => if r = 0 then 𝓕 g 0 else (0 : ℂ)) :=
      summable_of_ne_finset_zero (s := {0}) fun r hr => by
        simp only [Finset.mem_singleton] at hr; simp [hr]
    have hs2 : Summable (fun r : ℤ => if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)) := by
      have hdiff : (fun r : ℤ => if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)) =
          (fun r : ℤ => 𝓕 g (r : ℝ)) - (fun r : ℤ => if r = 0 then 𝓕 g 0 else 0) := by
        ext r; simp only [Pi.sub_apply]; split_ifs <;> simp [*]
      rw [hdiff]; exact hsumm_Fg.sub hs1
    have hsum_add := hs1.tsum_add hs2
    simp_rw [hsplit_pt] at hsum_add
    rw [tsum_ite_eq] at hsum_add
    linear_combination hsum_add
  have hdiff_c : (((∑ i ∈ Finset.Icc 1 n, centralF x ((i : ℝ) / n - 1 / 2)) -
        (n : ℝ) * (∫ t : ℝ, centralF x t) : ℝ) : ℂ) =
      ∑' r : ℤ, if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ) := by
    rw [Complex.ofReal_sub, ← hlhs_eq, ← hFg0, hpois, hsub_eq]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c]
  let K : ℝ := Cp * (m : ℝ) ^ (J + 2) / ((2 * Real.pi) ^ p * Real.sqrt m) /
    ((n : ℝ) ^ (J + 1) * Real.sqrt n)
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hterm_le : ∀ r : ℤ, ‖if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)‖ ≤
      K * (if r = 0 then (0 : ℝ) else (|(r : ℝ)| ^ (2 : ℕ))⁻¹) := by
    intro r
    split_ifs with hr
    · simp
    · have hrR : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
      have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |r| := Int.one_le_abs hr
        have : (1 : ℝ) ≤ ((|r| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa only [Int.cast_abs] using this
      have hpow_le : |(r : ℝ)| ^ (2 : ℕ) ≤ |(r : ℝ)| ^ p :=
        pow_le_pow_right₀ hr1 (by dsimp only [p]; omega)
      calc ‖𝓕 g (r : ℝ)‖ ≤ K / |(r : ℝ)| ^ p := hFg_bd (r : ℝ) hrR
        _ ≤ K / |(r : ℝ)| ^ (2 : ℕ) := div_le_div_of_nonneg_left hK0 (by positivity) hpow_le
        _ = K * (|(r : ℝ)| ^ (2 : ℕ))⁻¹ := div_eq_mul_inv _ _
  have hsumm_norm : Summable (fun r : ℤ => ‖if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)‖) :=
    (hsum2.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  calc ‖∑' r : ℤ, if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)‖
      ≤ ∑' r : ℤ, ‖if r = 0 then (0 : ℂ) else 𝓕 g (r : ℝ)‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' r : ℤ, K * (if r = 0 then (0 : ℝ) else (|(r : ℝ)| ^ (2 : ℕ))⁻¹) :=
        hsumm_norm.tsum_le_tsum hterm_le (hsum2.mul_left K)
    _ = K * S2 := tsum_mul_left
    _ = Ctot / ((n : ℝ) ^ (J + 1) * Real.sqrt n) := by dsimp only [K, Ctot]; ring
    _ ≤ Ctot / ((n : ℝ) ^ J * Real.sqrt n) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hpow : (n : ℝ) ^ J ≤ (n : ℝ) ^ (J + 1) := pow_le_pow_right₀ hn1 (by omega)
        have hden : (n : ℝ) ^ J * Real.sqrt n ≤ (n : ℝ) ^ (J + 1) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-! ## Part 5: Endpoint Expansion, Tail Bounds, and Final Assembly -/

private lemma sinc_eq_dslope : Real.sinc = dslope Real.sin 0 := by
  ext z
  by_cases hz : z = 0
  · subst hz; simp [Real.sinc_zero, dslope_same, Real.deriv_sin]
  · rw [Real.sinc_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field, Real.sin_zero,
      sub_zero, sub_zero]

private lemma sinc_contDiffAt (z : ℝ) : ContDiffAt ℝ ⊤ Real.sinc z := by
  by_cases hz : z = 0
  · subst hz
    obtain ⟨p, hp⟩ := Real.analyticAt_sin (x := (0 : ℝ))
    have hs : AnalyticAt ℝ (dslope Real.sin 0) 0 := ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    rw [sinc_eq_dslope]
    exact hs.contDiffAt
  · have hdiv : ContDiffAt ℝ ⊤ (fun w : ℝ => Real.sin w / w) z :=
      Real.contDiff_sin.contDiffAt.div contDiffAt_id hz
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact Real.sinc_of_ne_zero hw

private lemma endpoint_approx (m : ℕ) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑ i ∈ Finset.Icc 1 J, Real.sin (Real.pi * i / n) ^ (m * i)) - endpoint m n J| ≤
        C / ((n : ℝ) ^ J * Real.sqrt n) := by
  let R : ℝ := Real.pi * (J : ℝ) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hterm : ∀ i : ℕ, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ z ∈ Icc (-R) R,
      |Real.sinc z ^ (m * i) -
        ∑ j ∈ Finset.range (J + 1),
          (iteratedDeriv (2 * j) (fun w : ℝ => Real.sinc w ^ (m * i)) 0 /
            ((2 * j).factorial : ℝ)) * z ^ (2 * j)| ≤
      Mi * |z| ^ (2 * J + 2) := by
    intro i
    refine even_taylor_bound hR_pos (fun w _ => (sinc_contDiffAt w).pow (m * i)) (fun w _ => ?_) J
    rw [Real.sinc_neg]
  choose Mi hMi0 hMi using hterm
  let c : ℕ → ℕ → ℝ := fun i j =>
    iteratedDeriv (2 * j) (fun w : ℝ => Real.sinc w ^ (m * i)) 0 / ((2 * j).factorial : ℝ)
  let Ctot : ℝ := ∑ i ∈ Finset.Icc 1 J,
    (Mi i * R ^ (m * i + 2 * J + 2) +
      ∑ j ∈ Finset.range (J + 1), |c i j| * R ^ (m * i + 2 * j))
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (hMi0 i) (pow_nonneg hR_pos.le _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le _))
  refine ⟨Ctot, hCtot0, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold endpoint
  rw [← Finset.sum_sub_distrib]
  have hsum_le : |∑ i ∈ Finset.Icc 1 J,
        (Real.sin (Real.pi * i / n) ^ (m * i) -
          ∑ j ∈ Finset.range (J + 1),
            if m * i + 2 * j ≤ J then c i j * (Real.pi * i / n) ^ (m * i + 2 * j) else 0)| ≤
      Ctot / (n : ℝ) ^ (J + 1) := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi_le : (i : ℝ) ≤ J := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    let z : ℝ := Real.pi * (i : ℝ) / n
    have hz_pos : 0 < z := by dsimp only [z]; positivity
    have hz_le_R : z ≤ R := by
      dsimp only [z, R]
      have h1 : Real.pi * (i : ℝ) / n ≤ Real.pi * (i : ℝ) := div_le_self (by positivity) hn_ge1
      have h2 : Real.pi * (i : ℝ) ≤ Real.pi * (J : ℝ) := by gcongr
      linarith
    have hz_le_Rdiv : z ≤ R / n := by
      dsimp only [z, R]
      have h1 : Real.pi * (i : ℝ) ≤ Real.pi * (J : ℝ) + 1 := by
        have : Real.pi * (i : ℝ) ≤ Real.pi * (J : ℝ) := by gcongr
        linarith
      exact div_le_div_of_nonneg_right h1 hn_pos.le
    have hz_mem : z ∈ Icc (-R) R := ⟨by linarith, hz_le_R⟩
    have hsin_eq : Real.sin z ^ (m * i) = z ^ (m * i) * Real.sinc z ^ (m * i) := by
      rw [Real.sinc_of_ne_zero hz_pos.ne', ← mul_pow, mul_div_cancel₀ _ hz_pos.ne']
    have hsplit_i :
        Real.sin z ^ (m * i) -
          (∑ j ∈ Finset.range (J + 1), if m * i + 2 * j ≤ J then c i j * z ^ (m * i + 2 * j) else 0) =
        z ^ (m * i) * (Real.sinc z ^ (m * i) - ∑ j ∈ Finset.range (J + 1), c i j * z ^ (2 * j)) +
        ∑ j ∈ Finset.range (J + 1), if m * i + 2 * j ≤ J then 0 else c i j * z ^ (m * i + 2 * j) := by
      have hmul_sum : z ^ (m * i) * ∑ j ∈ Finset.range (J + 1), c i j * z ^ (2 * j) =
          ∑ j ∈ Finset.range (J + 1), c i j * z ^ (m * i + 2 * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      have hite_sum :
          (∑ j ∈ Finset.range (J + 1), if m * i + 2 * j ≤ J then c i j * z ^ (m * i + 2 * j) else 0) +
          (∑ j ∈ Finset.range (J + 1), if m * i + 2 * j ≤ J then 0 else c i j * z ^ (m * i + 2 * j)) =
          ∑ j ∈ Finset.range (J + 1), c i j * z ^ (m * i + 2 * j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsin_eq, mul_sub, hmul_sum]
      linarith
    have hpow_div : ∀ d : ℕ, J + 1 ≤ d → z ^ d ≤ R ^ d / (n : ℝ) ^ (J + 1) := by
      intro d hd
      calc z ^ d ≤ (R / n) ^ d := pow_le_pow_left₀ hz_pos.le hz_le_Rdiv d
        _ = R ^ d / (n : ℝ) ^ d := div_pow R (n : ℝ) d
        _ ≤ R ^ d / (n : ℝ) ^ (J + 1) :=
            div_le_div_of_nonneg_left (pow_nonneg hR_pos.le d) (by positivity)
              (pow_le_pow_right₀ hn_ge1 hd)
    have h1 : |z ^ (m * i) * (Real.sinc z ^ (m * i) - ∑ j ∈ Finset.range (J + 1), c i j * z ^ (2 * j))| ≤
        Mi i * R ^ (m * i + 2 * J + 2) / (n : ℝ) ^ (J + 1) := by
      rw [abs_mul, abs_of_pos (pow_pos hz_pos _)]
      calc z ^ (m * i) * |Real.sinc z ^ (m * i) - ∑ j ∈ Finset.range (J + 1), c i j * z ^ (2 * j)|
          ≤ z ^ (m * i) * (Mi i * |z| ^ (2 * J + 2)) := by
            gcongr; exact hMi i z hz_mem
        _ = Mi i * z ^ (m * i + 2 * J + 2) := by
            rw [abs_of_pos hz_pos, show m * i + 2 * J + 2 = m * i + (2 * J + 2) by ring, pow_add]
            ring
        _ ≤ Mi i * (R ^ (m * i + 2 * J + 2) / (n : ℝ) ^ (J + 1)) :=
            mul_le_mul_of_nonneg_left (hpow_div (m * i + 2 * J + 2) (by omega)) (hMi0 i)
        _ = Mi i * R ^ (m * i + 2 * J + 2) / (n : ℝ) ^ (J + 1) := by ring
    have h2 : |∑ j ∈ Finset.range (J + 1),
          if m * i + 2 * j ≤ J then 0 else c i j * z ^ (m * i + 2 * j)| ≤
        (∑ j ∈ Finset.range (J + 1), |c i j| * R ^ (m * i + 2 * j)) / (n : ℝ) ^ (J + 1) := by
      rw [Finset.sum_div]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs with hle
      · rw [abs_zero]; positivity
      · have hgt : J + 1 ≤ m * i + 2 * j := by omega
        rw [abs_mul, abs_of_pos (pow_pos hz_pos _)]
        calc |c i j| * z ^ (m * i + 2 * j)
            ≤ |c i j| * (R ^ (m * i + 2 * j) / (n : ℝ) ^ (J + 1)) := by
              gcongr; exact hpow_div _ hgt
          _ = |c i j| * R ^ (m * i + 2 * j) / (n : ℝ) ^ (J + 1) := by ring
    change |Real.sin z ^ (m * i) -
      ∑ j ∈ Finset.range (J + 1), if m * i + 2 * j ≤ J then c i j * z ^ (m * i + 2 * j) else 0| ≤ _
    rw [hsplit_i, add_div]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsq_le : Real.sqrt n ≤ n := by nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg n]
  have hden : (n : ℝ) ^ J * Real.sqrt n ≤ (n : ℝ) ^ (J + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hn_pos.le J)
  exact hsum_le.trans (div_le_div_of_nonneg_left hCtot0 (by positivity) hden)

private lemma tail_regimeA_bound (m : ℕ) (hm : 1 ≤ m) (J n : ℕ)
    (hnJ : 4 * J + 8 ≤ n)
    (hnPi : Nat.ceil (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) + 1 ≤ n) :
    ∑ i ∈ Finset.Icc (J + 1) (2 * J + 3),
      (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i) ≤
    (((2 * J + 3 : ℕ) : ℝ) * (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1)) / (n : ℝ) ^ (J + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hptA : ∀ i ∈ Finset.Icc (J + 1) (2 * J + 3),
      (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i) ≤
      (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1) / (n : ℝ) ^ (J + 1) := by
    intro i hi
    have hi1 : J + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ 2 * J + 3 := (Finset.mem_Icc.mp hi).2
    have hi2r : (i : ℝ) ≤ ((2 * J + 3 : ℕ) : ℝ) := by exact_mod_cast hi2
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (i : ℝ) / n) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [div_le_iff₀ hn_pos]; have : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
            nlinarith [Real.pi_pos])
    have hsin_le : Real.sin (Real.pi * (i : ℝ) / n) ≤
        Real.pi * ((2 * J + 3 : ℕ) : ℝ) / n := by
      calc Real.sin (Real.pi * (i : ℝ) / n)
          ≤ Real.pi * (i : ℝ) / n := Real.sin_le (by positivity)
        _ ≤ Real.pi * ((2 * J + 3 : ℕ) : ℝ) / n := by gcongr
    have hle1 : Real.pi * ((2 * J + 3 : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      have hceil : Real.pi * ((2 * J + 3 : ℕ) : ℝ) ≤ (Nat.ceil (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have hcn : (Nat.ceil (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) : ℝ) ≤ n := by
        exact_mod_cast (by omega : Nat.ceil (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ≤ n)
      linarith
    have hmi : J + 1 ≤ m * i := by nlinarith [hm, hi1]
    calc (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i)
        ≤ 1 * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) := by
          have : 1 - chi ((i : ℝ) / n - 1 / 2) ≤ 1 := by linarith [chi_nonneg ((i : ℝ) / n - 1 / 2)]
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hsin_nn _)
      _ = Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) := one_mul _
      _ ≤ (Real.pi * ((2 * J + 3 : ℕ) : ℝ) / n) ^ (m * i) := pow_le_pow_left₀ hsin_nn hsin_le _
      _ ≤ (Real.pi * ((2 * J + 3 : ℕ) : ℝ) / n) ^ (J + 1) := pow_le_pow_of_le_one (by positivity) hle1 hmi
      _ = (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1) / (n : ℝ) ^ (J + 1) := div_pow _ _ _
  calc ∑ i ∈ Finset.Icc (J + 1) (2 * J + 3),
        (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i)
      ≤ ∑ _ ∈ Finset.Icc (J + 1) (2 * J + 3),
          (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1) / (n : ℝ) ^ (J + 1) :=
        Finset.sum_le_sum hptA
    _ = ((Finset.Icc (J + 1) (2 * J + 3)).card : ℝ) *
          ((Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1) / (n : ℝ) ^ (J + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * J + 3 : ℕ) : ℝ) *
          ((Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1) / (n : ℝ) ^ (J + 1)) := by
        have hcard : (Finset.Icc (J + 1) (2 * J + 3)).card ≤ 2 * J + 3 := by
          rw [Nat.card_Icc]; omega
        have hcardr : ((Finset.Icc (J + 1) (2 * J + 3)).card : ℝ) ≤ ((2 * J + 3 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        gcongr
    _ = (((2 * J + 3 : ℕ) : ℝ) * (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1)) / (n : ℝ) ^ (J + 1) := by
        ring

private lemma tail_regimeBC_bound (m : ℕ) (hm : 1 ≤ m) (J : ℕ) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ n : ℕ, 16 ≤ n →
      ∑ i ∈ Finset.Icc (2 * J + 4) n,
        (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i) ≤
      CB / (n : ℝ) ^ (J + 1) := by
  have hcos_pos : 0 < Real.cos (Real.pi * (morseDelta / 4)) :=
    cos_pi_mul_pos ⟨by linarith [morseDelta_pos], by linarith [morseDelta_lt]⟩
  have hcos_lt1 : Real.cos (Real.pi * (morseDelta / 4)) < 1 := by
    have hsin_pos : 0 < Real.sin (Real.pi * (morseDelta / 4)) :=
      Real.sin_pos_of_pos_of_lt_pi (by have := morseDelta_pos; positivity)
        (by nlinarith [morseDelta_lt, Real.pi_pos])
    have hsq : Real.cos (Real.pi * (morseDelta / 4)) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (morseDelta / 4)), sq_pos_of_pos hsin_pos]
    nlinarith
  let cRho : ℝ := -Real.log (Real.cos (Real.pi * (morseDelta / 4)))
  have hcRho_pos : 0 < cRho := by
    dsimp only [cRho]; linarith [Real.log_neg hcos_pos hcos_lt1]
  obtain ⟨Crho, hCrho0, hCrho⟩ := exp_neg_mul_le_inv_pow hcRho_pos (2 * J + 4)
  let CB : ℝ := max (Real.pi ^ (2 * J + 4)) Crho
  have hCB0 : 0 ≤ CB := le_trans (by positivity) (le_max_left _ _)
  refine ⟨CB, hCB0, fun n hn16 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hptBC : ∀ i ∈ Finset.Icc (2 * J + 4) n,
      (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i) ≤
      CB / (n : ℝ) ^ (J + 2) := by
    intro i hi
    have hi1 : 2 * J + 4 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (i : ℝ) / n) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [div_le_iff₀ hn_pos]; have : (i : ℝ) ≤ n := by exact_mod_cast hi2
            nlinarith [Real.pi_pos])
    rcases le_or_gt (i : ℝ) (Real.sqrt n) with hisq | hisq
    · have hsin_le : Real.sin (Real.pi * (i : ℝ) / n) ≤ Real.pi / Real.sqrt n := by
        calc Real.sin (Real.pi * (i : ℝ) / n)
            ≤ Real.pi * (i : ℝ) / n := Real.sin_le (by positivity)
          _ ≤ Real.pi * Real.sqrt n / n := by gcongr
          _ = Real.pi / Real.sqrt n := by
              have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
              have hsq0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
              field_simp [hsq0]; linarith
      have hle1 : Real.pi / Real.sqrt n ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr hn_pos)]
        have h4 : (4 : ℝ) ≤ Real.sqrt n := by
          rw [show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
        linarith [Real.pi_lt_four]
      have hmi : 2 * J + 4 ≤ m * i := by nlinarith [hm, hi1]
      have hsqpow : (Real.sqrt n) ^ (2 * J + 4) = (n : ℝ) ^ (J + 2) := by
        rw [show 2 * J + 4 = 2 * (J + 2) by ring, pow_mul, Real.sq_sqrt hn_pos.le]
      calc (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i)
          ≤ 1 * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) := by
            have : 1 - chi ((i : ℝ) / n - 1 / 2) ≤ 1 := by linarith [chi_nonneg ((i : ℝ) / n - 1 / 2)]
            exact mul_le_mul_of_nonneg_right this (pow_nonneg hsin_nn _)
        _ = Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) := one_mul _
        _ ≤ (Real.pi / Real.sqrt n) ^ (m * i) := pow_le_pow_left₀ hsin_nn hsin_le _
        _ ≤ (Real.pi / Real.sqrt n) ^ (2 * J + 4) := pow_le_pow_of_le_one (by positivity) hle1 hmi
        _ = Real.pi ^ (2 * J + 4) / (n : ℝ) ^ (J + 2) := by rw [div_pow, hsqpow]
        _ ≤ CB / (n : ℝ) ^ (J + 2) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hn_pos.le _)
    · let t : ℝ := (i : ℝ) / n - 1 / 2
      by_cases hsmall : |t| ≤ morseDelta / 4
      · change (1 - chi t) * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) ≤ _
        rw [chi_eq_one hsmall, sub_self, zero_mul]
        exact div_nonneg hCB0 (pow_nonneg hn_pos.le _)
      · push Not at hsmall
        have hcos_eq : Real.sin (Real.pi * (i : ℝ) / n) = Real.cos (Real.pi * t) := by
          dsimp only [t]
          rw [show Real.pi * ((i : ℝ) / n - 1 / 2) = Real.pi * (i : ℝ) / n - Real.pi / 2 by ring,
            Real.cos_sub_pi_div_two]
        have ht_Icc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
          dsimp only [t]
          have h1 : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
          have h2 : (i : ℝ) / n ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hi2
          constructor <;> linarith
        have habs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_Icc.1], ht_Icc.2⟩
        have hcos_le : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * (morseDelta / 4)) := by
          have hcos_abs : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
            rcases le_total 0 t with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
          rw [hcos_abs]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by have := morseDelta_pos; positivity, by nlinarith [morseDelta_lt, Real.pi_pos]⟩
            ⟨by positivity, by nlinarith [Real.pi_pos]⟩
            (by nlinarith [Real.pi_pos])
        have hsq_ge1 : 1 ≤ Real.sqrt n := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
        have hmi_ge : Real.sqrt n ≤ ((m * i : ℕ) : ℝ) := by
          have h1 : (i : ℝ) ≤ ((m * i : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left i hm
          linarith
        have hpow_le : Real.cos (Real.pi * (morseDelta / 4)) ^ (m * i) ≤
            Real.exp (-cRho * Real.sqrt n) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hcos_pos]
          apply Real.exp_le_exp.mpr
          have hlog_neg : Real.log (Real.cos (Real.pi * (morseDelta / 4))) < 0 :=
            Real.log_neg hcos_pos hcos_lt1
          dsimp only [cRho]; nlinarith
        have hsqpow : (Real.sqrt n) ^ (2 * J + 4) = (n : ℝ) ^ (J + 2) := by
          rw [show 2 * J + 4 = 2 * (J + 2) by ring, pow_mul, Real.sq_sqrt hn_pos.le]
        change (1 - chi t) * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) ≤ _
        calc (1 - chi t) * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i)
            ≤ 1 * Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) := by
              have : 1 - chi t ≤ 1 := by linarith [chi_nonneg t]
              exact mul_le_mul_of_nonneg_right this (pow_nonneg hsin_nn _)
          _ = Real.cos (Real.pi * t) ^ (m * i) := by rw [one_mul, hcos_eq]
          _ ≤ Real.cos (Real.pi * (morseDelta / 4)) ^ (m * i) := by
              rw [← hcos_eq]; exact pow_le_pow_left₀ hsin_nn (by rwa [hcos_eq]) _
          _ ≤ Real.exp (-cRho * Real.sqrt n) := hpow_le
          _ ≤ Crho / (Real.sqrt n) ^ (2 * J + 4) := hCrho (Real.sqrt n) hsq_ge1
          _ = Crho / (n : ℝ) ^ (J + 2) := by rw [hsqpow]
          _ ≤ CB / (n : ℝ) ^ (J + 2) :=
              div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hn_pos.le _)
  calc ∑ i ∈ Finset.Icc (2 * J + 4) n,
        (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i)
      ≤ ∑ _ ∈ Finset.Icc (2 * J + 4) n, CB / (n : ℝ) ^ (J + 2) := Finset.sum_le_sum hptBC
    _ = ((Finset.Icc (2 * J + 4) n).card : ℝ) * (CB / (n : ℝ) ^ (J + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (CB / (n : ℝ) ^ (J + 2)) := by
        have hcard : (Finset.Icc (2 * J + 4) n).card ≤ n := by rw [Nat.card_Icc]; omega
        have hcardr : ((Finset.Icc (2 * J + 4) n).card : ℝ) ≤ n := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardr (div_nonneg hCB0 (pow_nonneg hn_pos.le _))
    _ = CB / (n : ℝ) ^ (J + 1) := by
        rw [show J + 2 = (J + 1) + 1 by ring, pow_succ (n : ℝ) (J + 1)]
        have h1 : (n : ℝ) ^ (J + 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        field_simp [hn_pos.ne', h1]

private lemma sineSum_sub_centralSum_sub_endpoint (m : ℕ) (hm : 1 ≤ m) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(sineSum m n - ∑ i ∈ Finset.Icc 1 n, centralF ((m : ℝ) * n) ((i : ℝ) / n - 1 / 2)) -
        endpoint m n J| ≤
      C / ((n : ℝ) ^ J * Real.sqrt n) := by
  obtain ⟨Cend, hCend0, hCend⟩ := endpoint_approx m J
  obtain ⟨CB, hCB0, hCB⟩ := tail_regimeBC_bound m hm J
  let CA : ℝ := ((2 * J + 3 : ℕ) : ℝ) * (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) ^ (J + 1)
  have hCA0 : 0 ≤ CA := by dsimp only [CA]; positivity
  let Ctot : ℝ := Cend + CA + CB
  let N0 : ℕ := max 16 (max (4 * J + 8) (Nat.ceil (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) + 1))
  refine ⟨Ctot, by linarith, N0, fun n hn => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnJ : 4 * J + 8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnPi : Nat.ceil (Real.pi * ((2 * J + 3 : ℕ) : ℝ)) + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpt_id : ∀ i ∈ Finset.Icc 1 n,
      Real.sin (Real.pi * i / n) ^ (m * i) - centralF ((m : ℝ) * n) ((i : ℝ) / n - 1 / 2) =
      (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i) := by
    intro i _
    let t : ℝ := (i : ℝ) / n - 1 / 2
    by_cases ht : morseDelta / 2 ≤ |t|
    · unfold centralF
      rw [chi_eq_zero ht, zero_mul, sub_zero, sub_zero, one_mul]
    · push Not at ht
      have ht_oo : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
        have := abs_lt.mp ht; constructor <;> linarith [morseDelta_lt]
      have hcos_eq : Real.cos (Real.pi * t) = Real.sin (Real.pi * (i : ℝ) / n) := by
        dsimp only [t]
        rw [show Real.pi * ((i : ℝ) / n - 1 / 2) = Real.pi * (i : ℝ) / n - Real.pi / 2 by ring,
          Real.cos_sub_pi_div_two]
      have hsin_pos : 0 < Real.sin (Real.pi * (i : ℝ) / n) := by
        rw [← hcos_eq]; exact cos_pi_mul_pos ht_oo
      have hexp_eq : Real.exp ((m : ℝ) * n * Phi t) = Real.sin (Real.pi * (i : ℝ) / n) ^ (m * i) := by
        unfold Phi logCos
        rw [hcos_eq]
        have harg : (m : ℝ) * n * ((1 / 2 + t) * Real.log (Real.sin (Real.pi * (i : ℝ) / n))) =
            Real.log (Real.sin (Real.pi * (i : ℝ) / n)) * ((m * i : ℕ) : ℝ) := by
          dsimp only [t]; push_cast; field_simp [hn_pos.ne']; ring
        rw [harg, ← Real.rpow_def_of_pos hsin_pos, Real.rpow_natCast]
      unfold centralF
      rw [hexp_eq]; ring
  let a : ℕ → ℝ := fun i => (1 - chi ((i : ℝ) / n - 1 / 2)) * Real.sin (Real.pi * i / n) ^ (m * i)
  have hsplit_sum :
      (sineSum m n - ∑ i ∈ Finset.Icc 1 n, centralF ((m : ℝ) * n) ((i : ℝ) / n - 1 / 2)) -
        endpoint m n J =
      ((∑ i ∈ Finset.Icc 1 J, Real.sin (Real.pi * i / n) ^ (m * i)) - endpoint m n J) +
      ∑ i ∈ Finset.Icc (J + 1) n, a i := by
    unfold sineSum
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt_id]
    have hdisj : Disjoint (Finset.Icc 1 J) (Finset.Icc (J + 1) n) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
    have hunion : Finset.Icc 1 n = Finset.Icc 1 J ∪ Finset.Icc (J + 1) n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    have hfirst : (∑ i ∈ Finset.Icc 1 J, a i) =
        ∑ i ∈ Finset.Icc 1 J, Real.sin (Real.pi * i / n) ^ (m * i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : (i : ℝ) ≤ J := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      have hJn : (J : ℝ) / n ≤ 1 / 4 := by
        rw [div_le_iff₀ hn_pos]
        have : (4 * J : ℝ) ≤ n := by exact_mod_cast (by omega : 4 * J ≤ n)
        linarith
      have hgt : morseDelta / 2 ≤ |(i : ℝ) / n - 1 / 2| := by
        have hin : (i : ℝ) / n ≤ 1 / 4 := (div_le_div_of_nonneg_right hi_le hn_pos.le).trans hJn
        rw [abs_of_neg (by linarith)]; linarith [morseDelta_lt]
      dsimp only [a]; rw [chi_eq_zero hgt, sub_zero, one_mul]
    rw [hfirst]; ring
  rw [hsplit_sum]
  have ha_nn : ∀ i ∈ Finset.Icc (J + 1) n, 0 ≤ a i := by
    intro i hi
    have hin : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (i : ℝ) / n) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos])
    have hchi : 0 ≤ 1 - chi ((i : ℝ) / n - 1 / 2) := by linarith [chi_le_one ((i : ℝ) / n - 1 / 2)]
    exact mul_nonneg hchi (pow_nonneg hsin_nn _)
  have htail_split : (∑ i ∈ Finset.Icc (J + 1) n, a i) =
      (∑ i ∈ Finset.Icc (J + 1) (2 * J + 3), a i) + (∑ i ∈ Finset.Icc (2 * J + 4) n, a i) := by
    have hdisj : Disjoint (Finset.Icc (J + 1) (2 * J + 3)) (Finset.Icc (2 * J + 4) n) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
    have hunion : Finset.Icc (J + 1) n = Finset.Icc (J + 1) (2 * J + 3) ∪ Finset.Icc (2 * J + 4) n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hRegA : ∑ i ∈ Finset.Icc (J + 1) (2 * J + 3), a i ≤ CA / (n : ℝ) ^ (J + 1) :=
    tail_regimeA_bound m hm J n hnJ hnPi
  have hRegBC : ∑ i ∈ Finset.Icc (2 * J + 4) n, a i ≤ CB / (n : ℝ) ^ (J + 1) :=
    hCB n hn16
  have htail_nn : 0 ≤ ∑ i ∈ Finset.Icc (J + 1) n, a i := Finset.sum_nonneg ha_nn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsq_le : Real.sqrt n ≤ n := by nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg n]
  have hden : (n : ℝ) ^ J * Real.sqrt n ≤ (n : ℝ) ^ (J + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hn_pos.le J)
  have htail_bd : |∑ i ∈ Finset.Icc (J + 1) n, a i| ≤ (CA + CB) / ((n : ℝ) ^ J * Real.sqrt n) := by
    rw [abs_of_nonneg htail_nn, htail_split]
    calc _ ≤ CA / (n : ℝ) ^ (J + 1) + CB / (n : ℝ) ^ (J + 1) := add_le_add hRegA hRegBC
      _ = (CA + CB) / (n : ℝ) ^ (J + 1) := by rw [add_div]
      _ ≤ (CA + CB) / ((n : ℝ) ^ J * Real.sqrt n) :=
          div_le_div_of_nonneg_left (add_nonneg hCA0 hCB0)
            (mul_pos (pow_pos hn_pos J) (Real.sqrt_pos.mpr hn_pos)) hden
  have hend_bd := hCend n (by omega)
  calc _ ≤ |(∑ i ∈ Finset.Icc 1 J, Real.sin (Real.pi * i / n) ^ (m * i)) - endpoint m n J| +
        |∑ i ∈ Finset.Icc (J + 1) n, a i| := abs_add_le _ _
    _ ≤ Cend / ((n : ℝ) ^ J * Real.sqrt n) + (CA + CB) / ((n : ℝ) ^ J * Real.sqrt n) :=
        add_le_add hend_bd htail_bd
    _ = Ctot / ((n : ℝ) ^ J * Real.sqrt n) := by dsimp only [Ctot]; ring

private theorem main_proof :
    ∃ A : ℕ → ℕ → ℝ,
      (∀ j K : ℕ, Tendsto (fun x : ℝ =>
        x ^ K * (gammaMoment j x - ∑ k ∈ Finset.range (K + 1), A k j / x ^ k))
        atTop (nhds 0)) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ J : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
        ∀ n : ℕ, N ≤ n → |sineSum m n - OMA.S_mo_513723.center A m n J - endpoint m n J| ≤
          C / ((n : ℝ) ^ J * Real.sqrt n) := by
  refine ⟨coeffA, gammaMoment_asymp, fun m hm J => ?_⟩
  obtain ⟨C3, hC3, hbd3⟩ := central_integral_asymp m hm J
  obtain ⟨C4, hC4, hbd4⟩ := central_sum_sub_integral_asymp m hm J
  obtain ⟨C5, hC5, N5, hbd5⟩ := sineSum_sub_centralSum_sub_endpoint m hm J
  refine ⟨C3 + C4 + C5 + 1, by linarith, max 2 N5, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn5 : N5 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set S := sineSum m n
  set Sc := ∑ i ∈ Finset.Icc 1 n, centralF ((m : ℝ) * n) ((i : ℝ) / n - 1 / 2)
  set Ic := (n : ℝ) * ∫ t : ℝ, centralF ((m : ℝ) * n) t
  set Ctr := OMA.S_mo_513723.center coeffA m n J
  set Endp := endpoint m n J
  have hdecomp : S - Ctr - Endp = ((S - Sc) - Endp) + (Sc - Ic) + (Ic - Ctr) := by ring
  rw [hdecomp]
  have h1 := hbd5 n hn5
  have h2 := hbd4 n hn2
  have h3 := hbd3 n hn2
  calc |((S - Sc) - Endp) + (Sc - Ic) + (Ic - Ctr)|
      ≤ |((S - Sc) - Endp) + (Sc - Ic)| + |Ic - Ctr| := abs_add_le _ _
    _ ≤ |(S - Sc) - Endp| + |Sc - Ic| + |Ic - Ctr| := add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ C5 / ((n : ℝ) ^ J * Real.sqrt n) + C4 / ((n : ℝ) ^ J * Real.sqrt n) +
          C3 / ((n : ℝ) ^ J * Real.sqrt n) := by linarith
    _ = (C3 + C4 + C5) / ((n : ℝ) ^ J * Real.sqrt n) := by ring
    _ ≤ (C3 + C4 + C5 + 1) / ((n : ℝ) ^ J * Real.sqrt n) := by
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Mo513723Proof

theorem OMA.solution : type_of% @OMA.S_mo_513723.main :=
  Mo513723Proof.main_proof
