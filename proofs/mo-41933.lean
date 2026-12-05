import OMAStatements.S_mo_41933
import Mathlib

open OMA.S_mo_41933
open Complex Filter Set Bornology
open scoped Topology ComplexConjugate

namespace OMA.Mo41933Proof

private theorem dbar_mul {f g : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (z : ℂ) :
    dbar (fun w => f w * g w) z = dbar f z * g z + f z * dbar g z := by
  simp only [dbar, fderiv_fun_mul (hf z) (hg z), add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem del_mul {f g : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (z : ℂ) :
    del (fun w => f w * g w) z = del f z * g z + f z * del g z := by
  simp only [del, fderiv_fun_mul (hf z) (hg z), add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem dbar_add {f g : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (z : ℂ) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_fun_add (hf z) (hg z), add_apply]
  ring

private theorem smooth_dir {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ f z v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hf.fderiv_right (by simp))

private theorem smooth_del {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (del f) := by
  unfold del
  exact contDiff_const.mul ((smooth_dir hf 1).sub (contDiff_const.mul (smooth_dir hf I)))

private theorem dir_fderiv {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z v w : ℂ) :
    fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd := hs.differentiable (by simp)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w)
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv

private theorem commute {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    dbar (del f) z = del (dbar f) z := by
  have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have he := hs.eq I 1
  let A := fun x => fderiv ℝ f x 1
  let B := fun x => fderiv ℝ f x I
  have ha : DifferentiableAt ℝ A z := (smooth_dir hf 1).differentiable (by simp) z
  have hb : DifferentiableAt ℝ B z := (smooth_dir hf I).differentiable (by simp) z
  have hminus : fderiv ℝ (del f) z =
      (1 / 2 : ℂ) • (fderiv ℝ A z - I • fderiv ℝ B z) :=
    ((ha.hasFDerivAt.sub (hb.hasFDerivAt.const_mul I)).const_mul (1 / 2)).fderiv
  have hplus : fderiv ℝ (dbar f) z =
      (1 / 2 : ℂ) • (fderiv ℝ A z + I • fderiv ℝ B z) :=
    ((ha.hasFDerivAt.add (hb.hasFDerivAt.const_mul I)).const_mul (1 / 2)).fderiv
  change (1 / 2 : ℂ) * (fderiv ℝ (del f) z 1 + I * fderiv ℝ (del f) z I) =
    (1 / 2 : ℂ) * (fderiv ℝ (dbar f) z 1 - I * fderiv ℝ (dbar f) z I)
  rw [hminus, hplus]
  simp only [A, B, smul_apply, add_apply, sub_apply, smul_eq_mul, dir_fderiv hf]
  rw [he]
  ring

private theorem holomorphic_of_dbar {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (h : ∀ z, dbar f z = 0) : Differentiable ℂ f := by
  intro z
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf z, ?_⟩
  have hz := h z
  unfold dbar at hz
  have he : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by norm_num)
  rw [smul_eq_mul]
  linear_combination -I * he + fderiv ℝ f z I * I_mul_I

private noncomputable def weight (z : ℂ) : ℂ := 1 + z * conj z

private noncomputable def potential (z : ℂ) : ℂ := (weight z)⁻¹

private theorem weight_eq (z : ℂ) : weight z = (1 + ‖z‖ ^ 2 : ℝ) := by
  simp [weight, Complex.mul_conj', Complex.ofReal_add]

private theorem weight_ne (z : ℂ) : weight z ≠ 0 := by
  rw [weight_eq, Complex.ofReal_ne_zero]
  positivity

private theorem smooth_weight : ContDiff ℝ (⊤ : ℕ∞) weight := by
  unfold weight
  exact contDiff_const.add (contDiff_id.mul conjCLE.contDiff)

private theorem smooth_potential : ContDiff ℝ (⊤ : ℕ∞) potential :=
  smooth_weight.inv weight_ne

private theorem dbar_conj (z : ℂ) : dbar (fun w => conj w) z = 1 := by
  have h := conjCLE.toContinuousLinearMap.fderiv (x := z)
  unfold dbar
  rw [show fderiv ℝ (fun w => conj w) z = conjCLE.toContinuousLinearMap from h]
  norm_num [I_mul_I]

private theorem del_conj (z : ℂ) : del (fun w => conj w) z = 0 := by
  have h := conjCLE.toContinuousLinearMap.fderiv (x := z)
  unfold del
  rw [show fderiv ℝ (fun w => conj w) z = conjCLE.toContinuousLinearMap from h]
  simp [I_mul_I]

private theorem dbar_weight (z : ℂ) : dbar weight z = z := by
  change dbar (fun w => 1 + w * conj w) z = _
  unfold dbar
  rw [fderiv_const_add]
  change dbar (fun w => id w * conj w) z = _
  have hc : Differentiable ℝ (fun w : ℂ => conj w) := conjCLE.differentiable
  rw [dbar_mul differentiable_id hc, dbar_conj]
  simp [dbar, I_mul_I]

private theorem del_weight (z : ℂ) : del weight z = conj z := by
  change del (fun w => 1 + w * conj w) z = _
  unfold del
  rw [fderiv_const_add]
  change del (fun w => id w * conj w) z = _
  have hc : Differentiable ℝ (fun w : ℂ => conj w) := conjCLE.differentiable
  rw [del_mul differentiable_id hc, del_conj]
  norm_num [del, I_mul_I]

private theorem dbar_potential (z : ℂ) : dbar potential z = -z * potential z ^ 2 := by
  have h := dbar_mul (smooth_weight.differentiable (by simp))
    (smooth_potential.differentiable (by simp)) z
  rw [show (fun w => weight w * potential w) = (fun _ => 1) from
    funext fun w => mul_inv_cancel₀ (weight_ne w), dbar_weight] at h
  have hzero : dbar (fun _ => 1) z = 0 := by simp [dbar]
  rw [hzero] at h
  have hp : potential z * weight z = 1 := inv_mul_cancel₀ (weight_ne z)
  linear_combination -potential z * h - dbar potential z * hp

private theorem del_potential (z : ℂ) : del potential z = -conj z * potential z ^ 2 := by
  have h := del_mul (smooth_weight.differentiable (by simp))
    (smooth_potential.differentiable (by simp)) z
  rw [show (fun w => weight w * potential w) = (fun _ => 1) from
    funext fun w => mul_inv_cancel₀ (weight_ne w), del_weight] at h
  have hzero : del (fun _ => 1) z = 0 := by simp [del]
  rw [hzero] at h
  have hp : potential z * weight z = 1 := inv_mul_cancel₀ (weight_ne z)
  linear_combination -potential z * h - del potential z * hp

/-- If a horizontal derivative is the sum of an entire function and a term tending to zero,
and the function itself tends to zero, the entire summand vanishes. -/
private theorem entire_summand_zero {f h e : ℂ → ℂ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℂ h)
    (hf₀ : Tendsto f (cobounded ℂ) (𝓝 0)) (he₀ : Tendsto e (cobounded ℂ) (𝓝 0))
    (hder : ∀ z, fderiv ℝ f z 1 = h z + e z) : ∀ z, h z = 0 := by
  obtain ⟨F, hF⟩ := hh.isExactOn_univ
  have hF' (z : ℂ) := hF z (mem_univ z)
  have hFdiff : Differentiable ℂ F := fun z => (hF' z).differentiableAt
  let G := fun z => F z - f z
  have hshift (t : ℝ) : ∀ z, F (z + (t : ℂ)) - F z = 0 := by
    have hG : Tendsto (fun z => G (z + (t : ℂ)) - G z) (cobounded ℂ) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      let δ := ε / (|t| + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp
        (Metric.tendsto_nhds.mp he₀ δ hδ)
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) (R + |t|)] with z hz
      have hd (s : ℝ) :
          HasDerivAt (fun s : ℝ => G (z + ((s * t : ℝ) : ℂ)))
            (-(t : ℂ) * e (z + ((s * t : ℝ) : ℂ))) s := by
        have ha : HasDerivAt (fun s : ℝ => z + ((s * t : ℝ) : ℂ)) (t : ℂ) s := by
          simpa using
            (ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).mul_const t)).const_add z
        have hb₀ := (hF' (z + ((s * t : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ
        have hb := hb₀.comp_hasDerivAt s ha
        have hc := (hf _).hasFDerivAt.comp_hasDerivAt s ha
        have hreal : (t : ℂ) = t • (1 : ℂ) := by simp [Complex.real_smul]
        have hcf : (fderiv ℝ f (z + ((s * t : ℝ) : ℂ))) (t : ℂ) =
            (t : ℂ) * (h (z + ((s * t : ℝ) : ℂ)) + e (z + ((s * t : ℝ) : ℂ))) := by
          conv_lhs => rw [hreal, map_smul, hder, Complex.real_smul]
        convert hb.sub hc using 1 <;> try rfl
        simp only [ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hcf]
        ring
      have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
          ‖-(t : ℂ) * e (z + ((s * t : ℝ) : ℂ))‖ ≤ |t| * δ := by
        have hs' : ‖((s * t : ℝ) : ℂ)‖ ≤ |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (abs_nonneg t) hs.2.le
        have hsz : R ≤ ‖z + ((s * t : ℝ) : ℂ)‖ := by
          have htri := norm_add_le (z + ((s * t : ℝ) : ℂ)) (-((s * t : ℝ) : ℂ))
          rw [add_neg_cancel_right, norm_neg] at htri
          linarith
        have he := hR hsz
        rw [dist_zero_right] at he
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left he.le (abs_nonneg t)
      have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun s _ => (hd s).hasDerivWithinAt) hbound
      simp only [one_mul, zero_mul, Complex.ofReal_zero, add_zero] at hm
      rw [dist_zero_right]
      refine hm.trans_lt ?_
      calc
        |t| * δ < (|t| + 1) * δ := by nlinarith
        _ = ε := by dsimp [δ]; field_simp
    have hff := (hf₀.comp (tendsto_add_const_cobounded (t : ℂ))).sub hf₀
    have hlim : Tendsto (fun z => F (z + (t : ℂ)) - F z) (cobounded ℂ) (𝓝 0) := by
      convert hG.add hff using 1
      · ext z
        dsimp [G, Function.comp_def]
        ring
      · simp
    have hd := (hFdiff.comp (differentiable_id.add_const (t : ℂ))).sub hFdiff
    exact fun z => hd.apply_eq_of_tendsto_cocompact z (by rwa [← Metric.cobounded_eq_cocompact])
  intro z
  have hc : (fun t : ℝ => F (z + (t : ℂ))) = fun _ => F z :=
    funext fun t => sub_eq_zero.mp (hshift t z)
  have ha : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
    (show HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 from ofRealCLM.hasDerivAt).const_add z
  have hd := ((hF' (z + ((0 : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 ha
  have hd' : HasDerivAt (fun t : ℝ => F (z + (t : ℂ))) (h z) 0 := by
    simpa [Function.comp_def, smul_eq_mul] using hd
  rw [hc] at hd'
  simpa using hd'.deriv.symm

private theorem unweight_limit {f : ℂ → ℂ}
    (h : Tendsto (fun z : ℂ => (‖z‖ : ℂ) * f z) (cobounded ℂ) (𝓝 0)) :
    Tendsto f (cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp h)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  simpa [norm_mul, Complex.norm_real, abs_of_nonneg (norm_nonneg z)] using
    mul_le_mul_of_nonneg_right hz (norm_nonneg (f z))

private theorem norm_weight (z : ℂ) : ‖weight z‖ = 1 + ‖z‖ ^ 2 := by
  rw [weight_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem norm_potential_le (z : ℂ) : ‖potential z‖ ≤ 1 := by
  rw [potential, norm_inv, norm_weight, inv_le_one_iff₀]
  exact Or.inr (le_add_of_nonneg_right (sq_nonneg _))

private theorem holomorphic_conj_of_del {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (h : ∀ z, del f z = 0) : Differentiable ℂ (fun z => conj (f z)) := by
  apply holomorphic_of_dbar (conjCLE.differentiable.comp hf)
  intro z
  have hd := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv
  have hd' : fderiv ℝ (fun w => conj (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := hd
  calc
    dbar (fun w => conj (f w)) z = conj (del f z) := by
      simp only [dbar, del, hd', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        conjCLE_apply, map_mul, map_sub, map_div₀, map_one, map_ofNat, conj_I, neg_mul, sub_neg_eq_add]
    _ = 0 := by rw [h, map_zero]

/-- Dividing the increment of an entire function by its argument reduces sublinear
growth to Liouville's theorem. -/
private theorem constant_of_sublinear {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hlim : Tendsto (fun z => ‖F z‖ / ‖z‖) (cobounded ℂ) (𝓝 0)) :
    ∀ z, F z = F 0 := by
  have hdiff : Differentiable ℂ (dslope F 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) (c := 0)
      univ_mem).mpr hF.differentiableOn)
  have hinv : Tendsto (fun z : ℂ => (‖z‖)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have hconst : Tendsto (fun z : ℂ => ‖F 0‖ / ‖z‖) (cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul ‖F 0‖
  have hlim' : Tendsto (dslope F 0) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hlim.add hconst)
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    have hz' : z ≠ 0 := by
      intro he
      norm_num [he] at hz
    rw [dslope_of_ne _ hz', slope_def_field, sub_zero, norm_div, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
  intro z
  by_cases hz : z = 0
  · rw [hz]
  · have hzero : dslope F 0 z = 0 :=
      hdiff.apply_eq_of_tendsto_cocompact z (by rwa [← Metric.cobounded_eq_cocompact])
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_zero_iff] at hzero
    exact sub_eq_zero.mp (hzero.resolve_right hz)

private theorem uniqueness {f g : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h₁ : ∀ z, dbar f z = potential z * g z)
    (h₂ : ∀ z, del g z = -(potential z) * f z)
    (hl₁ : Tendsto (fun z : ℂ => (‖z‖ : ℂ) * f z) (cobounded ℂ) (𝓝 0))
    (hl₂ : Tendsto (fun z : ℂ => (‖z‖ : ℂ) * g z) (cobounded ℂ) (𝓝 0)) :
    f = 0 ∧ g = 0 := by
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have hqd := smooth_potential.differentiable (by simp)
  have hcd : Differentiable ℝ (fun z : ℂ => conj z) := conjCLE.differentiable
  have hp (z : ℂ) : (1 + z * conj z) * potential z = 1 := mul_inv_cancel₀ (weight_ne z)
  -- Applying ∂ to the first equation, as suggested by Piero D'Ancona on MathOverflow,
  -- gives an equation that factors as ∂̄(∂f + conj(z) · potential · f) = 0.
  let H := fun z => del f z + conj z * (potential z * f z)
  have hH : Differentiable ℂ H := by
    have hqf : Differentiable ℝ (fun z => potential z * f z) := hqd.mul hfd
    have hcqf : Differentiable ℝ (fun z => conj z * (potential z * f z)) := hcd.mul hqf
    have hd : Differentiable ℝ (del f) := (smooth_del hf).differentiable (by simp)
    apply holomorphic_of_dbar (f := H) (hd.add hcqf)
    intro z
    dsimp only [H]
    rw [dbar_add hd hcqf, commute hf,
      show dbar f = (fun z => potential z * g z) from funext h₁,
      del_mul hqd hgd, dbar_mul hcd hqf, dbar_mul hqd hfd,
      del_potential, dbar_potential, dbar_conj, h₁, h₂]
    linear_combination -(potential z * f z) * hp z
  let E := fun z => potential z * g z - conj z * (potential z * f z)
  have hf₀ := unweight_limit hl₁
  have hg₀ := unweight_limit hl₂
  have hE : Tendsto E (cobounded ℂ) (𝓝 0) := by
    have ha : Tendsto (fun z => potential z * g z) (cobounded ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hg₀)
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (norm_potential_le z) (norm_nonneg (g z))
    have hb : Tendsto (fun z => conj z * (potential z * f z)) (cobounded ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hl₁)
      simp only [norm_mul, norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z)]
      gcongr
      simpa using mul_le_mul_of_nonneg_right (norm_potential_le z) (norm_nonneg (f z))
    simpa [E] using ha.sub hb
  have hH₀ := entire_summand_zero hfd hH hf₀ hE fun z => by
    have he : fderiv ℝ f z 1 = del f z + dbar f z := by
      unfold del dbar
      ring
    rw [he, h₁]
    dsimp [H, E]
    ring
  let U := fun z => weight z * f z
  have hUd := smooth_weight.differentiable (by simp) |>.mul hfd
  have hUdel (z : ℂ) : del U z = 0 := by
    dsimp only [U]
    rw [del_mul (smooth_weight.differentiable (by simp)) hfd, del_weight]
    have he : weight z * potential z = 1 := hp z
    dsimp [H] at hH₀
    linear_combination weight z * hH₀ z - (conj z * f z) * he
  have hUbar := holomorphic_conj_of_del hUd hUdel
  have hUlim : Tendsto (fun z => ‖conj (U z)‖ / ‖z‖) (cobounded ℂ) (𝓝 0) := by
    have hlim := tendsto_zero_iff_norm_tendsto_zero.mp hl₁
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (by simpa using hlim.const_mul (2 : ℝ))
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    have hz' : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
    simp only [U, norm_conj, norm_mul, norm_weight]
    apply (div_le_iff₀ hz').2
    have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (norm_nonneg (f z))]
  have hUconst (z : ℂ) : U z = U 0 := by
    have hc := constant_of_sublinear hUbar hUlim z
    exact (starRingEnd ℂ).injective hc
  have hrel (z : ℂ) : g z = -z * f z := by
    have hc : dbar U z = 0 := by
      rw [show U = (fun _ => U 0) from funext hUconst]
      simp [dbar]
    dsimp only [U] at hc
    rw [dbar_mul (smooth_weight.differentiable (by simp)) hfd, dbar_weight, h₁,
      ← mul_assoc, show weight z * potential z = 1 from hp z, one_mul] at hc
    linear_combination hc
  have hfglim := hf₀.norm.add hl₂.norm
  have hnorm (z : ℂ) : ‖U 0‖ = ‖f z‖ + ‖(‖z‖ : ℂ) * g z‖ := by
    rw [← hUconst z]
    simp only [U, hrel, norm_mul, norm_neg, norm_weight, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    ring
  have hz : U 0 = 0 := by
    have hh : Tendsto (fun _ : ℂ => ‖U 0‖) (cobounded ℂ) (𝓝 0) := by
      simpa only [norm_zero, add_zero, ← hnorm] using hfglim
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hh)
  have hzero (z : ℂ) : f z = 0 :=
    (mul_eq_zero.mp ((hUconst z).trans hz)).resolve_left (weight_ne z)
  exact ⟨funext hzero, funext fun z => by simp [hrel, hzero]⟩

end OMA.Mo41933Proof

theorem OMA.solution : type_of% @OMA.S_mo_41933.main := by
  intro f g hf hg h₁ h₂ hl₁ hl₂ _ _
  apply OMA.Mo41933Proof.uniqueness hf hg _ _ hl₁ hl₂
  · simpa [OMA.Mo41933Proof.potential, OMA.Mo41933Proof.weight_eq] using h₁
  · simpa [OMA.Mo41933Proof.potential, OMA.Mo41933Proof.weight_eq] using h₂
