import OMAStatements.S_mo_402411

/-!
# Disproof of MathOverflow 402411 (Greedy packing of three regular polygons in a triangle)

We refute `OMA.S_mo_402411.main` at `m = 3` (equilateral triangles) inside the `30°-30°-120°`
isosceles triangle `T = convexHull ℝ {(-3, 0), (3, 0), (0, √3)}`:

1. Every equilateral triangle `R = regularPolygon 3 c r θ` lying in a closed strip of width `W`
   satisfies `(3 / 2) * r ≤ W`, because the three values `cos(α + 2π j / 3)` (`j = 0, 1, 2`) sum
   to `0`, have sum of squares `3 / 2`, and therefore have spread at least `3 / 2`.
2. Since `T` lies in `0 ≤ Im z ≤ √3`, every equilateral triangle in `T` has circumradius
   `r ≤ 2√3 / 3`, attained by the centered triangle `P 0` with vertices `(0, √3)`, `(-1, 0)`,
   `(1, 0)`.
3. Any equilateral triangle `R ⊆ T` whose interior is disjoint from `interior (P 0)` has connected
   convex interior avoiding `{Re z = 0}`, hence lies either in the right residual `30°-30°-120°`
   triangle `T_R` (width `1` along direction `(1/2, √3/2)`) or in the left residual `T_L` (width
   `1` along direction `(-1/2, √3/2)`). In either case `r ≤ 2 / 3`, attained by both `P 1 ⊆ T_R`
   and `P 2 ⊆ T_L`. Thus `P = ![P 0, P 1, P 2]` satisfies `IsGreedy 3 T P`, with squared-radius sum
   `(2√3 / 3)² + (2 / 3)² + (2 / 3)² = 20 / 9`.
4. Meanwhile, three congruent equilateral triangles `Q 0, Q 1, Q 2` of circumradius `√3 / 2`
   (one inverted in the center and two upright flanking it, tiling a trapezoid of height `3√3 / 4`
   inside `T`) satisfy `IsPacking 3 T Q` with squared-radius sum `3 * (√3 / 2)² = 9 / 4 > 20 / 9`.
5. Since `volume (regularPolygon 3 c r θ) = ENNReal.ofReal (r ^ 2) * volume unitTri` with
   `0 < volume unitTri < ⊤`, we obtain `∑ i, volume (P i) < ∑ i, volume (Q i)`.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace OMA.MO402411

open OMA.S_mo_402411

/-! ### 1. Elementary trigonometric values -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  have h : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma cos_sin_pi_div_two_add_two_pi_div_three :
    Real.cos (Real.pi / 2 + 2 * Real.pi / 3) = -(Real.sqrt 3 / 2) ∧
    Real.sin (Real.pi / 2 + 2 * Real.pi / 3) = -(1 / 2) := by
  constructor
  · rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, sin_two_pi_div_three]; ring
  · rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, cos_two_pi_div_three]; ring

private lemma cos_sin_pi_div_two_add_four_pi_div_three :
    Real.cos (Real.pi / 2 + 4 * Real.pi / 3) = Real.sqrt 3 / 2 ∧
    Real.sin (Real.pi / 2 + 4 * Real.pi / 3) = -(1 / 2) := by
  constructor
  · rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, sin_four_pi_div_three]; ring
  · rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, cos_four_pi_div_three]; ring

private lemma cos_sin_neg_pi_div_two_add_two_pi_div_three :
    Real.cos (-(Real.pi / 2) + 2 * Real.pi / 3) = Real.sqrt 3 / 2 ∧
    Real.sin (-(Real.pi / 2) + 2 * Real.pi / 3) = 1 / 2 := by
  have h : -(Real.pi / 2) + 2 * Real.pi / 3 = Real.pi / 6 := by ring
  rw [h, Real.cos_pi_div_six, Real.sin_pi_div_six]
  exact ⟨rfl, rfl⟩

private lemma cos_sin_neg_pi_div_two_add_four_pi_div_three :
    Real.cos (-(Real.pi / 2) + 4 * Real.pi / 3) = -(Real.sqrt 3 / 2) ∧
    Real.sin (-(Real.pi / 2) + 4 * Real.pi / 3) = 1 / 2 := by
  have h : -(Real.pi / 2) + 4 * Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
  rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  exact ⟨rfl, rfl⟩

private lemma cos_sin_pi_add_two_pi_div_three :
    Real.cos (Real.pi + 2 * Real.pi / 3) = 1 / 2 ∧
    Real.sin (Real.pi + 2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : Real.pi + 2 * Real.pi / 3 = 2 * Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi, cos_two_pi_div_three, sin_two_pi_div_three]
  constructor <;> ring

private lemma cos_sin_pi_add_four_pi_div_three :
    Real.cos (Real.pi + 4 * Real.pi / 3) = 1 / 2 ∧
    Real.sin (Real.pi + 4 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : Real.pi + 4 * Real.pi / 3 = Real.pi / 3 + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-! ### 2. Basic geometry and Lebesgue volume of equilateral triangles -/

private noncomputable def unitTri : Set ℂ :=
  regularPolygon 3 0 1 0

private noncomputable def regVertex (c : ℂ) (r angle : ℝ) (j : Fin 3) : ℂ :=
  c + (r : ℂ) * Complex.exp (((angle + 2 * Real.pi * (j.val : ℝ) / 3 : ℝ) : ℂ) * Complex.I)

private lemma regVertex_mem_regularPolygon (c : ℂ) (r angle : ℝ) (j : Fin 3) :
    regVertex c r angle j ∈ regularPolygon 3 c r angle :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

private noncomputable def affMap (c w : ℂ) : ℂ →ᵃ[ℝ] ℂ where
  toFun z := c + w * z
  linear := LinearMap.mulLeft ℝ w
  map_vadd' p v := by
    change c + w * (v + p) = w * v + (c + w * p)
    ring

private lemma regularPolygon_three_eq_image (c : ℂ) (r angle : ℝ) :
    regularPolygon 3 c r angle =
      (fun z : ℂ => c + ((r : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)) * z) '' unitTri := by
  let w : ℂ := (r : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)
  change regularPolygon 3 c r angle = (affMap c w) '' unitTri
  rw [unitTri, regularPolygon, regularPolygon, AffineMap.image_convexHull]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range, affMap, AffineMap.coe_mk]
  have hstep : ∀ j : Fin 3,
      c + w * (0 + ((1 : ℝ) : ℂ) *
        Complex.exp (((0 + 2 * Real.pi * (j.val : ℝ) / 3 : ℝ) : ℂ) * Complex.I)) =
      c + (r : ℂ) * Complex.exp (((angle + 2 * Real.pi * (j.val : ℝ) / 3 : ℝ) : ℂ) * Complex.I) := by
    intro j
    simp only [zero_add, Complex.ofReal_one, one_mul, w, mul_assoc]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, hstep j⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (hstep j).symm⟩

private lemma det_mulLeft_complex (w : ℂ) :
    LinearMap.det (LinearMap.mulLeft ℝ w) = w.re ^ 2 + w.im ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 0 0 =
      w.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 1 0 =
      w.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 0 1 =
      -w.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 1 1 =
      w.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [h00, h10, h01, h11]
  ring

private lemma volume_regularPolygon_three (c : ℂ) (r angle : ℝ) :
    volume (regularPolygon 3 c r angle) = ENNReal.ofReal (r ^ 2) * volume unitTri := by
  rw [regularPolygon_three_eq_image]
  let w : ℂ := (r : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)
  have himg : (fun z : ℂ => c + w * z) '' unitTri =
      (fun z : ℂ => (-c) + z) ⁻¹' ((LinearMap.mulLeft ℝ w) '' unitTri) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hwx⟩
      exact ⟨x, hx, by linear_combination hwx⟩
  rw [himg, MeasureTheory.measure_preimage_add volume (-c) _,
    MeasureTheory.Measure.addHaar_image_linearMap, det_mulLeft_complex]
  have hsq : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    have hre : w.re = r * Real.cos angle := by
      simp [w, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    have him : w.im = r * Real.sin angle := by
      simp [w, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hsc := Real.cos_sq_add_sin_sq angle
    nlinarith
  rw [hsq, abs_of_nonneg (sq_nonneg r)]

private lemma exp_two_pi_div_three :
    Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_two_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, sin_two_pi_div_three]

private lemma exp_four_pi_div_three :
    Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_four_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, sin_four_pi_div_three]

private lemma unitTri_verts :
    (1 : ℂ) ∈ unitTri ∧
    (⟨-(1 / 2), Real.sqrt 3 / 2⟩ : ℂ) ∈ unitTri ∧
    (⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ : ℂ) ∈ unitTri := by
  refine ⟨?_, ?_, ?_⟩
  · have h := regVertex_mem_regularPolygon 0 1 0 0
    simpa [unitTri, regVertex] using h
  · have h := regVertex_mem_regularPolygon 0 1 0 1
    have hv : regVertex 0 1 0 1 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
      simp only [regVertex, Fin.val_one, Nat.cast_one, zero_add, Complex.ofReal_one, one_mul,
        mul_one]
      exact exp_two_pi_div_three
    rwa [hv] at h
  · have h := regVertex_mem_regularPolygon 0 1 0 2
    have hv : regVertex 0 1 0 2 = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
      have harg : (0 + 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 : ℝ) = 4 * Real.pi / 3 := by
        simp only [Fin.val_two, Nat.cast_ofNat]
        ring
      simp only [regVertex, zero_add, Complex.ofReal_one, one_mul, harg]
      exact exp_four_pi_div_three
    rwa [hv] at h

private lemma convex_combo_three {S : Set ℂ} (hconv : Convex ℝ S)
    {v0 v1 v2 : ℂ} (h0 : v0 ∈ S) (h1 : v1 ∈ S) (h2 : v2 ∈ S)
    {w0 w1 w2 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hsum : w0 + w1 + w2 = 1) :
    w0 • v0 + w1 • v1 + w2 • v2 ∈ S := by
  by_cases h12 : w1 + w2 = 0
  · have hw10 : w1 = 0 := by linarith
    have hw20 : w2 = 0 := by linarith
    have hw01 : w0 = 1 := by linarith
    simp [hw01, hw10, hw20, h0]
  · have h12pos : 0 < w1 + w2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    have hmid : (w1 / (w1 + w2)) • v1 + (w2 / (w1 + w2)) • v2 ∈ S :=
      hconv h1 h2 (div_nonneg hw1 h12pos.le) (div_nonneg hw2 h12pos.le) (by
        rw [← add_div, div_self h12])
    have hcomb := hconv h0 hmid hw0 h12pos.le (by linarith)
    convert hcomb using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]

private lemma ball_subset_unitTri : Metric.ball (0 : ℂ) (1 / 3) ⊆ unitTri := by
  intro z hz
  have hnorm : ‖z‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hre : |z.re| < 1 / 3 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hnorm
  have him : |z.im| < 1 / 3 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hnorm
  have hre_lo : -(1 / 3) < z.re := (abs_lt.mp hre).1
  have hre_hi : z.re < 1 / 3 := (abs_lt.mp hre).2
  have him_lo : -(1 / 3) < z.im := (abs_lt.mp him).1
  have him_hi : z.im < 1 / 3 := (abs_lt.mp him).2
  have hsq3 : Real.sqrt 3 < 2 := by
    have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by norm_num
    linarith
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let w0 : ℝ := (1 + 2 * z.re) / 3
  let w1 : ℝ := (1 - z.re + Real.sqrt 3 * z.im) / 3
  let w2 : ℝ := (1 - z.re - Real.sqrt 3 * z.im) / 3
  have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith
  have hw1 : 0 ≤ w1 := by dsimp [w1]; nlinarith
  have hw2 : 0 ≤ w2 := by dsimp [w2]; nlinarith
  have hsum : w0 + w1 + w2 = 1 := by dsimp [w0, w1, w2]; ring
  rcases unitTri_verts with ⟨hv0, hv1, hv2⟩
  have hmem := convex_combo_three (convex_convexHull ℝ _) hv0 hv1 hv2 hw0 hw1 hw2 hsum
  have heq : w0 • (1 : ℂ) + w1 • (⟨-(1 / 2), Real.sqrt 3 / 2⟩ : ℂ) +
      w2 • (⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ : ℂ) = z := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, sub_zero, w0, w1, w2]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul, add_zero, w0, w1, w2]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
  rwa [heq] at hmem

private lemma unitTri_subset_closedBall : unitTri ⊆ Metric.closedBall (0 : ℂ) 1 := by
  refine convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
  rintro _ ⟨j, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, zero_add, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

private lemma volume_unitTri_pos : 0 < volume unitTri := by
  have hball : (0 : ℝ≥0∞) < volume (Metric.ball (0 : ℂ) (1 / 3)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  exact lt_of_lt_of_le hball (measure_mono ball_subset_unitTri)

private lemma volume_unitTri_ne_top : volume unitTri ≠ ⊤ := by
  have hcb : volume (Metric.closedBall (0 : ℂ) 1) < ⊤ :=
    MeasureTheory.measure_closedBall_lt_top
  exact ne_of_lt (lt_of_le_of_lt (measure_mono unitTri_subset_closedBall) hcb)

private lemma unitTri_subset_closure_interior : unitTri ⊆ closure (interior unitTri) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * (‖z‖ + 1) < ε := by
    refine ⟨min (1 / 2) (ε / (2 * (‖z‖ + 1))), ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (div_pos hε (by positivity))
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · have hle : min (1 / 2) (ε / (2 * (‖z‖ + 1))) ≤ ε / (2 * (‖z‖ + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < ‖z‖ + 1 := by positivity
      calc min (1 / 2) (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1)
          ≤ (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1) := mul_le_mul_of_nonneg_right hle hpos.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  refine ⟨(1 - t) • z, ?_, ?_⟩
  · have hball : Metric.ball ((1 - t) • z) (t / 3) ⊆ unitTri := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let u : ℂ := t⁻¹ • (y - (1 - t) • z)
      have hu_norm : ‖u‖ < 1 / 3 := by
        change ‖t⁻¹ • (y - (1 - t) • z)‖ < 1 / 3
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
        have hlt := mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
        calc t⁻¹ * ‖y - (1 - t) • z‖
            < t⁻¹ * (t / 3) := hlt
          _ = 1 / 3 := by field_simp [ht0.ne']
      have hu_mem : u ∈ unitTri := ball_subset_unitTri (by
        simpa [Metric.mem_ball, dist_zero_right] using hu_norm)
      have hcomb := convex_convexHull ℝ _ hz hu_mem (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      have heq : (1 - t) • z + t • u = y := by
        change (1 - t) • z + t • (t⁻¹ • (y - (1 - t) • z)) = y
        rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
        abel
      rwa [heq] at hcomb
    exact mem_interior.mpr ⟨Metric.ball ((1 - t) • z) (t / 3), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
  · rw [dist_eq_norm]
    have hsub : z - (1 - t) • z = t • z := by
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith [norm_nonneg z]

private lemma regularPolygon_three_subset_closure_interior (c : ℂ) {r : ℝ} (hr : 0 < r)
    (angle : ℝ) :
    regularPolygon 3 c r angle ⊆ closure (interior (regularPolygon 3 c r angle)) := by
  let w : ℂ := (r : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  let h : ℂ ≃ₜ ℂ :=
    { toFun := fun z => c + w * z
      invFun := fun z => w⁻¹ * (z - c)
      left_inv := fun z => by field_simp [hw]; ring
      right_inv := fun z => by field_simp [hw]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have himg : regularPolygon 3 c r angle = h '' unitTri := regularPolygon_three_eq_image c r angle
  rw [himg, ← Homeomorph.image_interior, ← Homeomorph.image_closure]
  exact Set.image_mono unitTri_subset_closure_interior

/-! ### 3. Universal strip-width bound for equilateral triangles -/

private lemma three_spread_ge (a b d : ℝ) (hsum : a + b + d = 0)
    (hsq : a ^ 2 + b ^ 2 + d ^ 2 = 3 / 2) :
    3 / 2 ≤ max a (max b d) - min a (min b d) := by
  set M := max a (max b d)
  set m := min a (min b d)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdM : d ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmd : m ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
  have hMm : 0 ≤ M - m := by linarith
  have hsq_bound : 9 / 4 ≤ (M - m) ^ 2 := by
    have hM_cases : M = a ∨ M = b ∨ M = d := by
      rcases max_choice a (max b d) with h1 | h1
      · exact Or.inl h1
      · rcases max_choice b d with h2 | h2
        · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr (h1.trans h2))
    have hm_cases : m = a ∨ m = b ∨ m = d := by
      rcases min_choice a (min b d) with h1 | h1
      · exact Or.inl h1
      · rcases min_choice b d with h2 | h2
        · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr (h1.trans h2))
    rcases hM_cases with hMa | hMb | hMd <;> rcases hm_cases with hma' | hmb' | hmd' <;>
      nlinarith
  nlinarith

private lemma radius_le_of_strip {c : ℂ} {r angle φ lo hi : ℝ} (hr : 0 < r)
    (hstrip : ∀ z ∈ regularPolygon 3 c r angle,
      lo ≤ Real.cos φ * z.re + Real.sin φ * z.im ∧
      Real.cos φ * z.re + Real.sin φ * z.im ≤ hi) :
    3 / 2 * r ≤ hi - lo := by
  let L : ℂ → ℝ := fun z => Real.cos φ * z.re + Real.sin φ * z.im
  have hL_vert : ∀ j : Fin 3,
      L (regVertex c r angle j) =
        L c + r * Real.cos (angle - φ + 2 * Real.pi * (j.val : ℝ) / 3) := by
    intro j
    set θ : ℝ := angle + 2 * Real.pi * (j.val : ℝ) / 3
    have hre : (regVertex c r angle j).re = c.re + r * Real.cos θ := by
      simp only [regVertex, θ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    have him : (regVertex c r angle j).im = c.im + r * Real.sin θ := by
      simp only [regVertex, θ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    dsimp [L]
    rw [hre, him]
    have hsub : angle - φ + 2 * Real.pi * (j.val : ℝ) / 3 = θ - φ := by dsimp [θ]; ring
    rw [hsub, Real.cos_sub]
    ring
  set α : ℝ := angle - φ
  set a : ℝ := Real.cos α
  set b : ℝ := Real.cos (α + 2 * Real.pi / 3)
  set d : ℝ := Real.cos (α + 4 * Real.pi / 3)
  have hb_exp : b = -(1 / 2) * Real.cos α - (Real.sqrt 3 / 2) * Real.sin α := by
    dsimp [b]
    rw [Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
    ring
  have hd_exp : d = -(1 / 2) * Real.cos α + (Real.sqrt 3 / 2) * Real.sin α := by
    dsimp [d]
    rw [Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three]
    ring
  have hsum : a + b + d = 0 := by
    dsimp [a]; rw [hb_exp, hd_exp]; ring
  have hsq : a ^ 2 + b ^ 2 + d ^ 2 = 3 / 2 := by
    dsimp [a]; rw [hb_exp, hd_exp]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsc := Real.cos_sq_add_sin_sq α
    nlinarith
  have hspread := three_spread_ge a b d hsum hsq
  have h0 := hstrip _ (regVertex_mem_regularPolygon c r angle 0)
  have h1 := hstrip _ (regVertex_mem_regularPolygon c r angle 1)
  have h2 := hstrip _ (regVertex_mem_regularPolygon c r angle 2)
  change lo ≤ L (regVertex c r angle 0) ∧ L (regVertex c r angle 0) ≤ hi at h0
  change lo ≤ L (regVertex c r angle 1) ∧ L (regVertex c r angle 1) ≤ hi at h1
  change lo ≤ L (regVertex c r angle 2) ∧ L (regVertex c r angle 2) ≤ hi at h2
  rw [hL_vert 0] at h0
  rw [hL_vert 1] at h1
  rw [hL_vert 2] at h2
  have ha0 : angle - φ + 2 * Real.pi * ((0 : Fin 3).val : ℝ) / 3 = α := by simp [α]
  have ha1 : angle - φ + 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 = α + 2 * Real.pi / 3 := by
    simp [α]
  have ha2 : angle - φ + 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 = α + 4 * Real.pi / 3 := by
    simp only [Fin.val_two, Nat.cast_ofNat, α]
    ring
  rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2
  change lo ≤ L c + r * a ∧ L c + r * a ≤ hi at h0
  change lo ≤ L c + r * b ∧ L c + r * b ≤ hi at h1
  change lo ≤ L c + r * d ∧ L c + r * d ≤ hi at h2
  have hM_le : L c + r * max a (max b d) ≤ hi := by
    rcases max_choice a (max b d) with h | h
    · rw [h]; exact h0.2
    · rw [h]
      rcases max_choice b d with h' | h'
      · rw [h']; exact h1.2
      · rw [h']; exact h2.2
  have hm_ge : lo ≤ L c + r * min a (min b d) := by
    rcases min_choice a (min b d) with h | h
    · rw [h]; exact h0.1
    · rw [h]
      rcases min_choice b d with h' | h'
      · rw [h']; exact h1.1
      · rw [h']; exact h2.1
  nlinarith

/-! ### 4. The 30°-30°-120° counterexample triangle and half-plane tools -/

private noncomputable def aVert : ℂ := (-3 : ℂ)
private noncomputable def bVert : ℂ := (3 : ℂ)
private noncomputable def cVert : ℂ := (Real.sqrt 3 : ℂ) * Complex.I

private noncomputable def triT : Set ℂ :=
  convexHull ℝ ({aVert, bVert, cVert} : Set ℂ)

private lemma convex_halfplane_le (α β γ : ℝ) :
    Convex ℝ {z : ℂ | α * z.re + β * z.im ≤ γ} := by
  intro x hx y hy s t hs ht hst
  change α * x.re + β * x.im ≤ γ at hx
  change α * y.re + β * y.im ≤ γ at hy
  change α * (s • x + t • y).re + β * (s • x + t • y).im ≤ γ
  have hre : (s • x + t • y).re = s * x.re + t * y.re := by
    simp [Complex.real_smul]
  have him : (s • x + t • y).im = s * x.im + t * y.im := by
    simp [Complex.real_smul]
  rw [hre, him]
  have h1 : s * (α * x.re + β * x.im) ≤ s * γ := mul_le_mul_of_nonneg_left hx hs
  have h2 : t * (α * y.re + β * y.im) ≤ t * γ := mul_le_mul_of_nonneg_left hy ht
  calc α * (s * x.re + t * y.re) + β * (s * x.im + t * y.im)
      = s * (α * x.re + β * x.im) + t * (α * y.re + β * y.im) := by ring
    _ ≤ s * γ + t * γ := add_le_add h1 h2
    _ = γ := by rw [← add_mul, hst, one_mul]

private lemma interior_subset_strict_halfplane {S : Set ℂ} (α β γ : ℝ)
    (hne : α ≠ 0 ∨ β ≠ 0) (hsub : S ⊆ {z : ℂ | α * z.re + β * z.im ≤ γ}) :
    ∀ z ∈ interior S, α * z.re + β * z.im < γ := by
  intro z hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hle : α * z.re + β * z.im ≤ γ := hsub (interior_subset hz)
  by_contra hnot
  have heq : α * z.re + β * z.im = γ := le_antisymm hle (not_lt.mp hnot)
  let v : ℂ := ⟨α, β⟩
  have hvpos : 0 < α ^ 2 + β ^ 2 := by
    rcases hne with h | h
    · positivity
    · positivity
  have hvnorm : 0 < ‖v‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : α = 0 := by simpa [v] using congr_arg Complex.re h0
    have h2 : β = 0 := by simpa [v] using congr_arg Complex.im h0
    rcases hne with h | h <;> exact h (by assumption)
  let t : ℝ := δ / (2 * ‖v‖)
  have ht : 0 < t := div_pos hδ (by positivity)
  have hmem : z + t • v ∈ interior S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    calc t * ‖v‖ = δ / 2 := by dsimp [t]; field_simp [hvnorm.ne']
      _ < δ := half_lt_self hδ
  have hbound : α * (z + t • v).re + β * (z + t • v).im ≤ γ := hsub (interior_subset hmem)
  have hcalc : α * (z + t • v).re + β * (z + t • v).im =
      (α * z.re + β * z.im) + t * (α ^ 2 + β ^ 2) := by
    simp [v, Complex.real_smul]
    ring
  nlinarith

private lemma disjoint_interior_of_halfplanes {S₁ S₂ : Set ℂ} (α β γ : ℝ)
    (hne : α ≠ 0 ∨ β ≠ 0)
    (h1 : S₁ ⊆ {z : ℂ | α * z.re + β * z.im ≤ γ})
    (h2 : S₂ ⊆ {z : ℂ | (-α) * z.re + (-β) * z.im ≤ -γ}) :
    Disjoint (interior S₁) (interior S₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hlt1 := interior_subset_strict_halfplane α β γ hne h1 z hz1
  have hne' : -α ≠ 0 ∨ -β ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (neg_ne_zero.mpr h)
    · exact Or.inr (neg_ne_zero.mpr h)
  have hlt2 := interior_subset_strict_halfplane (-α) (-β) (-γ) hne' h2 z hz2
  linarith

private lemma mem_triT_of_ineqs {z : ℂ}
    (h1 : 0 ≤ z.im) (h2 : z.re + Real.sqrt 3 * z.im ≤ 3)
    (h3 : -z.re + Real.sqrt 3 * z.im ≤ 3) :
    z ∈ triT := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let wa : ℝ := (3 - z.re - Real.sqrt 3 * z.im) / 6
  let wb : ℝ := (3 + z.re - Real.sqrt 3 * z.im) / 6
  let wc : ℝ := z.im / Real.sqrt 3
  have hwa : 0 ≤ wa := by dsimp [wa]; linarith
  have hwb : 0 ≤ wb := by dsimp [wb]; linarith
  have hwc : 0 ≤ wc := div_nonneg h1 hsq3_pos.le
  have hsum : wa + wb + wc = 1 := by
    dsimp [wa, wb, wc]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq3_pos.ne']
    nlinarith
  have ha : aVert ∈ triT := subset_convexHull ℝ _ (by simp)
  have hb : bVert ∈ triT := subset_convexHull ℝ _ (by simp)
  have hc : cVert ∈ triT := subset_convexHull ℝ _ (by simp)
  have hmem := convex_combo_three (convex_convexHull ℝ _) ha hb hc hwa hwb hwc hsum
  have heq : wa • aVert + wb • bVert + wc • cVert = z := by
    apply Complex.ext
    · simp [aVert, bVert, cVert, Complex.real_smul, wa, wb]
      ring
    · simp [aVert, bVert, cVert, Complex.real_smul, wc]
  rwa [heq] at hmem

private lemma triT_subset_ineqs :
    triT ⊆ {z : ℂ | 0 ≤ z.im ∧ z.re + Real.sqrt 3 * z.im ≤ 3 ∧ -z.re + Real.sqrt 3 * z.im ≤ 3} := by
  have h1 : triT ⊆ {z : ℂ | 0 * z.re + (-1) * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le 0 (-1) 0)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp [aVert, bVert, cVert, Real.sqrt_nonneg]
  have h2 : triT ⊆ {z : ℂ | 1 * z.re + Real.sqrt 3 * z.im ≤ 3} := by
    refine convexHull_min ?_ (convex_halfplane_le 1 (Real.sqrt 3) 3)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · simp [aVert]
    · simp [bVert]
    · simp [cVert, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : triT ⊆ {z : ℂ | (-1) * z.re + Real.sqrt 3 * z.im ≤ 3} := by
    refine convexHull_min ?_ (convex_halfplane_le (-1) (Real.sqrt 3) 3)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · simp [aVert]
    · simp [bVert]
    · simp [cVert, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  intro z hz
  have hz1 : 0 * z.re + (-1) * z.im ≤ 0 := h1 hz
  have hz2 : 1 * z.re + Real.sqrt 3 * z.im ≤ 3 := h2 hz
  have hz3 : (-1) * z.re + Real.sqrt 3 * z.im ≤ 3 := h3 hz
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma interior_triT_nonempty : (interior triT).Nonempty := by
  let U : Set ℂ :=
    {z : ℂ | 0 < z.im ∧ z.re + Real.sqrt 3 * z.im < 3 ∧ -z.re + Real.sqrt 3 * z.im < 3}
  have hopen : IsOpen U := by
    have h1 : IsOpen {z : ℂ | (0 : ℝ) < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h2 : IsOpen {z : ℂ | z.re + Real.sqrt 3 * z.im < 3} :=
      isOpen_lt (Complex.continuous_re.add (continuous_const.mul Complex.continuous_im))
        continuous_const
    have h3 : IsOpen {z : ℂ | -z.re + Real.sqrt 3 * z.im < 3} :=
      isOpen_lt (Complex.continuous_re.neg.add (continuous_const.mul Complex.continuous_im))
        continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : U ⊆ triT := fun z ⟨h1, h2, h3⟩ => mem_triT_of_ineqs h1.le h2.le h3.le
  refine ⟨⟨0, Real.sqrt 3 / 2⟩, interior_maximal hsub hopen ?_⟩
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩ <;> simp <;> nlinarith

/-! ### 5. Explicit greedy packing `P` and strictly larger packing `Q` -/

private noncomputable def P0 : Set ℂ :=
  regularPolygon 3 (⟨0, Real.sqrt 3 / 3⟩ : ℂ) (2 * Real.sqrt 3 / 3) (Real.pi / 2)

private noncomputable def P1 : Set ℂ :=
  regularPolygon 3 (⟨4 / 3, Real.sqrt 3 / 3⟩ : ℂ) (2 / 3) 0

private noncomputable def P2 : Set ℂ :=
  regularPolygon 3 (⟨-(4 / 3), Real.sqrt 3 / 3⟩ : ℂ) (2 / 3) Real.pi

private noncomputable def greedyP : Fin 3 → Set ℂ := ![P0, P1, P2]

private noncomputable def Q0 : Set ℂ :=
  regularPolygon 3 (⟨0, Real.sqrt 3 / 2⟩ : ℂ) (Real.sqrt 3 / 2) (-(Real.pi / 2))

private noncomputable def Q1 : Set ℂ :=
  regularPolygon 3 (⟨3 / 4, Real.sqrt 3 / 4⟩ : ℂ) (Real.sqrt 3 / 2) (Real.pi / 2)

private noncomputable def Q2 : Set ℂ :=
  regularPolygon 3 (⟨-(3 / 4), Real.sqrt 3 / 4⟩ : ℂ) (Real.sqrt 3 / 2) (Real.pi / 2)

private noncomputable def betterQ : Fin 3 → Set ℂ := ![Q0, Q1, Q2]

private lemma regVertex_re (c : ℂ) (r angle : ℝ) (j : Fin 3) :
    (regVertex c r angle j).re =
      c.re + r * Real.cos (angle + 2 * Real.pi * (j.val : ℝ) / 3) := by
  simp only [regVertex, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

private lemma regVertex_im (c : ℂ) (r angle : ℝ) (j : Fin 3) :
    (regVertex c r angle j).im =
      c.im + r * Real.sin (angle + 2 * Real.pi * (j.val : ℝ) / 3) := by
  simp only [regVertex, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

private lemma P0_vert (j : Fin 3) :
    regVertex ⟨0, Real.sqrt 3 / 3⟩ (2 * Real.sqrt 3 / 3) (Real.pi / 2) j =
      match j with
      | ⟨0, _⟩ => ⟨0, Real.sqrt 3⟩
      | ⟨1, _⟩ => ⟨-1, 0⟩
      | ⟨2, _⟩ => ⟨1, 0⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · apply Complex.ext
    · rw [regVertex_re]; simp [Real.cos_pi_div_two]
    · rw [regVertex_im]; simp [Real.sin_pi_div_two]; ring
  · have hcs := cos_sin_pi_div_two_add_two_pi_div_three
    have ha : Real.pi / 2 + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 =
        Real.pi / 2 + 2 * Real.pi / 3 := by simp
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · have hcs := cos_sin_pi_div_two_add_four_pi_div_three
    have ha : Real.pi / 2 + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 =
        Real.pi / 2 + 4 * Real.pi / 3 := by push_cast; ring
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · omega

private lemma P1_vert (j : Fin 3) :
    regVertex ⟨4 / 3, Real.sqrt 3 / 3⟩ (2 / 3) 0 j =
      match j with
      | ⟨0, _⟩ => ⟨2, Real.sqrt 3 / 3⟩
      | ⟨1, _⟩ => ⟨1, 2 * Real.sqrt 3 / 3⟩
      | ⟨2, _⟩ => ⟨1, 0⟩ := by
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · apply Complex.ext
    · rw [regVertex_re]; simp; ring
    · rw [regVertex_im]; simp
  · have ha : (0 : ℝ) + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = 2 * Real.pi / 3 := by simp
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, cos_two_pi_div_three]; ring
    · rw [regVertex_im]; dsimp only; rw [ha, sin_two_pi_div_three]; ring
  · have ha : (0 : ℝ) + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = 4 * Real.pi / 3 := by
      push_cast; ring
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, cos_four_pi_div_three]; ring
    · rw [regVertex_im]; dsimp only; rw [ha, sin_four_pi_div_three]; ring
  · omega

private lemma P2_vert (j : Fin 3) :
    regVertex ⟨-(4 / 3), Real.sqrt 3 / 3⟩ (2 / 3) Real.pi j =
      match j with
      | ⟨0, _⟩ => ⟨-2, Real.sqrt 3 / 3⟩
      | ⟨1, _⟩ => ⟨-1, 0⟩
      | ⟨2, _⟩ => ⟨-1, 2 * Real.sqrt 3 / 3⟩ := by
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · apply Complex.ext
    · rw [regVertex_re]; simp [Real.cos_pi]; ring
    · rw [regVertex_im]; simp [Real.sin_pi]
  · have hcs := cos_sin_pi_add_two_pi_div_three
    have ha : Real.pi + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 =
        Real.pi + 2 * Real.pi / 3 := by simp
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; ring
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; ring
  · have hcs := cos_sin_pi_add_four_pi_div_three
    have ha : Real.pi + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 =
        Real.pi + 4 * Real.pi / 3 := by push_cast; ring
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; ring
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; ring
  · omega

private lemma Q0_vert (j : Fin 3) :
    regVertex ⟨0, Real.sqrt 3 / 2⟩ (Real.sqrt 3 / 2) (-(Real.pi / 2)) j =
      match j with
      | ⟨0, _⟩ => ⟨0, 0⟩
      | ⟨1, _⟩ => ⟨3 / 4, 3 * Real.sqrt 3 / 4⟩
      | ⟨2, _⟩ => ⟨-(3 / 4), 3 * Real.sqrt 3 / 4⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · apply Complex.ext
    · rw [regVertex_re]; simp [Real.cos_neg, Real.cos_pi_div_two]
    · rw [regVertex_im]; simp [Real.sin_neg, Real.sin_pi_div_two]
  · have hcs := cos_sin_neg_pi_div_two_add_two_pi_div_three
    have ha : -(Real.pi / 2) + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 =
        -(Real.pi / 2) + 2 * Real.pi / 3 := by simp
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · have hcs := cos_sin_neg_pi_div_two_add_four_pi_div_three
    have ha : -(Real.pi / 2) + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 =
        -(Real.pi / 2) + 4 * Real.pi / 3 := by push_cast; ring
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · omega

private lemma Q1_vert (j : Fin 3) :
    regVertex ⟨3 / 4, Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j =
      match j with
      | ⟨0, _⟩ => ⟨3 / 4, 3 * Real.sqrt 3 / 4⟩
      | ⟨1, _⟩ => ⟨0, 0⟩
      | ⟨2, _⟩ => ⟨3 / 2, 0⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · apply Complex.ext
    · rw [regVertex_re]; simp [Real.cos_pi_div_two]
    · rw [regVertex_im]; simp [Real.sin_pi_div_two]; ring
  · have hcs := cos_sin_pi_div_two_add_two_pi_div_three
    have ha : Real.pi / 2 + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 =
        Real.pi / 2 + 2 * Real.pi / 3 := by simp
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · have hcs := cos_sin_pi_div_two_add_four_pi_div_three
    have ha : Real.pi / 2 + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 =
        Real.pi / 2 + 4 * Real.pi / 3 := by push_cast; ring
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · omega

private lemma Q2_vert (j : Fin 3) :
    regVertex ⟨-(3 / 4), Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j =
      match j with
      | ⟨0, _⟩ => ⟨-(3 / 4), 3 * Real.sqrt 3 / 4⟩
      | ⟨1, _⟩ => ⟨-(3 / 2), 0⟩
      | ⟨2, _⟩ => ⟨0, 0⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · apply Complex.ext
    · rw [regVertex_re]; simp [Real.cos_pi_div_two]
    · rw [regVertex_im]; simp [Real.sin_pi_div_two]; ring
  · have hcs := cos_sin_pi_div_two_add_two_pi_div_three
    have ha : Real.pi / 2 + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 =
        Real.pi / 2 + 2 * Real.pi / 3 := by simp
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · have hcs := cos_sin_pi_div_two_add_four_pi_div_three
    have ha : Real.pi / 2 + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 =
        Real.pi / 2 + 4 * Real.pi / 3 := by push_cast; ring
    apply Complex.ext
    · rw [regVertex_re]; dsimp only; rw [ha, hcs.1]; nlinarith
    · rw [regVertex_im]; dsimp only; rw [ha, hcs.2]; nlinarith
  · omega

private lemma mem_interior_P0_of_strict {z : ℂ}
    (h1 : 0 < z.im) (h2 : Real.sqrt 3 * z.re + z.im < Real.sqrt 3)
    (h3 : -Real.sqrt 3 * z.re + z.im < Real.sqrt 3) :
    z ∈ interior P0 := by
  let U : Set ℂ :=
    {w : ℂ | 0 < w.im ∧ Real.sqrt 3 * w.re + w.im < Real.sqrt 3 ∧
      -Real.sqrt 3 * w.re + w.im < Real.sqrt 3}
  have hopen : IsOpen U := by
    have ha : IsOpen {w : ℂ | (0 : ℝ) < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hb : IsOpen {w : ℂ | Real.sqrt 3 * w.re + w.im < Real.sqrt 3} :=
      isOpen_lt ((continuous_const.mul Complex.continuous_re).add Complex.continuous_im)
        continuous_const
    have hc : IsOpen {w : ℂ | -Real.sqrt 3 * w.re + w.im < Real.sqrt 3} :=
      isOpen_lt ((continuous_const.mul Complex.continuous_re).add Complex.continuous_im)
        continuous_const
    exact ha.inter (hb.inter hc)
  have hsub : U ⊆ P0 := by
    intro w ⟨hw1, hw2, hw3⟩
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    let c0 : ℝ := w.im / Real.sqrt 3
    let c1 : ℝ := (Real.sqrt 3 - Real.sqrt 3 * w.re - w.im) / (2 * Real.sqrt 3)
    let c2 : ℝ := (Real.sqrt 3 + Real.sqrt 3 * w.re - w.im) / (2 * Real.sqrt 3)
    have hc0 : 0 ≤ c0 := div_nonneg hw1.le hsq3_pos.le
    have hc1 : 0 ≤ c1 := div_nonneg (by linarith) (by positivity)
    have hc2 : 0 ≤ c2 := div_nonneg (by linarith) (by positivity)
    have hsum : c0 + c1 + c2 = 1 := by
      dsimp [c0, c1, c2]; field_simp [hsq3_pos.ne']; ring
    have hv0 : (⟨0, Real.sqrt 3⟩ : ℂ) ∈ P0 := by
      have h := regVertex_mem_regularPolygon ⟨0, Real.sqrt 3 / 3⟩
        (2 * Real.sqrt 3 / 3) (Real.pi / 2) 0
      rwa [P0_vert 0] at h
    have hv1 : (⟨-1, 0⟩ : ℂ) ∈ P0 := by
      have h := regVertex_mem_regularPolygon ⟨0, Real.sqrt 3 / 3⟩
        (2 * Real.sqrt 3 / 3) (Real.pi / 2) 1
      rwa [P0_vert 1] at h
    have hv2 : (⟨1, 0⟩ : ℂ) ∈ P0 := by
      have h := regVertex_mem_regularPolygon ⟨0, Real.sqrt 3 / 3⟩
        (2 * Real.sqrt 3 / 3) (Real.pi / 2) 2
      rwa [P0_vert 2] at h
    have hmem := convex_combo_three (convex_convexHull ℝ _) hv0 hv1 hv2 hc0 hc1 hc2 hsum
    have heq : c0 • (⟨0, Real.sqrt 3⟩ : ℂ) + c1 • (⟨-1, 0⟩ : ℂ) + c2 • (⟨1, 0⟩ : ℂ) = w := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, c0, c1, c2]
        field_simp [hsq3_pos.ne']
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero, c0, c1, c2]
        field_simp [hsq3_pos.ne']
    rwa [heq] at hmem
  exact interior_maximal hsub hopen ⟨h1, h2, h3⟩

private lemma greedyP_isPacking : IsPacking 3 triT greedyP := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hP0_sub : P0 ⊆ triT := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨0, Real.sqrt 3 / 3⟩ (2 * Real.sqrt 3 / 3) (Real.pi / 2) j ∈ triT
    rw [P0_vert j]
    fin_cases j <;> apply mem_triT_of_ineqs <;> simp <;> nlinarith
  have hP1_sub : P1 ⊆ triT := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨4 / 3, Real.sqrt 3 / 3⟩ (2 / 3) 0 j ∈ triT
    rw [P1_vert j]
    fin_cases j <;> apply mem_triT_of_ineqs <;> simp <;> nlinarith
  have hP2_sub : P2 ⊆ triT := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨-(4 / 3), Real.sqrt 3 / 3⟩ (2 / 3) Real.pi j ∈ triT
    rw [P2_vert j]
    fin_cases j <;> apply mem_triT_of_ineqs <;> simp <;> nlinarith
  have hP0_R : P0 ⊆ {z : ℂ | Real.sqrt 3 * z.re + 1 * z.im ≤ Real.sqrt 3} := by
    refine convexHull_min ?_ (convex_halfplane_le (Real.sqrt 3) 1 (Real.sqrt 3))
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨0, Real.sqrt 3 / 3⟩ (2 * Real.sqrt 3 / 3) (Real.pi / 2) j ∈ _
    rw [P0_vert j]
    fin_cases j <;> simp
  have hP0_L : P0 ⊆ {z : ℂ | (-Real.sqrt 3) * z.re + 1 * z.im ≤ Real.sqrt 3} := by
    refine convexHull_min ?_ (convex_halfplane_le (-Real.sqrt 3) 1 (Real.sqrt 3))
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨0, Real.sqrt 3 / 3⟩ (2 * Real.sqrt 3 / 3) (Real.pi / 2) j ∈ _
    rw [P0_vert j]
    fin_cases j <;> simp
  have hP1_R : P1 ⊆ {z : ℂ | (-Real.sqrt 3) * z.re + (-1) * z.im ≤ -Real.sqrt 3} := by
    refine convexHull_min ?_ (convex_halfplane_le (-Real.sqrt 3) (-1) (-Real.sqrt 3))
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨4 / 3, Real.sqrt 3 / 3⟩ (2 / 3) 0 j ∈ _
    rw [P1_vert j]
    fin_cases j <;> simp <;> nlinarith
  have hP2_L : P2 ⊆ {z : ℂ | Real.sqrt 3 * z.re + (-1) * z.im ≤ -Real.sqrt 3} := by
    refine convexHull_min ?_ (convex_halfplane_le (Real.sqrt 3) (-1) (-Real.sqrt 3))
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨-(4 / 3), Real.sqrt 3 / 3⟩ (2 / 3) Real.pi j ∈ _
    rw [P2_vert j]
    fin_cases j <;> simp <;> nlinarith
  have hP1_x : P1 ⊆ {z : ℂ | (-1) * z.re + 0 * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le (-1) 0 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨4 / 3, Real.sqrt 3 / 3⟩ (2 / 3) 0 j ∈ _
    rw [P1_vert j]
    fin_cases j <;> simp
  have hP2_x : P2 ⊆ {z : ℂ | 1 * z.re + 0 * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le 1 0 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨-(4 / 3), Real.sqrt 3 / 3⟩ (2 / 3) Real.pi j ∈ _
    rw [P2_vert j]
    fin_cases j <;> simp
  have hdisj01 : Disjoint (interior P0) (interior P1) :=
    disjoint_interior_of_halfplanes (Real.sqrt 3) 1 (Real.sqrt 3) (Or.inr one_ne_zero) hP0_R hP1_R
  have hdisj02 : Disjoint (interior P0) (interior P2) :=
    disjoint_interior_of_halfplanes (-Real.sqrt 3) 1 (Real.sqrt 3) (Or.inr one_ne_zero) hP0_L (by
      simpa [neg_neg] using hP2_L)
  have hdisj12 : Disjoint (interior P1) (interior P2) :=
    disjoint_interior_of_halfplanes (-1) 0 0 (Or.inl (by norm_num)) hP1_x (by
      simpa using hP2_x)
  intro i
  fin_cases i
  · refine ⟨⟨⟨0, Real.sqrt 3 / 3⟩, 2 * Real.sqrt 3 / 3, Real.pi / 2, by positivity, rfl⟩,
      hP0_sub, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj
  · refine ⟨⟨⟨4 / 3, Real.sqrt 3 / 3⟩, 2 / 3, 0, by norm_num, rfl⟩, hP1_sub, ?_⟩
    intro j hj
    fin_cases j
    · exact hdisj01
    · simp at hj
    · simp at hj
  · refine ⟨⟨⟨-(4 / 3), Real.sqrt 3 / 3⟩, 2 / 3, Real.pi, by norm_num, rfl⟩, hP2_sub, ?_⟩
    intro j hj
    fin_cases j
    · exact hdisj02
    · exact hdisj12
    · simp at hj

private lemma radius_le_P0_of_subset_triT {c : ℂ} {r angle : ℝ} (hr : 0 < r)
    (hsub : regularPolygon 3 c r angle ⊆ triT) :
    r ≤ 2 * Real.sqrt 3 / 3 := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hstrip : ∀ z ∈ regularPolygon 3 c r angle,
      0 ≤ Real.cos (Real.pi / 2) * z.re + Real.sin (Real.pi / 2) * z.im ∧
      Real.cos (Real.pi / 2) * z.re + Real.sin (Real.pi / 2) * z.im ≤ Real.sqrt 3 := by
    intro z hz
    rcases triT_subset_ineqs (hsub hz) with ⟨h1, h2, h3'⟩
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    constructor <;> nlinarith
  have hbd := radius_le_of_strip hr hstrip
  linarith

private lemma radius_le_P1_of_disjoint_P0 {c : ℂ} {r angle : ℝ} (hr : 0 < r)
    (hsub : regularPolygon 3 c r angle ⊆ triT)
    (hdisj : Disjoint (interior P0) (interior (regularPolygon 3 c r angle))) :
    r ≤ 2 / 3 := by
  set R := regularPolygon 3 c r angle
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hint_T : ∀ z ∈ interior R,
      0 < z.im ∧ z.re + Real.sqrt 3 * z.im < 3 ∧ -z.re + Real.sqrt 3 * z.im < 3 := by
    intro z hz
    have hzT : z ∈ interior triT := interior_mono hsub hz
    have h1 := interior_subset_strict_halfplane 0 (-1) 0 (Or.inr (by norm_num))
      (fun w hw => by have := (triT_subset_ineqs hw).1; change 0 * w.re + (-1) * w.im ≤ 0; linarith)
      z hzT
    have h2 := interior_subset_strict_halfplane 1 (Real.sqrt 3) 3 (Or.inl one_ne_zero)
      (fun w hw => by
        have := (triT_subset_ineqs hw).2.1; change 1 * w.re + Real.sqrt 3 * w.im ≤ 3; linarith)
      z hzT
    have h3' := interior_subset_strict_halfplane (-1) (Real.sqrt 3) 3 (Or.inl (by norm_num))
      (fun w hw => by
        have := (triT_subset_ineqs hw).2.2; change (-1) * w.re + Real.sqrt 3 * w.im ≤ 3; linarith)
      z hzT
    exact ⟨by linarith, by linarith, by linarith⟩
  have hre_ne : ∀ z ∈ interior R, z.re ≠ 0 := by
    intro z hz h0
    rcases hint_T z hz with ⟨h1, h2, _⟩
    have him_lt : z.im < Real.sqrt 3 := by nlinarith
    have hzP0 : z ∈ interior P0 := mem_interior_P0_of_strict h1
      (by rw [h0, mul_zero, zero_add]; exact him_lt)
      (by rw [h0, mul_zero, zero_add]; exact him_lt)
    exact Set.disjoint_left.mp hdisj hzP0 hz
  have hconv_int : Convex ℝ (interior R) := (convex_convexHull ℝ _).interior
  have hsign : (∀ z ∈ interior R, 0 < z.re) ∨ (∀ z ∈ interior R, z.re < 0) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨z1, hz1, h1le⟩, ⟨z2, hz2, h2ge⟩⟩
    have h1lt : z1.re < 0 := lt_of_le_of_ne h1le (hre_ne z1 hz1)
    have h2gt : 0 < z2.re := lt_of_le_of_ne h2ge (hre_ne z2 hz2).symm
    let t : ℝ := z2.re / (z2.re - z1.re)
    have hden : 0 < z2.re - z1.re := by linarith
    have ht0 : 0 ≤ t := div_nonneg h2gt.le hden.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]
      rw [sub_nonneg, div_le_one hden]
      linarith
    have hmid : t • z1 + (1 - t) • z2 ∈ interior R :=
      hconv_int hz1 hz2 ht0 ht1 (by ring)
    have hmid_re : (t • z1 + (1 - t) • z2).re = 0 := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, t]
      field_simp [hden.ne']
      ring
    exact hre_ne _ hmid hmid_re
  have hcl : R ⊆ closure (interior R) := regularPolygon_three_subset_closure_interior c hr angle
  rcases hsign with hpos | hneg
  · have hint_strip : interior R ⊆
        {z : ℂ | 1 / 2 ≤ Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im ∧
                 Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im ≤ 3 / 2} := by
      intro z hz
      rcases hint_T z hz with ⟨h1, h2, h3'⟩
      have hzr : 0 < z.re := hpos z hz
      have hnotP0 : z ∉ interior P0 := fun h => Set.disjoint_left.mp hdisj h hz
      have hneg_lt : -Real.sqrt 3 * z.re + z.im < Real.sqrt 3 := by nlinarith
      have hge : Real.sqrt 3 ≤ Real.sqrt 3 * z.re + z.im := by
        by_contra hlt
        exact hnotP0 (mem_interior_P0_of_strict h1 (not_le.mp hlt) hneg_lt)
      rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
      constructor <;> nlinarith
    have hclosed : IsClosed
        {z : ℂ | 1 / 2 ≤ Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im ∧
                 Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im ≤ 3 / 2} := by
      have hcont : Continuous fun z : ℂ =>
          Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im :=
        (continuous_const.mul Complex.continuous_re).add
          (continuous_const.mul Complex.continuous_im)
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hstrip : ∀ z ∈ R,
        1 / 2 ≤ Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im ∧
        Real.cos (Real.pi / 3) * z.re + Real.sin (Real.pi / 3) * z.im ≤ 3 / 2 :=
      fun z hz => closure_minimal hint_strip hclosed (hcl hz)
    have hbd := radius_le_of_strip hr hstrip
    linarith
  · have hint_strip : interior R ⊆
        {z : ℂ | 1 / 2 ≤ Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im ∧
                 Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im ≤ 3 / 2} := by
      intro z hz
      rcases hint_T z hz with ⟨h1, h2, h3'⟩
      have hzr : z.re < 0 := hneg z hz
      have hnotP0 : z ∉ interior P0 := fun h => Set.disjoint_left.mp hdisj h hz
      have hpos_lt : Real.sqrt 3 * z.re + z.im < Real.sqrt 3 := by nlinarith
      have hge : Real.sqrt 3 ≤ -Real.sqrt 3 * z.re + z.im := by
        by_contra hlt
        exact hnotP0 (mem_interior_P0_of_strict h1 hpos_lt (not_le.mp hlt))
      rw [cos_two_pi_div_three, sin_two_pi_div_three]
      constructor <;> nlinarith
    have hclosed : IsClosed
        {z : ℂ | 1 / 2 ≤ Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im ∧
                 Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im ≤ 3 / 2} := by
      have hcont : Continuous fun z : ℂ =>
          Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im :=
        (continuous_const.mul Complex.continuous_re).add
          (continuous_const.mul Complex.continuous_im)
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hstrip : ∀ z ∈ R,
        1 / 2 ≤ Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im ∧
        Real.cos (2 * Real.pi / 3) * z.re + Real.sin (2 * Real.pi / 3) * z.im ≤ 3 / 2 :=
      fun z hz => closure_minimal hint_strip hclosed (hcl hz)
    have hbd := radius_le_of_strip hr hstrip
    linarith

private lemma greedyP_isGreedy : IsGreedy 3 triT greedyP := by
  refine ⟨greedyP_isPacking, ?_⟩
  intro i R hR hfits
  rcases hR with ⟨c, r, angle, hr, rfl⟩
  fin_cases i
  · change volume (regularPolygon 3 c r angle) ≤ volume P0
    dsimp only [P0]
    rw [volume_regularPolygon_three, volume_regularPolygon_three]
    have hrle := radius_le_P0_of_subset_triT hr hfits.1
    gcongr
  · change volume (regularPolygon 3 c r angle) ≤ volume P1
    dsimp only [P1]
    rw [volume_regularPolygon_three, volume_regularPolygon_three]
    have hdisj : Disjoint (interior P0) (interior (regularPolygon 3 c r angle)) :=
      hfits.2 0 (by decide)
    have hrle := radius_le_P1_of_disjoint_P0 hr hfits.1 hdisj
    gcongr
  · change volume (regularPolygon 3 c r angle) ≤ volume P2
    dsimp only [P2]
    rw [volume_regularPolygon_three, volume_regularPolygon_three]
    have hdisj : Disjoint (interior P0) (interior (regularPolygon 3 c r angle)) :=
      hfits.2 0 (by decide)
    have hrle := radius_le_P1_of_disjoint_P0 hr hfits.1 hdisj
    gcongr

private lemma betterQ_isPacking : IsPacking 3 triT betterQ := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hQ0_sub : Q0 ⊆ triT := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨0, Real.sqrt 3 / 2⟩ (Real.sqrt 3 / 2) (-(Real.pi / 2)) j ∈ triT
    rw [Q0_vert j]
    fin_cases j <;> apply mem_triT_of_ineqs <;> simp <;> nlinarith
  have hQ1_sub : Q1 ⊆ triT := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨3 / 4, Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j ∈ triT
    rw [Q1_vert j]
    fin_cases j <;> apply mem_triT_of_ineqs <;> simp <;> nlinarith
  have hQ2_sub : Q2 ⊆ triT := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨-(3 / 4), Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j ∈ triT
    rw [Q2_vert j]
    fin_cases j <;> apply mem_triT_of_ineqs <;> simp <;> nlinarith
  have hQ0_R : Q0 ⊆ {z : ℂ | Real.sqrt 3 * z.re + (-1) * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le (Real.sqrt 3) (-1) 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨0, Real.sqrt 3 / 2⟩ (Real.sqrt 3 / 2) (-(Real.pi / 2)) j ∈ _
    rw [Q0_vert j]
    fin_cases j <;> simp <;> nlinarith
  have hQ0_L : Q0 ⊆ {z : ℂ | (-Real.sqrt 3) * z.re + (-1) * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le (-Real.sqrt 3) (-1) 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨0, Real.sqrt 3 / 2⟩ (Real.sqrt 3 / 2) (-(Real.pi / 2)) j ∈ _
    rw [Q0_vert j]
    fin_cases j <;> simp <;> nlinarith
  have hQ1_R : Q1 ⊆ {z : ℂ | (-Real.sqrt 3) * z.re + 1 * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le (-Real.sqrt 3) 1 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨3 / 4, Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j ∈ _
    rw [Q1_vert j]
    fin_cases j <;> simp <;> nlinarith
  have hQ2_L : Q2 ⊆ {z : ℂ | Real.sqrt 3 * z.re + 1 * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le (Real.sqrt 3) 1 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨-(3 / 4), Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j ∈ _
    rw [Q2_vert j]
    fin_cases j <;> simp <;> nlinarith
  have hQ1_x : Q1 ⊆ {z : ℂ | (-1) * z.re + 0 * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le (-1) 0 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨3 / 4, Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j ∈ _
    rw [Q1_vert j]
    fin_cases j <;> simp <;> norm_num
  have hQ2_x : Q2 ⊆ {z : ℂ | 1 * z.re + 0 * z.im ≤ 0} := by
    refine convexHull_min ?_ (convex_halfplane_le 1 0 0)
    rintro _ ⟨j, rfl⟩
    change regVertex ⟨-(3 / 4), Real.sqrt 3 / 4⟩ (Real.sqrt 3 / 2) (Real.pi / 2) j ∈ _
    rw [Q2_vert j]
    fin_cases j <;> simp <;> norm_num
  have hdisj01 : Disjoint (interior Q0) (interior Q1) :=
    disjoint_interior_of_halfplanes (Real.sqrt 3) (-1) 0 (Or.inr (by norm_num)) hQ0_R (by
      simpa using hQ1_R)
  have hdisj02 : Disjoint (interior Q0) (interior Q2) :=
    disjoint_interior_of_halfplanes (-Real.sqrt 3) (-1) 0 (Or.inr (by norm_num)) hQ0_L (by
      simpa [neg_neg] using hQ2_L)
  have hdisj12 : Disjoint (interior Q1) (interior Q2) :=
    disjoint_interior_of_halfplanes (-1) 0 0 (Or.inl (by norm_num)) hQ1_x (by
      simpa using hQ2_x)
  intro i
  fin_cases i
  · refine ⟨⟨⟨0, Real.sqrt 3 / 2⟩, Real.sqrt 3 / 2, -(Real.pi / 2), by positivity, rfl⟩,
      hQ0_sub, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj
  · refine ⟨⟨⟨3 / 4, Real.sqrt 3 / 4⟩, Real.sqrt 3 / 2, Real.pi / 2, by positivity, rfl⟩,
      hQ1_sub, ?_⟩
    intro j hj
    fin_cases j
    · exact hdisj01
    · simp at hj
    · simp at hj
  · refine ⟨⟨⟨-(3 / 4), Real.sqrt 3 / 4⟩, Real.sqrt 3 / 2, Real.pi / 2, by positivity, rfl⟩,
      hQ2_sub, ?_⟩
    intro j hj
    fin_cases j
    · exact hdisj02
    · exact hdisj12
    · simp at hj

/-! ### 6. Total volume comparison -/

private lemma sum_volume_P_lt_sum_volume_Q :
    (∑ i : Fin 3, volume (greedyP i)) < ∑ i : Fin 3, volume (betterQ i) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hP : (∑ i : Fin 3, volume (greedyP i)) = ENNReal.ofReal (20 / 9) * volume unitTri := by
    rw [Fin.sum_univ_three]
    change volume P0 + volume P1 + volume P2 = _
    dsimp only [P0, P1, P2]
    rw [volume_regularPolygon_three, volume_regularPolygon_three, volume_regularPolygon_three,
      ← add_mul, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
    congr 2
    nlinarith
  have hQ : (∑ i : Fin 3, volume (betterQ i)) = ENNReal.ofReal (9 / 4) * volume unitTri := by
    rw [Fin.sum_univ_three]
    change volume Q0 + volume Q1 + volume Q2 = _
    dsimp only [Q0, Q1, Q2]
    rw [volume_regularPolygon_three, volume_regularPolygon_three, volume_regularPolygon_three,
      ← add_mul, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
    congr 2
    nlinarith
  rw [hP, hQ, mul_comm (ENNReal.ofReal (20 / 9)) (volume unitTri),
    mul_comm (ENNReal.ofReal (9 / 4)) (volume unitTri)]
  have hlt : ENNReal.ofReal (20 / 9) < ENNReal.ofReal (9 / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ENNReal.mul_lt_mul_right volume_unitTri_pos.ne' volume_unitTri_ne_top hlt

end OMA.MO402411

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402411.main) := by
  intro h
  have hle := h 3 (le_refl 3) OMA.MO402411.aVert OMA.MO402411.bVert OMA.MO402411.cVert
    OMA.MO402411.interior_triT_nonempty OMA.MO402411.greedyP OMA.MO402411.greedyP_isGreedy
    OMA.MO402411.betterQ OMA.MO402411.betterQ_isPacking
  exact not_lt_of_ge hle OMA.MO402411.sum_volume_P_lt_sum_volume_Q
