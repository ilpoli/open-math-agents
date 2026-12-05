import OMAStatements.S_mo_59690
import Mathlib

-- Problem: the claimed Lieb-Thirring type inequality in MathOverflow 59690 fails
-- Scaling: for a smooth bump f and t > 0, t f gives t^(2 + 4/N) A ≤ C t² B with A > 0;
-- taking t^(4/N) = |C B| / A + 1 yields |C B| + A ≤ C B, impossible.

open MeasureTheory in
open OMA.S_mo_59690 in
theorem OMA.solution : type_of% @OMA.S_mo_59690.main := by
  intro N hN ⟨C, hC⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 < 4 / (N : ℝ) := by positivity
  set p : ℝ := 2 + 4 / (N : ℝ) with hp
  have hp0 : 0 < p := by positivity
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := f.contDiff
  have hfc : HasCompactSupport f := f.hasCompactSupport
  set A := ∫ x, |f x| ^ p with hAdef
  set B := ∫ x, ‖fderiv ℝ f x‖ ^ 2 with hBdef
  have hcont : Continuous fun x => |f x| ^ p :=
    (continuous_abs.comp f.continuous).rpow_const (fun _ => Or.inr hp0.le)
  have hcs : HasCompactSupport fun x => |f x| ^ p :=
    hfc.comp_left (g := fun y : ℝ => |y| ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hint : Integrable (fun x => |f x| ^ p) := hcont.integrable_of_hasCompactSupport hcs
  have hA : 0 < A := by
    rw [hAdef, integral_pos_iff_support_of_nonneg (fun x => by positivity) hint]
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆
        Function.support (fun x => |f x| ^ p) := by
      intro x hx
      rw [Function.mem_support, f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
      simp
    exact lt_of_lt_of_le (Metric.measure_ball_pos _ _ one_pos) (measure_mono hsub)
  have key : ∀ t : ℝ, 0 < t → t ^ p * A ≤ C * (t ^ 2 * B) := by
    intro t ht
    have h := hC (fun x => t * f x) (contDiff_const.mul hfs) hfc.mul_left
    have e1 : (fun x => |t * f x| ^ p) = fun x => t ^ p * |f x| ^ p := by
      funext x
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
    have e2 : (fun x => ‖fderiv ℝ (fun y => t * f y) x‖ ^ 2) =
        fun x => t ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
      funext x
      have hd : DifferentiableAt ℝ (fun y => f y) x :=
        (f.contDiff (n := 1)).differentiable (by norm_num) x
      rw [fderiv_const_mul hd t, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e1, e2, integral_const_mul, integral_const_mul] at h
    exact h
  set s : ℝ := |C * B| / A + 1 with hsdef
  have hs : 0 < s := by positivity
  set t : ℝ := s ^ ((N : ℝ) / 4) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hs _
  have htq : t ^ (4 / (N : ℝ)) = s := by
    rw [htdef, ← Real.rpow_mul hs.le, show (N : ℝ) / 4 * (4 / N) = 1 by field_simp,
      Real.rpow_one]
  have htp : t ^ p = t ^ 2 * s := by
    rw [hp, Real.rpow_add ht, htq, Real.rpow_two]
  have h := key t ht
  rw [htp] at h
  have ht2 : 0 < t ^ 2 := by positivity
  have h2 : s * A ≤ C * B := by
    have h3 : t ^ 2 * (s * A) ≤ t ^ 2 * (C * B) := by linarith
    exact le_of_mul_le_mul_left h3 ht2
  have h4 : s * A = |C * B| + A := by
    rw [hsdef]
    field_simp
  have h5 := le_abs_self (C * B)
  linarith
