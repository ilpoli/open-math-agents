import OMAReductions.R_Green66_green_66_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Green66_green_66_R2.H1 := by
  rintro ⟨M₀, hM⟩
  filter_upwards [eventually_ge_atTop ((M₀ : ℝ) + 1)] with X hX
  have hX0 : (0 : ℝ) ≤ X := by
    have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
    linarith
  have hMX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0
  have hXM : X < (⌊X⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one X
  have hM0 : M₀ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨n, hn, hs, hb⟩ := hM ⌊X⌋₊ hM0
  refine ⟨n, hs, ?_, le_trans (by exact_mod_cast hn) hMX⟩
  have hd : (((⌊X⌋₊ + 1 - n : ℕ)) : ℝ) = (⌊X⌋₊ : ℕ) + 1 - n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h4 : ((10 * ((⌊X⌋₊ + 1 - n : ℕ) : ℝ))) ^ 4 ≤ X := by
    have : ((10 ^ 4 * (⌊X⌋₊ + 1 - n) ^ 4 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℕ) := by exact_mod_cast hb
    push_cast at this
    nlinarith
  have hr : 10 * ((⌊X⌋₊ + 1 - n : ℕ) : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : ((10 * ((⌊X⌋₊ + 1 - n : ℕ) : ℝ)) ^ 4) ^ (1 / 4 : ℝ) =
        10 * ((⌊X⌋₊ + 1 - n : ℕ) : ℝ) := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    linarith
  rw [hd] at hr
  linarith
