import OMAReductions.R_Green43_green_43_variants_alon_peres_R1
import Mathlib

namespace Green43APW

lemma key (p L : ℕ) (h : (p : ℝ) ^ (0.49 : ℝ) < (L : ℝ)) : p ^ 49 < L ^ 100 := by
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (0.49 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) = (p : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    norm_num
  have h2 : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) < (L : ℝ) ^ (100 : ℕ) :=
    pow_lt_pow_left₀ h h0 (by norm_num)
  rw [h1] at h2
  exact_mod_cast h2

end Green43APW

theorem OMA.solution : OMA.R_Green43_green_43_variants_alon_peres_R1.H1 := by
  intro h
  filter_upwards [h] with p hp hpr A hA
  obtain ⟨n, hn⟩ := hp hpr A hA
  exact ⟨n, fun L hL => hn L (Green43APW.key p L hL)⟩
