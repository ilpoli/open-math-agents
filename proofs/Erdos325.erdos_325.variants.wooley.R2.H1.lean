import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_wooley_R2.H1 := by
  rintro ⟨C, N₀, hC, h⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with x hx
  set N := Erdos325.cardIsSumThreePowerBelow 3 x with hN
  have h1 : ((x : ℝ)) ^ (91709477 : ℕ) ≤ (C : ℝ) * (N : ℝ) ^ (100000000 : ℕ) := by
    exact_mod_cast h x hx
  have hy0 : 0 ≤ (x : ℝ) ^ (0.91709477 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hy : ((x : ℝ) ^ (0.91709477 : ℝ)) ^ (100000000 : ℕ) = (x : ℝ) ^ (91709477 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    norm_num
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h2 : (C : ℝ) ≤ (C : ℝ) ^ (100000000 : ℕ) := le_self_pow₀ hC1 (by norm_num)
  have h3 : ((x : ℝ) ^ (0.91709477 : ℝ)) ^ (100000000 : ℕ) ≤ ((C : ℝ) * N) ^ (100000000 : ℕ) := by
    rw [hy, mul_pow]
    calc _ ≤ (C : ℝ) * (N : ℝ) ^ (100000000 : ℕ) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg _) _)
  have h4 := (pow_le_pow_iff_left₀ hy0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)).mp h3
  rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact h4
