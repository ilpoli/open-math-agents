import OMAReductions.R_Erdos200_erdos_200_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m : ℕ := ⌈1 / (c * Real.log 2)⌉₊ + 1 with hmdef
  have hm : 0 < m := by omega
  have hpos : 0 < c * Real.log 2 := mul_pos hc hl2
  have hmc : 1 ≤ c * Real.log 2 * m := by
    have h0 := Nat.le_ceil (1 / (c * Real.log 2))
    have h1 : 1 / (c * Real.log 2) < m := by rw [hmdef]; push_cast; linarith
    rw [div_lt_iff₀ hpos] at h1
    linarith
  obtain ⟨N, hN⟩ := h m hm
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog]
  have h2 : ((2 : ℝ) ^ (m * Erdos200.longestPrimeArithmeticProgressions n)) ≤ n := by
    exact_mod_cast h1
  have h3 : ((m : ℝ) * (Erdos200.longestPrimeArithmeticProgressions n : ℝ)) * Real.log 2 ≤
      Real.log n := by
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  calc (Erdos200.longestPrimeArithmeticProgressions n : ℝ)
      ≤ (Erdos200.longestPrimeArithmeticProgressions n : ℝ) * (c * Real.log 2 * m) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hmc
    _ = c * (((m : ℝ) * (Erdos200.longestPrimeArithmeticProgressions n : ℝ)) * Real.log 2) := by
        ring
    _ ≤ c * Real.log n := mul_le_mul_of_nonneg_left h3 hc.le
