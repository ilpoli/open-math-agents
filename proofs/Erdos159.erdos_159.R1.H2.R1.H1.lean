import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos159_erdos_159_R1_H2_R1.H1
  rintro ⟨k, A, hk, hA, h⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨1 / (k : ℝ), A, by positivity, (div_le_iff₀ hk0).2 (by simpa), hA', ?_⟩
  intro n m G S hn hC hK hS hB
  have hMoment : (S.card : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2*k-1 : ℕ) := by
    exact_mod_cast h n m G S hn hC hK hS hB
  have hpow : ((n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (2*k-1 : ℕ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 - 1 / (k : ℝ))) k,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_mul]
    push_cast
    field_simp
    <;> ring
  by_contra! hlt
  have hstrict := pow_lt_pow_left₀ hlt (by positivity) (show k ≠ 0 by omega)
  rw [mul_pow, hpow] at hstrict
  exact (not_lt_of_ge hMoment) hstrict
