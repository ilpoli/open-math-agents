import OMAReductions.R_Erdos78_erdos_78_variants_li_R3
import Mathlib

namespace OMA.Erdos78LiBridge

open Real

theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem natlog_le_log (n : ℕ) : (Nat.log 3 n : ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn.ne'
  have h2 : ((3 : ℝ) ^ Nat.log 3 n) ≤ (n : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log n :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (0 : ℝ) ≤ Nat.log 3 n := Nat.cast_nonneg _
  nlinarith [one_lt_log_three]

theorem size_le (C n : ℕ) : Nat.log 3 n ^ C ≤ ⌈(Real.log n) ^ (C : ℝ)⌉₊ := by
  have h0 : (0 : ℝ) ≤ Nat.log 3 n := Nat.cast_nonneg _
  have h1 : ((Nat.log 3 n : ℝ)) ^ C ≤ (Real.log n) ^ C :=
    pow_le_pow_left₀ h0 (natlog_le_log n) C
  have h2 : (Real.log n) ^ (C : ℝ) = (Real.log n) ^ C := Real.rpow_natCast _ _
  have h3 : ((Nat.log 3 n ^ C : ℕ) : ℝ) ≤ (⌈(Real.log n) ^ (C : ℝ)⌉₊ : ℝ) := by
    push_cast
    rw [h2]
    exact le_trans h1 (by rw [← h2]; exact Nat.le_ceil _)
  exact_mod_cast h3

end OMA.Erdos78LiBridge

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R3.H1 := by
  rintro ⟨C, hC, adj, hpoly, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hpoly, ?_⟩
  filter_upwards [hev] with n hn
  exact ⟨hn.1.mono (OMA.Erdos78LiBridge.size_le C n), hn.2.mono (OMA.Erdos78LiBridge.size_le C n)⟩
