import DiagonalQuantiles
namespace DiagonalGrowth
open OMA.S_oeis_a066861 Filter

private theorem polynomial_absorbed (C : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, C*d^125 ≤ 2^d := by
  by_cases hc : C=0
  · exact ⟨0,by simp [hc]⟩
  have pos : 0 < (C:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 125 (by norm_num : (1:ℝ)<2)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (lim.eventually_lt_const (by positivity : 0<1/(C:ℝ)))
  refine ⟨D,fun d hd => ?_⟩
  have H := hD d hd
  change (d:ℝ)^125 / (2:ℝ)^d < 1 / (C:ℝ) at H
  have H' := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^d) pos).mp H
  exact_mod_cast (show (C:ℝ)*(d:ℝ)^125 ≤ (2:ℝ)^d by nlinarith)

theorem subpower (c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, c*(a n)^125 ≤ n^219 := by
  let C := c * 84^125 * fan^219
  obtain ⟨D,hD⟩ := polynomial_absorbed C
  refine ⟨fan^(D+1)+1,fun n hn => ?_⟩
  have big : fan^(D+1)<n := by omega
  have hn' : 1<n := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0<fan)) big
  let d := Nat.clog fan n
  have hd : D+1<d := (Nat.lt_clog_iff_pow_lt (by decide : 1<fan)).2 big
  have hscale : fan^d ≤ fan*n := by
    have H := Nat.pow_pred_clog_lt_self (by decide : 1<fan) hn'
    change fan^d.pred<n at H
    calc
      fan^d = fan^(d.pred+1) := congrArg (fun e : ℕ => fan^e) (Nat.succ_pred_eq_of_pos (show 0<d by omega)).symm
      _ = fan^d.pred * fan := pow_succ _ _
      _ ≤ n*fan := by gcongr
      _ = _ := mul_comm _ _
  have small : 2*stretch^125 ≤ fan^219 := by decide +kernel
  have hcap : a n ≤ (84*d)*stretch^d :=
    (quantile (by omega : 0<n)).trans (Nat.mul_le_mul_right _ (by change 80*d+4 ≤ 84*d; omega))
  have A : fan^219 * (c*(a n)^125) ≤ (fan*n)^219 := calc
    _ ≤ fan^219 * (c*((84*d)*stretch^d)^125) := by gcongr
    _ = (C*d^125)*(stretch^125)^d := by dsimp [C]; rw [mul_pow,mul_pow,pow_right_comm]; ring
    _ ≤ 2^d*(stretch^125)^d := Nat.mul_le_mul_right _ (hD d (by omega))
    _ = (2*stretch^125)^d := (mul_pow ..).symm
    _ ≤ (fan^219)^d := by gcongr
    _ = (fan^d)^219 := pow_right_comm _ _ _
    _ ≤ (fan*n)^219 := by gcongr
  rw [mul_pow] at A
  exact Nat.le_of_mul_le_mul_left A (by positivity)

end DiagonalGrowth
#print axioms DiagonalGrowth.subpower
