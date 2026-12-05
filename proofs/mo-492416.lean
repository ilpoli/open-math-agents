import OMAStatements.S_mo_492416
import Mathlib

/-! Proof: by the negative binomial series `∑ₙ C(n+a, a) rⁿ = 1/(1-r)^(a+1)` at `r = 1/3`, shifted by
`a` (the terms with `n < a` vanish), `∑ₙ 2^a C(n, a) (1/3)ⁿ = 2^a (1/3)^a (3/2)^(a+1) = 3/2` for
every `a`; the difference of two such series sums to `0`. -/

private theorem key (a : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ) ^ a * (n.choose a : ℝ) * (1 / 3 : ℝ) ^ n) (3 / 2) := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one a hr).mul_left ((2 : ℝ) ^ a * (1 / 3) ^ a)
  rw [← hasSum_nat_add_iff' a]
  have hz : ∑ i ∈ Finset.range a, (2 : ℝ) ^ a * (i.choose a : ℝ) * (1 / 3 : ℝ) ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]
    simp
  rw [hz, sub_zero]
  have hf : (fun n : ℕ => (2 : ℝ) ^ a * ((n + a).choose a : ℝ) * (1 / 3 : ℝ) ^ (n + a)) =
      fun n => (2 : ℝ) ^ a * (1 / 3) ^ a * (((n + a).choose a : ℝ) * (1 / 3) ^ n) := by
    funext n; rw [pow_add]; ring
  have hv : (3 / 2 : ℝ) = (2 : ℝ) ^ a * (1 / 3) ^ a * (1 / (1 - 1 / 3) ^ (a + 1)) := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, ← mul_pow, pow_succ]
    have : (0 : ℝ) < (2 * (1 / 3)) ^ a := by positivity
    field_simp
  rw [hf, hv]
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_492416.main := by
  intro a b
  have := (key a).sub (key b)
  rw [sub_self] at this
  have e : (fun n : ℕ => ((2 : ℝ) ^ a * (n.choose a : ℝ) - (2 : ℝ) ^ b * (n.choose b : ℝ))
      * (1 / 3 : ℝ) ^ n) = fun n => (2 : ℝ) ^ a * (n.choose a : ℝ) * (1 / 3 : ℝ) ^ n -
        (2 : ℝ) ^ b * (n.choose b : ℝ) * (1 / 3 : ℝ) ^ n := by
    funext n; ring
  rw [e]
  exact this
