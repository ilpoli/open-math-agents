import OMAStatements.S_mo_409365

-- Problem: Finding elements in a real extension of Q close to a real number (MathOverflow 409365)
-- Upstream: formal-conjectures statements/mo-409365.lean (declaration OMA.S_mo_409365.main)
-- Credit: @yhay81
-- With z = exp(iπ/21), z²¹ = -1 = (z + 1)(z² - z + 1)Φ₁₄(z)Φ₄₂(z) + 0, and z + 1, z³ + 1, z⁷ + 1 are
-- nonzero (z³ = exp(iπ/7), z⁷ = exp(iπ/3) have positive real part), so Φ₄₂(z) = 0. The sum of the
-- primitive 42nd roots of unity 1 + Σ_{gcd(k,42)=1} z^k is Φ₄₂(z) times an explicit polynomial,
-- so Σ z^k = -1, and pairing z^k with z^(42-k) gives twice the cosine sum.

namespace OMA.P409365

open Complex

theorem zpow (k : ℕ) : exp (↑Real.pi / 21 * I) ^ k = exp (↑((k : ℝ) * Real.pi / 21) * I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem re_pos (x : ℝ) (h0 : 0 ≤ x) (h1 : x < Real.pi / 2) : 0 < (exp (↑x * I)).re := by
  rw [Complex.exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩

theorem ne_neg_one (w : ℂ) (h : 0 < w.re) : w + 1 ≠ 0 := by
  intro hw
  have : w = -1 := by linear_combination hw
  rw [this] at h
  norm_num at h

theorem cos_eq (k : ℕ) (hk : k ≤ 42) :
    ((Real.cos ((k : ℝ) * Real.pi / 21) : ℝ) : ℂ) =
      (exp (↑Real.pi / 21 * I) ^ k + exp (↑Real.pi / 21 * I) ^ (42 - k)) / 2 := by
  set z := exp (↑Real.pi / 21 * I) with hz
  have h42 : z ^ 42 = 1 := by
    rw [zpow]
    have : ((((42 : ℕ) : ℝ) * Real.pi / 21 : ℝ) : ℂ) * I = ↑(2 * Real.pi) * I := by
      push_cast; ring
    rw [this, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; ring⟩
  have hinv : z ^ (42 - k) = exp (-(↑((k : ℝ) * Real.pi / 21) * I)) := by
    have e : z ^ (42 - k) * z ^ k = 1 := by rw [← pow_add, Nat.sub_add_cancel hk, h42]
    rw [Complex.exp_neg, ← zpow]
    exact eq_inv_of_mul_eq_one_left e
  rw [hinv, zpow, Complex.ofReal_cos]
  rw [Complex.cos]
  congr 1
  ring_nf

end OMA.P409365

open OMA.P409365 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_409365.main := by
  set z := exp (↑Real.pi / 21 * I) with hz
  have h21 : z ^ 21 + 1 = 0 := by
    rw [zpow]
    have : ((((21 : ℕ) : ℝ) * Real.pi / 21 : ℝ) : ℂ) * I = ↑Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    ring
  have n1 : z + 1 ≠ 0 := by
    apply ne_neg_one
    have := re_pos (Real.pi / 21) (by positivity) (by linarith [Real.pi_pos])
    simpa [hz] using this
  have n3 : z ^ 3 + 1 ≠ 0 := by
    apply ne_neg_one
    rw [zpow]
    exact re_pos _ (by positivity) (by push_cast; linarith [Real.pi_pos])
  have n7 : z ^ 7 + 1 ≠ 0 := by
    apply ne_neg_one
    rw [zpow]
    exact re_pos _ (by positivity) (by push_cast; linarith [Real.pi_pos])
  have hΦ : z ^ 12 + z ^ 11 - z ^ 9 - z ^ 8 + z ^ 6 - z ^ 4 - z ^ 3 + z + 1 = 0 := by
    have e : ((z + 1) * (z ^ 2 - z + 1) * (z ^ 6 - z ^ 5 + z ^ 4 - z ^ 3 + z ^ 2 - z + 1)) *
        (z ^ 12 + z ^ 11 - z ^ 9 - z ^ 8 + z ^ 6 - z ^ 4 - z ^ 3 + z + 1) = 0 := by
      linear_combination h21
    rcases mul_eq_zero.1 e with h | h
    · exfalso
      rcases mul_eq_zero.1 h with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact n1 h''
        · exact n3 (by linear_combination (z + 1) * h'')
      · exact n7 (by linear_combination (z + 1) * h')
    · exact h
  have hP : 1 + z + z ^ 5 + z ^ 11 + z ^ 13 + z ^ 17 + z ^ 19 + z ^ 23 + z ^ 25 + z ^ 29 +
      z ^ 31 + z ^ 37 + z ^ 41 = 0 := by
    linear_combination (1 + z ^ 3 + z ^ 5 - z ^ 6 + 2 * z ^ 7 + z ^ 10 + z ^ 11 + z ^ 13 +
      z ^ 15 + z ^ 17 + z ^ 19 + z ^ 20 - z ^ 21 + z ^ 22 + z ^ 23 - z ^ 24 + z ^ 25 + z ^ 27 -
      z ^ 28 + z ^ 29) * hΦ
  apply Complex.ofReal_injective
  have c1 := cos_eq 1 (by norm_num)
  have c5 := cos_eq 5 (by norm_num)
  have c11 := cos_eq 11 (by norm_num)
  have c13 := cos_eq 13 (by norm_num)
  have c17 := cos_eq 17 (by norm_num)
  have c19 := cos_eq 19 (by norm_num)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at c1 c5 c11 c13 c17 c19
  norm_num at c1 c5 c11 c13 c17 c19
  push_cast
  rw [c1, c5, c11, c13, c17, c19]
  linear_combination hP / 2
