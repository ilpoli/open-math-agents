import OMAStatements.S_mo_44528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44528.main := by
  intro H h1 h2 hall
  set p : ℝ := 2 * H with hp
  have hp1 : 1 < p := by rw [hp]; linarith
  have hp0 : p ≠ 0 := by linarith
  set e : ℝ := (1 / 4 : ℝ) ^ (1 / (p - 1)) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos (by norm_num) _
  have he1 : e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by
    apply div_pos one_pos; linarith)
  have hep : e ^ p = e / 4 := by
    have h : e ^ (p - 1) = 1 / 4 := by
      rw [he, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
    have : e ^ p = e ^ (1 : ℝ) * e ^ (p - 1) := by
      rw [← Real.rpow_add he0]; ring_nf
    rw [this, h, Real.rpow_one]; ring
  set s : ℝ := 1 - e with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hsp : s ^ p ≤ s := by
    have := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hp1.le
    rwa [Real.rpow_one] at this
  have hsp0 : 0 < s ^ p := Real.rpow_pos_of_pos hs0 _
  set a : ℝ := s ^ p / 2 with ha
  set b : ℝ := (1 - e ^ p) / 2 with hb
  have key := hall 2 ![s, 1] ![b, -a] (by
    intro i; fin_cases i <;> simp [hs0.le])
  have m1 : max s 1 = 1 := max_eq_right hs1
  have m2 : max 1 s = 1 := max_eq_left hs1
  have a1 : |1 - s| = e := by rw [hs, sub_sub_cancel, abs_of_pos he0]
  have a2 : |s - 1| = e := by rw [abs_sub_comm, a1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    max_self, sub_self, abs_zero, Real.zero_rpow hp0, m1, m2, a1, a2, Real.one_rpow,
    sub_zero] at key
  rw [← ha, ← hb] at key
  have hb2 : s ^ p < 4 * b ^ 2 := by
    rw [hb, hep]; nlinarith
  have : 0 < a := by rw [ha]; positivity
  nlinarith
