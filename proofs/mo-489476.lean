import OMAStatements.S_mo_489476
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Problem: sums of few shifted monomials (MathOverflow 489476)
-- Upstream: formal-conjectures statements/mo-489476.lean (declaration OMA.S_mo_489476.main)
-- Credit: @yhay81
-- Strong induction on a degree bound n: subtracting a (X + b/(n a))^n kills the two top
-- coefficients, so the remainder needs at most two fewer degrees.

namespace OMA.P489476

open Polynomial

theorem step (n : ℕ) : ∀ P : ℝ[X], (∀ k, n ≤ k → P.coeff k = 0) →
    ∃ L : List (ℝ × ℝ × ℕ), L.length ≤ (n + 1) / 2 ∧
      P = (L.map (fun t => C t.1 * (X - C t.2.1) ^ t.2.2)).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP
    match n, ih, hP with
    | 0, _, hP =>
      refine ⟨[], by simp, ?_⟩
      ext k
      simp [hP k (Nat.zero_le k)]
    | 1, _, hP =>
      refine ⟨[(P.coeff 0, 0, 0)], by simp, ?_⟩
      ext k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [hP k hk, Polynomial.coeff_C, (Nat.pos_iff_ne_zero.1 hk)]
    | m + 2, ih, hP =>
      by_cases ha : P.coeff (m + 1) = 0
      · obtain ⟨L, hL, hPL⟩ := ih (m + 1) (by omega) P (fun k hk => by
          rcases Nat.eq_or_lt_of_le hk with h | h
          · rw [← h]; exact ha
          · exact hP k (by omega))
        exact ⟨L, by omega, hPL⟩
      · set a := P.coeff (m + 1)
        set b := P.coeff m
        set h : ℝ := b / ((m + 1 : ℝ) * a)
        set P1 := P - C a * (X + C h) ^ (m + 1) with hP1
        have hc : ∀ k, m ≤ k → P1.coeff k = 0 := by
          intro k hk
          rw [hP1, coeff_sub, coeff_C_mul, coeff_X_add_C_pow]
          rcases Nat.lt_or_ge (m + 1) k with h1 | h1
          · rw [hP k (by omega), Nat.choose_eq_zero_of_lt h1]
            simp
          · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
            · rw [h2]; simp [a]
            · have hk' : k = m := by omega
              rw [hk']
              have hm : (m + 1 : ℝ) ≠ 0 := by positivity
              rw [show m + 1 - m = 1 by omega, Nat.choose_succ_self_right]
              simp only [pow_one, h]
              push_cast
              field_simp
              ring
        obtain ⟨L, hL, hPL⟩ := ih m (by omega) P1 hc
        refine ⟨(a, -h, m + 1) :: L, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · rw [List.map_cons, List.sum_cons, ← hPL, hP1]
          simp only [map_neg, sub_neg_eq_add]
          ring

end OMA.P489476

open Polynomial OMA.P489476 in
theorem OMA.solution : type_of% @OMA.S_mo_489476.main := by
  refine ⟨by ring, fun P => ?_⟩
  obtain ⟨L, hL, hPL⟩ := step (P.natDegree + 1) P
    (fun k hk => coeff_eq_zero_of_natDegree_lt (by omega))
  exact ⟨L, by omega, hPL⟩
