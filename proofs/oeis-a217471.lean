import OMAStatements.S_oeis_a217471

theorem OMA.solution : type_of% @OMA.S_oeis_a217471.main := by
  have c (n : ℕ) : (Nat.fib (n + 1) : ℚ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℚ) ^ 2 = (-1) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 1 = m + 2 by ring, Nat.fib_add_two, pow_succ]
      push_cast
      linear_combination -ih
  intro n
  induction n with
  | zero => simp [OMA.S_oeis_a217471.a]
  | succ m ih =>
    have hc := c (2 * m + 1)
    rw [Odd.neg_one_pow ⟨m, rfl⟩] at hc
    unfold OMA.S_oeis_a217471.a at *
    rw [Finset.sum_range_succ, Nat.cast_add, ih, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.fib_add_two, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    push_cast
    set u := (Nat.fib (2 * m + 1) : ℚ)
    set w := (Nat.fib (2 * m + 1 + 1) : ℚ)
    linear_combination ((20 * u ^ 2 * w + 20 * u * w ^ 2 + 40 * w ^ 3 - 25 * w) / 44) * hc
