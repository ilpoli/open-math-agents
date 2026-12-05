import OMAStatements.S_mo_422337

open scoped BigOperators

open OMA.S_mo_422337

private theorem row_zero_above (n r j : ℕ) (h : r < j) : row n r j = 0 := by
  induction r generalizing j with
  | zero => simp [row, Nat.ne_of_gt h]
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j => simp [row, ih j (by omega), ih (j + 1) (by omega)]

private theorem row_diagonal (n r : ℕ) : row n r r = 1 := by
  induction r with
  | zero => simp [row]
  | succ r ih => simp [row, ih, row_zero_above n r (r + 1) (by omega)]

private theorem falling_succ (x : ℚ) (j : ℕ) :
    falling x (j + 1) = falling x j * (x - (j : ℚ)) := by
  simp [falling, Finset.prod_range_succ]

private theorem expansion (n r : ℕ) (x : ℚ) :
    (∏ i ∈ Finset.range r, ((n : ℚ) * x + 1 - ((n : ℚ) - 1) * i)) =
      ∑ j ∈ Finset.range (r + 1), (n : ℚ) ^ j * (row n r j : ℚ) * falling x j := by
  induction r with
  | zero => simp [row, falling]
  | succ r ih =>
    let c : ℚ := 1 - ((n : ℚ) - 1) * r
    let a (j : ℕ) := (n : ℚ) ^ j * ((n : ℚ) * j + c) * (row n r j : ℚ) * falling x j
    let b : ℕ → ℚ
      | 0 => 0
      | j + 1 => (n : ℚ) ^ (j + 1) * (row n r j : ℚ) * falling x (j + 1)
    have hlast : a (r + 1) = 0 := by
      simp [a, row_zero_above n r (r + 1) (by omega)]
    have ha : ∑ j ∈ Finset.range (r + 1), a j = ∑ j ∈ Finset.range (r + 2), a j := by
      rw [Finset.sum_range_succ (n := r + 1), hlast, add_zero]
    have hb : ∑ j ∈ Finset.range (r + 1), b (j + 1) =
        ∑ j ∈ Finset.range (r + 2), b j := by
      rw [Finset.sum_range_succ' b (r + 1), show b 0 = 0 from rfl, add_zero]
    have hsplit (j : ℕ) :
        (n : ℚ) ^ j * (row n r j : ℚ) * falling x j * ((n : ℚ) * x + c) =
          a j + b (j + 1) := by
      simp only [a, b, falling_succ, pow_succ]
      ring
    have hjoin (j : ℕ) :
        a j + b j = (n : ℚ) ^ j * (row n (r + 1) j : ℚ) * falling x j := by
      cases j with
      | zero => simp [a, b, c, row, falling]
      | succ j =>
        simp only [a, b, c, row, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          Int.cast_one, Nat.cast_add, Nat.cast_one]
        ring
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    calc
      _ = ∑ j ∈ Finset.range (r + 1), (a j + b (j + 1)) := by
        apply Finset.sum_congr rfl
        intro j _
        simpa [c, add_sub_assoc] using hsplit j
      _ = (∑ j ∈ Finset.range (r + 1), a j) +
          ∑ j ∈ Finset.range (r + 1), b (j + 1) := Finset.sum_add_distrib
      _ = ∑ j ∈ Finset.range (r + 2), (a j + b j) := by
        rw [ha, hb, Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun j _ => hjoin j

private theorem sign_term (n k : ℕ) (hk : 0 < k) :
    -((-1 : ℚ) ^ k * (airyCoefficient n k : ℚ)) = (row n (n - 1) (n - 1 - k) : ℚ) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hs : (-1 : ℚ) ^ l * (-1 : ℚ) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [airyCoefficient, Nat.succ_sub_one, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, pow_succ]
  calc
    _ = ((-1 : ℚ) ^ l * (-1 : ℚ) ^ l) * (row n (n - 1) (n - 1 - (l + 1)) : ℚ) := by
      ring
    _ = _ := by rw [hs, one_mul]

private theorem normalized (n : ℕ) (hn : (n : ℚ) ≠ 0) (m : ℕ) (x : ℚ) :
    (∏ i ∈ Finset.range m, (x + (1 - ((n : ℚ) - 1) * i) / n)) =
      ∑ j ∈ Finset.range (m + 1),
        ((row n m j : ℚ) / (n : ℚ) ^ (m - j)) * falling x j := by
  apply mul_left_cancel₀ (pow_ne_zero m hn)
  have hproduct : (n : ℚ) ^ m *
      (∏ i ∈ Finset.range m, (x + (1 - ((n : ℚ) - 1) * i) / n)) =
        ∏ i ∈ Finset.range m, ((n : ℚ) * x + 1 - ((n : ℚ) - 1) * i) := by
    rw [← show (∏ _i ∈ Finset.range m, (n : ℚ)) = (n : ℚ) ^ m by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp
    ring
  rw [hproduct, expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (n : ℚ) ^ m = (n : ℚ) ^ j * (n : ℚ) ^ (m - j) :=
    (pow_mul_pow_sub (n : ℚ) h).symm
  rw [hpow]
  field_simp [pow_ne_zero (m - j) hn]

theorem OMA.solution : type_of% @OMA.S_mo_422337.main := by
  intro n hn x
  let m := n - 1
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (∏ i ∈ Finset.range m, (x + (1 - ((n : ℚ) - 1) * i) / n)) =
    falling x m - ∑ j ∈ Finset.range m,
      (-1 : ℚ) ^ (m - j) * ((airyCoefficient n (m - j) : ℚ) / (n : ℚ) ^ (m - j)) * falling x j
  rw [normalized n hnq m x, Finset.sum_range_succ, row_diagonal, Nat.sub_self, pow_zero]
  simp only [Int.cast_one, div_one, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  rw [add_comm]
  apply congrArg (falling x m + ·)
  apply Finset.sum_congr rfl
  intro j hj
  have hk : 0 < m - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
  have hrow : n - 1 - (m - j) = j := by
    dsimp [m] at *
    omega
  have hs := sign_term n (m - j) hk
  rw [hrow] at hs
  rw [← hs]
  ring
