import OMAStatements.S_oeis_a026002

open OMA.S_oeis_a026002

private theorem columns i : D i 0 = 1 ∧ D i 1 = 2 * i + 1 ∧ D i 2 = 2 * i * i + 2 * i + 1 := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp [D, h0, h1, h2]
    constructor <;> ring

private theorem symmetric : ∀ i j, D i j = D j i
  | 0, j | j, 0 => by simp [D, (columns j).1]
  | i + 1, j + 1 => by
    rw [D, D, symmetric i (j + 1), symmetric i j, symmetric (i + 1) j]
    omega

private theorem balance : ∀ i j, 2 * mm i j = D i (j + 2) + D (i + 2) j
  | i, 0 => by rw [mm, (columns i).2.2, (columns _).1]; ring
  | 0, j + 1 => by rw [mm, symmetric 2, (columns _).2.2, D]; ring
  | i + 1, j + 1 => by
    rw [mm, D.eq_3 i (j + 2), D.eq_3 (i + 2) j]
    linear_combination balance (i + 1) j + balance i j + balance i (j + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a026002.main := by
  rintro (_ | k) hk
  · omega
  have h := balance k k
  rw [symmetric (k + 2)] at h
  simpa [m, a] using (by omega : mm k k = D k (k + 2))
