import OMAReductions.R_oeis_a000959_R3
import Mathlib

/-!
# Step `oeis-a000959.R3.H1`: Gilbreath rows 1 to 20 start with 1

The lucky numbers `lucky 0, ..., lucky 20` are computed through a version of the sieve stages
`s` that uses a table of the step sizes `s k (k + 1)` (checked by the kernel), which avoids the
exponential recursion. The first 21 terms of `b 2` are then put in a list, the Gilbreath
difference rows of that list are computed by `zipWith`, and every row `1 ≤ k ≤ 20` starts
with `1`.
-/

namespace OMAStepA000959R3H1

open OMA.S_oeis_a000959

/-- The step sizes `s k (k + 1)` for `k < 20`. -/
def c : List ℕ := [3, 7, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67, 69, 73, 75, 79, 87]

def sf : ℕ → ℕ → ℕ
  | 0, i => 2 * i + 1
  | k + 1, i => sf k (i + i / (c.getD k 0 - 1))

theorem hc : ∀ k < 20, sf k (k + 1) = c.getD k 0 := by decide +kernel

theorem s_eq : ∀ k ≤ 20, ∀ i, s k i = sf k i := by
  intro k
  induction k with
  | zero => intro _ i; rfl
  | succ k ih =>
    intro hk i
    show s k (i + i / (s k (k + 1) - 1)) = sf k (i + i / (c.getD k 0 - 1))
    rw [ih (by omega), ih (by omega), hc k (by omega)]

def L0 : List ℤ := [2, 3, 5, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67, 69, 73, 75, 79, 87]

theorem b_eq : ∀ i ≤ 20, b 2 i = L0.getD i 0 := by
  intro i hi
  have h : ∀ j ≤ 20, (if j = 0 then (2 : ℤ) else if j = 2 then 5 else (sf j j : ℤ)) =
      L0.getD j 0 := by decide +kernel
  rw [← h i hi]
  simp only [b, lucky]
  rw [s_eq i hi i]
  push_cast
  rfl

theorem g_congr (x y : ℕ → ℤ) : ∀ k i, (∀ j, i ≤ j → j ≤ i + k → x j = y j) →
    gilbreath x k i = gilbreath y k i := by
  intro k
  induction k with
  | zero => intro i h; exact h i le_rfl (by omega)
  | succ k ih =>
    intro i h
    simp only [gilbreath]
    rw [ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega)),
      ih i (fun j h1 h2 => h j (by omega) (by omega))]

def rowL : ℕ → List ℤ
  | 0 => L0
  | k + 1 => List.zipWith (fun a b => |b - a|) (rowL k) (rowL k).tail

theorem zg (f : ℤ → ℤ → ℤ) : ∀ (r : List ℤ) (i : ℕ), i + 1 < r.length →
    (List.zipWith f r r.tail).getD i 0 = f (r.getD i 0) (r.getD (i + 1) 0)
  | [], i, h => by simp at h
  | [a], i, h => by simp at h
  | a :: b :: t, 0, _ => by simp
  | a :: b :: t, i + 1, h => by
    have := zg f (b :: t) i (by simp at h ⊢; omega)
    simpa using this

theorem len_row : ∀ k, (rowL k).length = 21 - k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [rowL, List.length_zipWith, List.length_tail, ih]; omega

theorem g_row : ∀ k i, i + k ≤ 20 →
    gilbreath (fun j => L0.getD j 0) k i = (rowL k).getD i 0 := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hik
    simp only [gilbreath, rowL]
    rw [ih (i + 1) (by omega), ih i (by omega), zg _ _ _ (by rw [len_row]; omega)]

set_option maxRecDepth 100000 in
theorem rows_one : ∀ k ≤ 20, 1 ≤ k → (rowL k).getD 0 0 = 1 := by decide +kernel

end OMAStepA000959R3H1

open OMA.S_oeis_a000959 OMAStepA000959R3H1 in
theorem OMA.solution : OMA.R_oeis_a000959_R3.H1 := by
  intro k hk1 hk
  rw [g_congr (b 2) (fun j => L0.getD j 0) k 0 (fun j _ h2 => b_eq j (by omega)),
    g_row k 0 (by omega)]
  exact rows_one k hk hk1
