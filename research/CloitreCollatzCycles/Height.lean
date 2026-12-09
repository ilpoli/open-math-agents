import ReturnMatrix
namespace CloitreReturns
open A078466ShortReturns

/-- An integer-valued size for a pair of positive odd coordinates. -/
def size (u : ℤ × ℤ) := max (u.1^2) (2*u.2^2)

theorem low_size {u v : ℤ × ℤ} (j : Jump 2 u v)
    (hu : 0 ≤ u.1 ∧ 0 ≤ u.2) : 2*size v ≤ size u := by
  have b : v.1=u.2 := by linarith [j.second]
  have g : (u.1-u.2)^2=4*v.2^2 := by
    calc
      _ = |u.1-u.2|^2 := (sq_abs _).symm
      _ = _ := by rw [j.gap]; ring
  have h1 := le_max_left (u.1^2) (2*u.2^2)
  have h2 := le_max_right (u.1^2) (2*u.2^2)
  unfold size
  rw [b, mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 2)]
  apply max_le h2
  rcases le_total u.1 u.2 with h | h
  · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr h),sq_nonneg u.2]
  · nlinarith [mul_nonneg hu.2 (sub_nonneg.mpr h)]

theorem high_size {u v : ℤ × ℤ} {q : ℤ} (j : Jump q u v) (hq : 4 ≤ q)
    (hu : 0 < u.1 ∧ 0 < u.2) (hv : 0 < v.2) : 2*size v ≤ 9*size u := by
  have b := j.second
  have d := j.gap
  have hB : 2*v.2 ≤ v.1 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*q-6 by omega) hv.le]
  have posB : 0 ≤ v.1 := by omega
  have vv : size v = v.1^2 := by
    apply max_eq_left
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (by linarith : 0 ≤ v.1+2*v.2),sq_nonneg v.2]
  rw [vv]
  have l := le_max_left (u.1^2) (2*u.2^2)
  have r := le_max_right (u.1^2) (2*u.2^2)
  unfold size
  by_cases side : u.2 ≤ u.1
  · rw [abs_of_nonneg (sub_nonneg.mpr side)] at d
    have hh : v.1 ≤ 2*u.1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 2*u.1+v.1),sq_nonneg u.1]
  · rw [abs_of_nonpos (by omega)] at d
    have hh : v.1 ≤ 3*u.2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 3*u.2+v.1)]

def highs (q : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | t+1 => highs q t + if q t = 2 then 0 else 1

/-- A closed word with h scales of at least four must satisfy 2^t ≤ 9^h. -/
theorem frequency {q : ℕ → ℤ} {u : ℕ → ℤ × ℤ} {t : ℕ}
    (scale : ∀ i < t, q i = 2 ∨ 4 ≤ q i)
    (pos : ∀ i ≤ t, 0 < (u i).1 ∧ 0 < (u i).2)
    (jump : ∀ i < t, Jump (q i) (u i) (u (i+1))) (closed : u t=u 0) :
    (2:ℤ)^t ≤ 9^(highs q t) := by
  have pref (k : ℕ) (hk : k ≤ t) : (2:ℤ)^k*size (u k) ≤ 9^(highs q k)*size (u 0) := by
    induction k with
    | zero => simp [highs]
    | succ k ih =>
      have lt : k<t := by omega
      have ih' := ih lt.le
      have j := jump k lt
      rcases scale k lt with low | high
      · rw [low] at j
        have h := low_size j ⟨(pos k lt.le).1.le,(pos k lt.le).2.le⟩
        have x := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 2^k by positivity)
        simp only [highs,low,if_true,Nat.add_zero,pow_succ]
        linarith
      · have h := high_size j high (pos k lt.le) (pos _ hk).2
        have x := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 2^k by positivity)
        simp only [highs,if_neg (show q k ≠ 2 by omega),pow_succ]
        linarith
  have h := pref t le_rfl
  rw [closed] at h
  have sz : 0 < size (u 0) := lt_of_lt_of_le (sq_pos_of_pos (pos 0 (by omega)).1) (le_max_left _ _)
  exact (mul_le_mul_iff_left₀ sz).mp h

end CloitreReturns
#print axioms CloitreReturns.frequency
