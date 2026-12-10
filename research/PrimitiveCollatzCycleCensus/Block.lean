import OMAStatements.S_oeis_a226625

namespace PrimitiveCycleCensus

open OMA.S_oeis_a226625

/-- Linear coefficient for a block, with one factor of 3 for each odd input. -/
def slope : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n+1, r => (if Even r then 1 else 3) * slope n (T 1 r)

/-- Signed orbit translation for the residue filter at any block length. -/
theorem translate (k : ℤ) (hk : Odd k) (n : ℕ) (r z : ℤ) :
    (T k)^[n] (k*r+2^n*z) = k*(T 1)^[n] r + slope n r*z := by
  induction n generalizing r z with
  | zero => simp [slope]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, slope]
    let m : ℤ := 2^n*z
    have e : k*r+2^(n+1)*z = k*r+2*m := by dsimp [m]; ring
    obtain ⟨j,hj⟩ := hk
    by_cases hr : Even r
    · obtain ⟨q,hq⟩ := hr
      have even : Even (k*r+2*m) := ⟨k*q+m, by rw [hq]; ring⟩
      have hr' : Even r := ⟨q,hq⟩
      have step : T k (k*r+2^(n+1)*z) = k*T 1 r+2^n*z := by
        rw [e]; simp only [T,if_pos even,if_pos hr']
        rw [hq]
        have eq : k*(q+q)+2*m = 2*(k*q+m) := by ring
        rw [eq, show (q+q)/2 = q by omega]; simp [m]
      rw [step,ih,if_pos hr']; ring
    · obtain ⟨q,hq⟩ := Int.not_even_iff_odd.mp hr
      have oddInput : Odd (k*r+2*m) := ⟨2*j*q+j+q+m, by rw [hj,hq]; ring⟩
      have step : T k (k*r+2^(n+1)*z) = k*T 1 r + 2^n*(3*z) := by
        rw [e]; simp only [T,if_neg (Int.not_even_iff_odd.mpr oddInput),if_neg hr]
        rw [hq]
        have eq : 3*(k*(2*q+1)+2*m)-k = 2*(k*(3*q+1)+3*m) := by ring
        have eq' : 3*(2*q+1)-1 = 2*(3*q+1) := by ring
        rw [eq,eq']; simp [m]; ring
      rw [step,ih,if_neg hr]; ring

/-- The subtracted offset is nonnegative for a normalized nonnegative residue. -/
theorem offset_nonneg (n : ℕ) (r : ℤ) (hr : 0 ≤ r) :
    2^n*(T 1)^[n] r ≤ slope n r*r := by
  induction n generalizing r with
  | zero => simp [slope]
  | succ n ih =>
    have hn : (0:ℤ) ≤ 2^n := by positivity
    have hs (j : ℕ) (s : ℤ) : 0 ≤ slope j s := by
      induction j generalizing s with
      | zero => simp [slope]
      | succ j h => simp only [slope]; split <;> apply mul_nonneg (by decide) (h _)
    have hpos : 0 ≤ T 1 r := by
      unfold T; split
      · omega
      · rename_i h; have : r ≠ 0 := by rintro rfl; exact h (by decide)
        omega
    have h := ih (T 1 r) hpos
    rw [Function.iterate_succ_apply,slope,pow_succ]
    by_cases he : Even r
    · rw [if_pos he,one_mul]
      have hstep : 2*T 1 r ≤ r := by simp [T,he]; omega
      nlinarith [mul_nonneg (hs n (T 1 r)) (sub_nonneg.mpr hstep)]
    · rw [if_neg he]
      have hstep : 2*T 1 r ≤ 3*r := by simp [T,he]; omega
      nlinarith [mul_nonneg (hs n (T 1 r)) (sub_nonneg.mpr hstep)]

/-- A contracting prefix in a normalized residue class excludes a cycle minimum. -/
theorem descent {k x r z : ℤ} {n : ℕ} (hk : Odd k) (hpos : 0 ≤ k)
    (hx : 0 < x) (hr : 0 ≤ r) (hrep : x = k*r+2^n*z)
    (shrink : slope n r < 2^n) : (T k)^[n] x < x := by
  have hoff := mul_le_mul_of_nonneg_left (offset_nonneg n r hr) hpos
  have heq : 2^n * (T k)^[n] x ≤ slope n r * x := by
    rw [hrep, translate k hk]
    linarith only [hoff]
  have hlt : slope n r*x < 2^n*x := mul_lt_mul_of_pos_right shrink hx
  exact lt_of_mul_lt_mul_left ((lt_of_le_of_lt heq hlt)) (by positivity)

set_option maxRecDepth 8192 in
theorem exceptional_descent : (T 2507)^[348] (3276094411 : ℤ) = 1763892371 := by
  decide +kernel

#print axioms exceptional_descent
#print axioms descent
#print axioms translate
#print axioms offset_nonneg
end PrimitiveCycleCensus
