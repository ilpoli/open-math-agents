import Alpacas

/-! Move an equal-time run from 1 to a prescribed positive target. -/
namespace TargetIntervals
open Function AlpacasGarner TejonasGao

private theorem halves_le (n h : ℕ) : pares n h ≤ h := by
  simpa [pares] using Finset.card_le_card (Finset.filter_subset
    (fun k => collatz^[k] n % 2 = 0) (Finset.range h))

private theorem protected_lift (n h z : ℕ) :
    collatz^[h] (n+2^(pares n h+1)*z) =
      collatz^[h] n + 2*3^(h-pares n h)*z := by
  induction h generalizing z with
  | zero => simp [pares]
  | succ h ih =>
    let x := collatz^[h] n
    have le := halves_le n h
    by_cases par : x%2=0
    · have cnt : pares n (h+1)=pares n h+1 := by rw [pares_succ,if_pos par]
      rw [cnt,show 2^(pares n h+1+1)*z=2^(pares n h+1)*(2*z) by rw [pow_succ];ring,
        iterate_succ_apply',ih,iterate_succ_apply']
      change collatz (x+2*3^(h-pares n h)*(2*z))=collatz x+_
      rw [show h+1-(pares n h+1)=h-pares n h by omega,
        show 2*3^(h-pares n h)*(2*z)=2*(2*3^(h-pares n h)*z) by ring]
      simp only [collatz,if_pos par]
      split <;> omega
    · have cnt : pares n (h+1)=pares n h := by rw [pares_succ,if_neg par,Nat.add_zero]
      rw [cnt,iterate_succ_apply',ih,iterate_succ_apply',
        show h+1-pares n h=(h-pares n h)+1 by omega,pow_succ]
      change collatz (x+2*3^(h-pares n h)*z)=collatz x+_
      have odd : (x+2*3^(h-pares n h)*z)%2≠0 := by rw [Nat.mul_assoc];omega
      simp only [collatz,if_neg par,if_neg odd];ring

/-- At first arrival at 1 from above, the last division allows the full
dyadic lift, including odd values of the parameter. -/
theorem first_lift {n h : ℕ} (big : 1<n) (hit : collatz^[h] n=1) (z : ℕ) :
    collatz^[h] (n+2^(pares n h)*z)=1+3^(h-pares n h)*z := by
  cases h with
  | zero => simp at hit;omega
  | succ h =>
    let x := collatz^[h] n
    rw [iterate_succ_apply'] at hit
    change collatz x=1 at hit
    have par : x%2=0 := by unfold collatz at hit;split at hit <;> omega
    have cnt : pares n (h+1)=pares n h+1 := by rw [pares_succ,if_pos par]
    rw [cnt,iterate_succ_apply',protected_lift]
    change collatz (x+2*3^(h-pares n h)*z)=_
    have ev : (x+2*3^(h-pares n h)*z)%2=0 := by rw [Nat.mul_assoc];omega
    have le := halves_le n h
    simp only [collatz,if_pos ev,if_pos par] at hit ⊢
    rw [show h+1-(pares n h+1)=h-pares n h by omega,Nat.mul_assoc]
    omega

#print axioms first_lift
end TargetIntervals
