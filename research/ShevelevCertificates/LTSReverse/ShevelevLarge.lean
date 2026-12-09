import LTSReverse.ShevelevClock
import LTSReverse.IntegerPowerBounds

namespace Shevelev
open Function OMA.S_oeis_a261690

private theorem power_bound (a q : ℕ) (h : q ≤ a) :
    (a-q)*(a+1)^q ≤ a^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq : q ≤ a := by omega
    have split : a-q=(a-(q+1))+1 := by omega
    have m : (a-(q+1))*(a+1) ≤ a*(a-q) := by rw [split]; nlinarith only [show a-(q+1) ≤ a by omega]
    calc
      _ = ((a-(q+1))*(a+1))*(a+1)^q := by rw [pow_succ]; ring
      _ ≤ (a*(a-q))*(a+1)^q := Nat.mul_le_mul_right _ m
      _ = a*((a-q)*(a+1)^q) := by ring
      _ ≤ a*a^(q+1) := Nat.mul_le_mul_left _ (ih hq)
      _ = _ := (pow_succ' a (q+1)).symm

private theorem upper_farey {b p q : ℕ} (pos : 0<b) (h : q<3*b)
    (test : (3*b)*3^q < (3*b-q)*2^p) : (3*b+1)^q < b^q*2^p := by
  apply (mul_lt_mul_iff_right₀ (show 0<3*b-q by omega)).mp
  calc
    _ ≤ (3*b)^(q+1) := power_bound _ _ h.le
    _ = b^q*((3*b)*3^q) := by rw [pow_succ,mul_pow]; ring
    _ < b^q*((3*b-q)*2^p) := Nat.mul_lt_mul_of_pos_left test (by positivity)
    _ = _ := by ring

private theorem lowerSlope {a b d e : ℕ} (hd : 0<d) (n1 : (2:ℕ)^a < 3^b) (lo : 3^d ≤ 2^e) : a*d<e*b := by
  apply (pow_lt_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp
  calc
    2^(a*d) = (2^a)^d := pow_mul ..
    _ < (3^b)^d := Nat.pow_lt_pow_left n1 (by omega)
    _ = (3^d)^b := by rw [←pow_mul (3:ℕ) b d,Nat.mul_comm b d,pow_mul]
    _ ≤ (2^e)^b := Nat.pow_le_pow_left lo _
    _ = 2^(e*b) := (pow_mul ..).symm

private theorem upperSlope {a b d e B : ℕ} (hd : 0<d) (n2 : (3*B+1)^b < B^b*2^a) (hi : B^d*2^e ≤ (3*B+1)^d) : e*b<a*d := by
  by_contra! h
  have le : (B^b*2^a)^d ≤ (B^d*2^e)^b := calc
    _ = B^(b*d)*2^(a*d) := by rw [mul_pow,pow_mul B b d,pow_mul 2 a d]
    _ ≤ B^(b*d)*2^(e*b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
    _ = _ := by rw [Nat.mul_comm b d,pow_mul B d b,pow_mul 2 e b,mul_pow]
  have no := le.trans (Nat.pow_le_pow_left hi b)
  have eq : ((3*B+1)^d)^b = ((3*B+1)^b)^d := by
    rw [←pow_mul (3*B+1) d b,Nat.mul_comm d,pow_mul]
  rw [eq] at no
  exact (Nat.pow_lt_pow_left n2 (by omega)).not_ge no

private theorem denominator {d e : ℕ} (left : 85137581*d<e*53715833)
    (right : e*10781274<17087915*d) : 64497107 ≤ d := by
  have h1 := Nat.mul_le_mul_left 10781274 (Nat.succ_le_of_lt left)
  have h2 := Nat.mul_le_mul_left 53715833 (Nat.succ_le_of_lt right)
  omega

private theorem remainder {k t d p : ℕ} (low : (2:ℕ)^k < 3^t) (gap : t ≤ d)
    (slope : 3^d ≤ 2^(p-d)) : k < p-d := by
  have m : (2:ℕ)^k < 2^(p-d) := lt_of_lt_of_le low ((Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) gap).trans slope)
  exact (pow_lt_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp m

private theorem add_steps {d p : ℕ} (a : 64497107 ≤ d) (b : 102225495 < p-d) : 166722603 ≤ p := by omega

/-- The arithmetic implication for the larger exhaustive integer search.
The finite first-descent premise here is explicit. -/
theorem period_large (base : ∀ v, v<10^15 → Reaches R 0 v)
    {p n : ℕ} (hp : 0<p) (hn : ¬3 ∣ n) (hbig : 4<n) (cycle : step^[p] n=n) :
    64497107 ≤ divisions p n ∧ 166722603 ≤ p := by
  let d := divisions p n
  let v := phase n
  let B : ℕ := 10^15
  have sm := raw_period_of_range (fun w hw => base w (by omega)) hp hn hbig cycle
  have hd : 0<d := by dsimp [d]; omega
  have positive : 0<v := phase_pos hn hbig
  have cyc : R^[d] v=v := by simpa only [cycle] using (phase_iter p n hn).symm
  have large (i : ℕ) : B ≤ R^[i] v := by
    by_contra! h
    obtain ⟨k,hk⟩ := base _ h
    exact cycle_not_zero positive hd cyc ⟨k+i,by rwa [iterate_add_apply]⟩
  let e := exponent d v
  have lo : 3^d ≤ 2^e := by
    have h := affine_bound d v
    rw [cyc] at h; exact (mul_le_mul_iff_left₀ positive).mp h
  have hi : B^d*2^e ≤ (3*B+1)^d := by
    have h := upper_slope d v B large
    rw [cyc] at h; exact (mul_le_mul_iff_left₀ positive).mp h
  have n1 : (2:ℕ)^85137581 < 3^53715833 := by
    exact IntegerPowerBounds.unscaled_lt 2 85137581 3 53715833 (by decide +kernel)
  have n2 : (3*B+1)^10781274 < B^10781274*2^17087915 :=
    upper_farey (by decide) (by decide) (IntegerPowerBounds.scaled_lt (3*B) 3 10781274 (3*B-10781274) 2 17087915 (by decide +kernel))
  have left := lowerSlope hd n1 lo
  have right := upperSlope hd n2 hi
  have gap := denominator left right
  have rhs := raw_slope p n
  rw [cycle] at rhs
  have slope : 3^d ≤ 2^(p-d) := (mul_le_mul_iff_left₀ (by omega : 0<n)).mp rhs
  have low : (2:ℕ)^102225495 < 3^64497107 := by
    exact IntegerPowerBounds.unscaled_lt 2 102225495 3 64497107 (by decide +kernel)
  exact ⟨gap,add_steps gap (remainder low gap slope)⟩

end Shevelev
#print axioms Shevelev.period_large
