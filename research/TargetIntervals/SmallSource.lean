import Scales
import PowerTargets

/-! Terminating targets near 1 modulo a ternary power with a unit ancestor
smaller by any prescribed multiplicative factor. -/
namespace TargetIntervals
open Function TwoRunClock TwoRunClock.Sieve TwoRunClock.Replay TernaryAncestors

private theorem near_minus_one (k N : ℕ) :
    ∃ e ≥ N, 3^(k+1) ∣ (2:ℕ)^e+1 := by
  obtain ⟨e,he,d⟩ := AlpacasGarner.dos_genera_grande k (-1) (by decide) N
  simp only [sub_neg_eq_add] at d
  exact ⟨e,he,by exact_mod_cast d⟩

theorem cheap_source (K C : ℕ) (cp : 0 < C) :
    ∃ h t m j : ℕ, 2 < 2^h ∧ 2^h = 1+3^(K+1)*t ∧ 0 < m ∧ m%3 ≠ 0 ∧ m%2 = 1 ∧
      C*m < 2^h ∧ (T^[j]) m=2^h := by
  obtain ⟨e,ep,base⟩ := near_minus_one K 1
  let k := e+C+K+2
  let s := 2*k
  obtain ⟨v,hv,full⟩ := near_minus_one s (e+2)
  let h := v-e
  let y := 2^h
  have eh : e+h=v := by dsimp [h];omega
  have prod : 2^v=2^e*y := by dsimp [y];rw [←pow_add,eh]
  rw [prod] at full
  have yb : 2 < y := Nat.lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide) (by dsimp [h];omega))
  have small := (Nat.pow_dvd_pow 3 (show K+1 ≤ s+1 by dsimp [s,k];omega)).trans full
  have dx : 3^(K+1) ∣ 2^e*(y-1) := by
    have eq : 2^e*y+1=(2^e+1)+2^e*(y-1) := by
      have hy := Nat.sub_add_cancel (by omega : 1 ≤ y)
      nlinarith only [congrArg (2^e*·) hy]
    exact (Nat.dvd_add_right base).mp (eq ▸ small)
  have cop : Nat.Coprime (3^(K+1)) (2^e) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left dx
  obtain ⟨w,hw⟩ := full
  have wp : 0 < w := by by_contra! hz;rw [show w=0 by omega,mul_zero] at hw;omega
  have ew : 2^e*y+1=3^s*(3*w) := by simpa [pow_succ,mul_assoc] using hw
  let m := 2^s*(3*w)-1
  have mp : 0 < m := by
    have := Nat.le_mul_of_pos_left (3*w) (by positivity : 0 < 2^s)
    dsimp [m];omega
  have me : m+1=2^s*(3*w) := by dsimp [m] at mp ⊢;omega
  have mu : m%3 ≠ 0 := by rw [show 2^s*(3*w)=3*(2^s*w) by ring] at me;omega
  have mo : m%2=1 := by
    have sp : 0 < s := by dsimp [s,k];omega
    obtain ⟨u,hu⟩ : ∃ u,s=u+1 := ⟨s-1,by omega⟩
    rw [hu,pow_succ',mul_assoc] at me;omega
  have amp : 2^e*C ≤ 2^k := by
    have := Nat.mul_le_mul_left (2^e) (Nat.lt_two_pow_self (n:=C)).le
    rw [←pow_add] at this
    exact this.trans (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega))
  have gain : 2^e*C*2^s ≤ 3^s := by
    apply (Nat.mul_le_mul_right (2^s) amp).trans
    dsimp only [s]; rw [←pow_add,show k+2*k=3*k by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) _
  have lt : C*m < y := by
    have lg := Nat.mul_le_mul_right (3*w) gain
    rw [mul_assoc,←me,←ew,mul_assoc] at lg
    by_contra! bad
    have more := Nat.mul_le_mul_left (2^e) (show y+1 ≤ C*(m+1) by nlinarith)
    have two := Nat.pow_le_pow_right (by decide : 0 < 2) ep
    rw [Nat.mul_add,Nat.mul_one] at more;omega
  refine ⟨h,t,m,e+s,yb,by change y=_;omega,mp,mu,mo,lt,?_⟩
  rw [iterate_add_apply T e s,show (T^[s]) m=3^s*(3*w)-1 from run s _ (by omega),
    ←ew,Nat.add_sub_cancel]
  exact halvings e y

#print axioms cheap_source
end TargetIntervals
