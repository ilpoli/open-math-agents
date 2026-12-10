import PositiveReplay
import ExitCriterion

/-! Terminating targets that have smaller ancestors, all of high odd cost. -/
namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Sieve TwoRunClock.Replay

private theorem ternary_power (k : ℕ) : (3:ℕ)^(k+1) ∣ 2^(3^k)+1 := by
  suffices hi : (3:ℤ)^(k+1) ∣ (2:ℤ)^(3^k)+1 by exact_mod_cast hi
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    let u : ℤ := 3^k*v
    have e : (2:ℤ)^(3^k)=3*u-1 := by dsimp [u]; rw [pow_succ] at hv; linarith
    refine ⟨v*(3*u^2-3*u+1),?_⟩
    rw [pow_succ (3:ℕ) k,pow_mul,e,pow_succ (3:ℤ) (k+1),pow_succ (3:ℤ) k]
    dsimp [u]; ring

theorem halvings (h n : ℕ) : (T^[h]) (2^h*n)=n := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [iterate_succ_apply,pow_succ',mul_assoc]
    simpa [T] using ih

theorem power_target (K : ℕ) :
    ∃ h : ℕ, 2 < 2^h ∧
      (∃ m j : ℕ, 0 < m ∧ m < 2^h ∧ m%3≠0 ∧ (T^[j]) m=2^h) ∧
      ∀ m < 2^h, m%3≠0 → ∀ j, (T^[j]) m=2^h → K < odds j m := by
  let e : ℕ := 3^K
  let s := 2*(e+1)
  let h := e*(3^s-1)
  let y : ℕ := 2^h
  have ep : 0 < e := by dsimp [e]; positivity
  have s2 : 2 ≤ s := by dsimp [s]; omega
  have large : 9 ≤ 3^s := Nat.pow_le_pow_right (by decide : 0<3) s2
  have h2 : 2 ≤ h := by have := Nat.le_mul_of_pos_left (3^s-1) ep; dsimp [h]; omega
  have yp : 2 < y := by
    have := Nat.pow_le_pow_right (by decide : 0<2) h2
    change 2 < 2^h; omega
  have idx : 3^(K+s)=e+h := by
    dsimp [e,h]; rw [pow_add]
    have := Nat.sub_add_cancel (by omega : 1≤3^s)
    nlinarith only [congrArg (·*(3^K)) this]
  have target : 3^(K+s+1) ∣ 2^e*y+1 := by
    have hw := ternary_power (K+s)
    rwa [idx,pow_add (2:ℕ) e h] at hw
  have coarse : 3^(K+1) ∣ 2^e*y+1 := (Nat.pow_dvd_pow _ (by omega)).trans target
  have base : 3^(K+1) ∣ 2^e+1 := ternary_power K
  have diff : 3^(K+1) ∣ 2^e*(y-1) := by
    have id : 2^e*y+1=(2^e+1)+2^e*(y-1) := by
      have eq := Nat.sub_add_cancel (by omega : 1≤y)
      nlinarith only [congrArg (2^e * ·) eq]
    rw [id] at coarse
    exact (Nat.dvd_add_right base).mp coarse
  have cop : Nat.Coprime (3^(K+1)) (2^e) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left diff
  have shape : y=1+3^(K+1)*t := by omega
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow 3 (show s+1≤K+s+1 by omega)).trans target
  have wp : 0<w := by by_contra! hz; rw [show w=0 by omega,mul_zero] at hw; omega
  have ew : 2^e*y+1=3^s*(3*w) := by simpa [pow_succ,mul_assoc] using hw
  let m := 2^s*(3*w)-1
  have mpos : 0 < m := by
    have := Nat.le_mul_of_pos_left (3*w) (by positivity : 0<2^s)
    dsimp [m]; omega
  have me : m+1=2^s*(3*w) := by dsimp only [m] at mpos ⊢; omega
  have mu : m%3≠0 := by rw [show 2^s*(3*w)=3*(2^s*w) by ring] at me; omega
  have gain : 2^(e+1)*2^s≤3^s := by
    dsimp [s]; rw [←pow_add,show e+1+2*(e+1)=3*(e+1) by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^3≤3^2) _
  have lt : m < y := by
    have lhs := Nat.mul_le_mul_right (3*w) gain
    rw [mul_assoc,←me,←ew,pow_succ] at lhs
    by_contra! bad
    have more := Nat.mul_le_mul_left (2^e*2) (show y+1 ≤ m+1 by omega)
    nlinarith only [lhs,more,pow_pos (by decide : 0<2) e]
  refine ⟨h,yp,⟨m,e+s,mpos,lt,mu,?_⟩,?_⟩
  · rw [iterate_add_apply T e s,show (T^[s]) m=3^s*(3*w)-1 from run s _ (by omega),
      ←ew,Nat.add_sub_cancel,halvings]
  · change ∀ m < y, m%3≠0 → ∀ j, (T^[j]) m=y → K < odds j m
    rw [shape]
    exact fun m hm hu j hit => odd_floor (by decide : 0<1) (fun b _ bp _ _ => bp) K t m j hu hm hit

#print axioms power_target
end TernaryAncestors
