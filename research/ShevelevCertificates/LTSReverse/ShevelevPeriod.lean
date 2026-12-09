import LTSReverse.ShevelevCount

namespace Shevelev
open Function

private theorem step_lower (v : ℕ) : 2^digit v*v ≤ 3*R v+1 := by
  unfold R digit; split_ifs <;> norm_num <;> omega

theorem upper_slope (d v B : ℕ) (large : ∀ i, B ≤ R^[i] v) :
    B^d*2^exponent d v*v ≤ (3*B+1)^d*R^[d] v := by
  induction d generalizing v with
  | zero => simp [exponent]
  | succ d ih =>
    have step : B*(2^digit v*v) ≤ (3*B+1)*R v := by
      have h := Nat.mul_le_mul_left B (step_lower v)
      have h' : B ≤ R v := large 1
      nlinarith only [h,h']
    have nxt := ih (R v) (fun i => by simpa only [iterate_succ_apply] using large (i+1))
    rw [iterate_succ_apply,exponent,pow_succ B,pow_succ (3*B+1),Nat.pow_add]
    calc
      _ = (B^d*2^exponent d (R v))*(B*(2^digit v*v)) := by ring
      _ ≤ (B^d*2^exponent d (R v))*((3*B+1)*R v) := Nat.mul_le_mul_left _ step
      _ = (3*B+1)*(B^d*2^exponent d (R v)*R v) := by ring
      _ ≤ (3*B+1)*((3*B+1)^d*R^[d] (R v)) := Nat.mul_le_mul_left _ nxt
      _ = _ := by ring

/-- Farey-neighbor test after a verified lower bound on all cycle elements.
The fraction 301994/190537 was identified in PR 169961. -/
theorem period_gap {v d : ℕ} (hd : 0<d) (cyc : R^[d] v=v)
    (large : ∀ i, 10^10 ≤ R^[i] v) : 190537 ≤ d := by
  let e := exponent d v
  let B : ℕ := 10^10
  have pos : 0<v := by have := large 0; change 10^10 ≤ v at this; omega
  have low := affine_bound d v
  rw [cyc] at low
  have lo : 3^d ≤ 2^e := (mul_le_mul_iff_left₀ pos).mp low
  have upper := upper_slope d v B large
  rw [cyc] at upper
  have hi : B^d*2^e ≤ (3*B+1)^d := (mul_le_mul_iff_left₀ pos).mp upper
  have num1 : (2:ℕ)^176251<3^111202 := by decide +kernel
  have num2 : (3*B+1)^79335 < B^79335*2^125743 := by decide +kernel
  have left : 176251*d < e*111202 := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp
    calc
      2^(176251*d) = (2^176251)^d := pow_mul .. 
      _ < (3^111202)^d := Nat.pow_lt_pow_left num1 (by omega)
      _ = (3^d)^111202 := by rw [←pow_mul,←pow_mul,Nat.mul_comm d]
      _ ≤ (2^e)^111202 := Nat.pow_le_pow_left lo _
      _ = 2^(e*111202) := (pow_mul ..).symm
  have right : e*79335 < 125743*d := by
    by_contra! h
    have le : (B^79335*2^125743)^d ≤ (B^d*2^e)^79335 := by
      calc
        _ = B^(79335*d)*2^(125743*d) := by
          rw [mul_pow, pow_mul B 79335 d, pow_mul 2 125743 d]
        _ ≤ B^(79335*d)*2^(e*79335) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
        _ = _ := by
          rw [Nat.mul_comm 79335 d,pow_mul B d 79335,pow_mul 2 e 79335,mul_pow]
    have no := le.trans (Nat.pow_le_pow_left hi 79335)
    have eq : ((3*B+1)^d)^79335 = ((3*B+1)^79335)^d := by
      rw [←pow_mul (3*B+1) d 79335,Nat.mul_comm d,pow_mul]
    rw [eq] at no
    exact (Nat.pow_lt_pow_left num2 (by omega)).not_ge no
  have h1 := Nat.mul_le_mul_left 79335 (Nat.succ_le_of_lt left)
  have h2 := Nat.mul_le_mul_left 111202 (Nat.succ_le_of_lt right)
  omega

theorem cycle_not_zero {v d} (hv : 0<v) (hd : 0<d) (cyc : R^[d] v=v) :
    ¬ Reaches R 0 v := by
  rintro ⟨k,hk⟩
  have rep (t : ℕ) : R^[d*t] v=v := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,iterate_add_apply,cyc,ih]
  have zero (t : ℕ) : R^[t] 0=0 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply',ih]; rfl
  have hle : k ≤ d*k := Nat.le_mul_of_pos_left k hd
  have h := rep k
  rw [← Nat.sub_add_cancel hle,iterate_add_apply,hk,zero] at h
  omega

end Shevelev
#print axioms Shevelev.period_gap
