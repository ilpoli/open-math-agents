import InfiniteRise

/-! A sufficiently long odd rise pays for eighteen subsequent halvings. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Sieve

private theorem floor_iter (j n : ℕ) : n+1≤2^j*((T^[j]) n+1) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,iterate_succ_apply]
    have h : n+1≤2*(T n+1) := by unfold T; split <;> omega
    have mul := Nat.mul_le_mul_left 2 (ih (T n))
    rw [show 2^j*2*((T^[j]) (T n)+1)=2*(2^j*((T^[j]) (T n)+1)) by ring]
    exact h.trans mul

private theorem sufficient_gain (r : ℕ) (hr : 31≤r) : 2^18*2^r<3^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ (2:ℕ) r,pow_succ (3:ℕ) r,←mul_assoc]
    omega

theorem no_drop {r v : ℕ} (hr : 31≤r) (vp : 0<v) (i : ℕ) (clock : i≤r+18) :
    2^r*v-1 ≤ (T^[i]) (2^r*v-1) := by
  by_cases early : i≤r
  · have eq : r=i+(r-i) := by omega
    have pa : 0<2^(r-i)*v := by positivity
    have h := run i (2^(r-i)*v) pa
    rw [←mul_assoc,←pow_add,←eq] at h
    rw [h]
    have le := Nat.mul_le_mul_right (2^(r-i)*v) (Nat.pow_le_pow_left (by decide : 2≤3) i)
    rw [←mul_assoc,←pow_add,←eq] at le
    omega
  · let t := i-r
    have eq : i=t+r := by dsimp [t]; omega
    rw [eq,iterate_add_apply T t r,run r v vp]
    have pos : 0<3^r*v := by positivity
    have h := floor_iter t (3^r*v-1)
    rw [Nat.sub_add_cancel pos] at h
    have gain := Nat.mul_lt_mul_of_pos_right (sufficient_gain r hr) vp
    have lim := Nat.pow_le_pow_right (by decide : 0<2) (show t≤18 by omega)
    rw [mul_assoc] at gain
    by_contra! less
    have le : (T^[t]) (3^r*v-1)+1≤2^r*v := by omega
    have prod := Nat.mul_le_mul lim le
    omega

theorem both_excursions {n m H v : ℕ} (large : 29≤H) (vp : 0<v)
    (ybound : n ≤ (T^[9]) n) (shape : (T^[9]) n+1=2^(8+H)*v)
    (small : m=2^(H+2)*v-1)
    (early : ∀ i≤9, n ≤ (T^[i]) n) :
    (∀ i≤H+35, n ≤ (T^[i]) n) ∧ (∀ j≤H+20, m ≤ (T^[j]) m) := by
  constructor
  · intro i hi
    by_cases h : i≤9
    · exact early i h
    let t := i-9
    have eq : i=t+9 := by dsimp [t]; omega
    have en : (T^[9]) n=2^(8+H)*v-1 := by omega
    rw [eq,iterate_add_apply T t 9,en]
    rw [en] at ybound
    exact ybound.trans (no_drop (by omega) vp t (by omega))
  · intro j hj
    rw [small]; exact no_drop (by omega) vp j (by omega)

end CrestEntry
