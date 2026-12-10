import ExtraClock
import Survivor

namespace TwoRunClock.Sieve
open Function

/-- The first climb length can be held fixed while both the second climb
length and the lower bound on excess odd departures grow arbitrarily. -/
theorem delay_family (k d r : ℕ) (hk : 9≤k) :
    ∃ n : ℕ, n%4608=3583 ∧ n < 2^(k+r+1)*3^(d+2) ∧
      (∀ i<k, ((T^[i]) n)%2≠0) ∧ ((T^[k]) n)%2=0 ∧
      (∀ s<r, ((T^[k+1+s]) n)%2≠0) ∧
      ∀ i≤k+1+r, ∀ m < n, ∀ j, (T^[j]) m=(T^[i]) n →
        Replay.odds i n+d < Replay.odds j m := by
  let A := 2^(r+1)
  let B := 3^(d+2)
  have ap : 0<A := by dsimp [A]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  have cA : Nat.Coprime (3^k) A := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have cB : Nat.Coprime (2^k) B := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have cop : Nat.Coprime A B := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_of_coprime (A-1) cA (by omega)
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_of_coprime 2 cB (by omega)
  let u := Nat.chineseRemainder cop a b
  have xa : 3^k*u.val ≡ A-1 [MOD A] := (u.property.1.mul_left (3^k)).trans ha
  have xb : 2^k*u.val ≡ 2 [MOD B] := (u.property.2.mul_left (2^k)).trans hb
  have hdiv : A ∣ 3^k*u.val+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hh := xa.add_right 1
    rw [show A-1+1=A by omega] at hh
    exact hh.trans (dvd_refl A).modEq_zero_nat
  have nine : 9 ∣ B := Nat.pow_dvd_pow 3 (show 2≤d+2 by omega)
  have nineU := xb.of_dvd nine
  change (2^k*u.val)%9=2%9 at nineU
  have uPos : 0<u.val := by
    by_contra! h
    have hz : u.val=0 := by omega
    rw [hz,Nat.mul_zero] at nineU
    contradiction
  let n := 2^k*u.val-1
  have hnu : n+1=2^k*u.val := Nat.sub_add_cancel (Nat.mul_pos (by positivity) uPos)
  have hd : 512 ∣ n+1 := by
    rw [hnu]
    exact (Nat.pow_dvd_pow 2 hk).trans (dvd_mul_right _ _)
  have nd := Nat.mod_eq_zero_of_dvd hd
  have rem : n%4608=3583 := by omega
  have usz := Nat.chineseRemainder_lt_mul cop a b (by omega) (by omega)
  have upper : n<2^(k+r+1)*3^(d+2) := by
    have le := Nat.mul_lt_mul_of_pos_left usz (show 0<2^k by positivity)
    change 2^k*u.val<2^k*(A*B) at le
    rw [←hnu] at le
    have eq : 2^k*(A*B)=2^(k+r+1)*3^(d+2) := by
      dsimp [A,B]; rw [Nat.add_assoc,pow_add]; ring
    omega
  have hd2 : 2 ∣ A := by dsimp [A]; rw [pow_succ]; exact dvd_mul_left _ _
  have odd := Nat.mod_eq_zero_of_dvd (hd2.trans hdiv)
  obtain ⟨w,hw⟩ := hdiv
  change 3^k*u.val+1=2^(r+1)*w at hw
  have hwp : 0<w := by cases w <;> simp_all
  have peak := run k u.val uPos
  change (T^[k]) n=3^k*u.val-1 at peak
  have pos : 0<3^k*u.val := by positivity
  have turn : ((T^[k]) n)%2=0 := by rw [peak]; omega
  have second : (T^[k+1]) n+1=2^r*w := by
    rw [iterate_succ_apply',peak]
    unfold T
    rw [if_pos (show (3^k*u.val-1)%2=0 by omega)]
    rw [pow_succ (2:ℕ) r,show 2^r*2*w=2*(2^r*w) by ring] at hw
    omega
  have climb := first_odd uPos hnu
  have rise : ∀ s<r, ((T^[k+1+s]) n)%2≠0 := by
    intro s hs
    rw [Nat.add_comm (k+1) s,iterate_add_apply]
    exact first_odd hwp second s hs
  have tern : 3^d ∣ n-1 := by
    have hh := xb.symm.dvd'
    rw [←hnu,show n+1-2=n-1 by omega] at hh
    exact (Nat.pow_dvd_pow 3 (show d≤d+2 by omega)).trans hh
  have count : Replay.odds (k+1+r) n = k+r := by
    rw [Replay.odds_add,Replay.odds_add,Replay.odds_pure k n climb,
      Replay.odds_pure r _ (fun i hi => by
        simpa only [←iterate_add_apply,Nat.add_comm i (k+1)] using rise i hi)]
    simp [Replay.odds,turn]
  refine ⟨n,rem,upper,climb,turn,rise,?_⟩
  intro i hi m hm j hit
  let p := k+1+r-i
  have tot : i+p=k+1+r := by dsimp [p]; omega
  have finalHit : (T^[j+p]) m=(T^[k+1+r]) n := by
    rw [Nat.add_comm j p,iterate_add_apply,hit,←iterate_add_apply,Nat.add_comm p i,tot]
  have late := Replay.odd_delay (show 2≤k by omega) climb turn rise tern hm finalHit
  rw [←count,←tot,Replay.odds_add,Replay.odds_add,hit] at late
  omega

#print axioms delay_family
end TwoRunClock.Sieve
