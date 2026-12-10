import ExtraClock
import ExitCriterion

namespace TwoRunClock.Sieve
open Function Replay

/-- After two initial odd steps, shortening the second climb can produce a
coprime source below the original seed, even for an arbitrarily long climb. -/
theorem second_exit {u r v : ℕ} (hu : 0<u) (hr : 2≤r) (hv : 0<v)
    (shape : 9*u+1=2^(r+1)*v) (good : (3^r*v)%4=1) :
    ∃ b, 0<b ∧ b<4*u-1 ∧ b%3=2 ∧ 8*(b+1)=27*u+3 ∧
      (T^[r]) b=(T^[3+r+2]) (4*u-1) := by
  have scale : 9*u+1=2*(2^r*v) := by rw [shape,pow_succ]; ring
  have peak := run 2 u hu
  change (T^[2]) (4*u-1)=9*u-1 at peak
  have entry : (T^[3]) (4*u-1)=2^r*v-1 := by
    rw [show 3=2+1 by decide,iterate_succ_apply',peak]
    unfold T
    split <;> omega
  obtain ⟨b,hb,_,hc,sz,meet⟩ := good_exit_scaled hr hv good
  refine ⟨b,hb,by omega,hc,by omega,?_⟩
  rw [show 3+r+2=(r+2)+3 by omega,iterate_add_apply,entry]
  exact meet

private theorem peak_size (r : ℕ) (hr : 2≤r) : 2*2^r ≤ 3^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ 2,pow_succ 3]
    linarith only [ih,Nat.zero_le (3^r)]

private theorem before_second_halving {u r v d : ℕ} (hu : 0<u) (hr : 2≤r) (hv : 0<v)
    (shape : 9*u+1=2^(r+1)*v) (good : (3^r*v)%4=1) (tern : 3^d ∣ 4*u-1-1) :
    ∀ i≤3+r+1, ∀ m < 4*u-1, ∀ j, (T^[j]) m=(T^[i]) (4*u-1) →
      odds i (4*u-1)+d < odds j m := by
  let n := 4*u-1
  let L := 2+1+r
  have scale : 9*u+1=2*(2^r*v) := by rw [shape,pow_succ]; ring
  have first := run 2 u hu
  norm_num at first
  change (T^[2]) n=9*u-1 at first
  have hn : n+1=2^2*u := by dsimp [n]; omega
  have climb := first_odd hu hn
  have turn : ((T^[2]) n)%2=0 := by rw [first]; omega
  have entry : (T^[3]) n+1=2^r*v := by
    rw [show 3=2+1 by decide,iterate_succ_apply',first]; unfold T
    split <;> omega
  have rise : ∀ s<r, ((T^[2+1+s]) n)%2≠0 := by
    intro s hs
    rw [Nat.add_comm (2+1) s,iterate_add_apply]
    exact first_odd hv entry s hs
  have endstate : (T^[L]) n=3^r*v-1 := by
    have en : (T^[3]) n=2^r*v-1 := by omega
    change (T^[3+r]) n=_
    rw [Nat.add_comm 3 r,iterate_add_apply,en,run r v hv]
  have count : odds L n=2+r := by
    change odds ((2+1)+r) n=_
    rw [odds_add,odds_add 2 1,odds_pure 2 n climb,odds_pure r _ (fun i hi => by
      simpa only [←iterate_add_apply,Nat.add_comm i (2+1)] using rise i hi)]
    simpa [odds] using turn
  have even : ((T^[L]) n)%2=0 := by rw [endstate]; omega
  have countE : odds (L+1) n=2+r := by rw [odds_add,count]; simp [odds,even]
  have terminal : ∀ m < n, ∀ j, (T^[j]) m=(T^[L+1]) n → 2+r+d < odds j m := by
    intro m hm j hit
    have e : 2*((T^[L+1]) n)=(T^[L]) n := by
      rw [iterate_succ_apply']; simp only [T,even,if_true]; omega
    have size : 2*(2^r*v)≤3^r*v := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right v (peak_size r hr)
    have pos : 0<3^r*v := by positivity
    have eqn : n=4*u-1 := rfl
    cases j with
    | zero => change m=(T^[L+1]) n at hit; omega
    | succ j =>
      let a := (T^[j]) m
      rw [iterate_succ_apply'] at hit
      change T a=_ at hit
      have div3 : (3^r*v)%3=0 := by
        obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 1≤r by omega)
        rw [hl,pow_add,show 3^1=3 by decide,Nat.mul_assoc,Nat.mul_mod_right]
      have pe : a%2=0 := by
        by_contra h
        have pa : 2*T a=3*a+1 := by simp only [T,h,if_false]; omega
        omega
      have ea : 2*T a=a := by simp only [T,pe,if_true]; omega
      have back : (T^[j]) m=(T^[L]) n := by change a=_; omega
      have late := odd_delay (by decide : 2≤2) climb turn rise tern hm back
      rw [show j+1=j+1 by rfl,odds_add]
      exact lt_of_lt_of_le late (Nat.le_add_right _ _)
  change ∀ i≤L+1, ∀ m < n, ∀ j, (T^[j]) m=(T^[i]) n → odds i n+d < odds j m
  intro i hi m hm j hit
  let t := L+1-i
  have tot : i+t=L+1 := by dsimp [t,L]; omega
  have hit' : (T^[j+t]) m=(T^[L+1]) n := by
    rw [Nat.add_comm j t,iterate_add_apply,hit,←iterate_add_apply,Nat.add_comm t i,tot]
  have late := terminal m hm _ hit'
  rw [←countE,←tot,odds_add,odds_add,hit] at late
  omega

theorem member_1819 : 1819 ∈ CollatzOrbitIntersection.survivors := by decide

set_option maxHeartbeats 800000 in
/-- In a single survivor class, a new meeting of low odd cost is possible
exactly one date after the entire prefix protected against a given odd budget. -/
theorem sharp_transition (d r : ℕ) (hr : 6≤r) :
    ∃ n b, n%4608=1819 ∧ 0<b ∧ b<n ∧ b%3=2 ∧
      (∀ i≤3+r+1, ∀ m < n, ∀ j, (T^[j]) m=(T^[i]) n → odds i n+d < odds j m) ∧
      (T^[r]) b=(T^[3+r+2]) n := by
  let C := 2^(r+1)
  let A := C*4
  let B := 3^(d+2)
  have cp : 0<C := by dsimp [C]; positivity
  have ap : 0<A := by dsimp [A]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  have cA : Nat.Coprime 9 A := ((by decide : Nat.Coprime 9 2).pow_right _).mul_right
    (by decide : Nat.Coprime 9 4)
  have cB : Nat.Coprime 4 B := (by decide : Nat.Coprime 4 3).pow_right _
  have cop : Nat.Coprime A B := Nat.Coprime.mul_left
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _) cB
  have prod : 0<C*3^r := by positivity
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_of_coprime (C*3^r-1) cA (by omega)
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_of_coprime 2 cB (by omega)
  let u := Nat.chineseRemainder cop a b
  have xa : 9*u.val ≡ C*3^r-1 [MOD A] := (u.property.1.mul_left 9).trans ha
  have xb : 4*u.val ≡ 2 [MOD B] := (u.property.2.mul_left 4).trans hb
  have hh := xa.add_right 1
  rw [Nat.sub_add_cancel prod] at hh
  have CD : C ∣ A := dvd_mul_right _ _
  have divisible := (hh.of_dvd CD).trans ((dvd_mul_right C (3^r)).modEq_zero_nat)
  obtain ⟨v,eq⟩ := Nat.modEq_zero_iff_dvd.mp divisible
  have hv : 0<v := by cases v <;> simp_all
  rw [eq] at hh
  change (C*v)%(C*4)=(C*3^r)%(C*4) at hh
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hh
  have parity := Nat.eq_of_mul_eq_mul_left cp hh
  have gg : (3^r*v)%4=1 := by
    rw [Nat.mul_mod,parity,←Nat.mul_mod  (3^r) (3^r) 4,←mul_pow]
    simp [Nat.pow_mod]
  have m9 := xb.of_dvd (show 9 ∣ B from Nat.pow_dvd_pow 3 (show 2≤d+2 by omega))
  change (4*u.val)%9=2%9 at m9
  have hu : 0<u.val := by by_contra! h; omega
  have dn := (show 128 ∣ C from Nat.pow_dvd_pow 2 (show 7≤r+1 by omega)).trans
    (show C ∣ 9*u.val+1 from ⟨v,eq⟩)
  have md := Nat.mod_eq_zero_of_dvd dn
  have tern : 3^d ∣ 4*u.val-1-1 := by
    rw [Nat.sub_sub]
    exact (Nat.pow_dvd_pow 3 (show d≤d+2 by omega)).trans xb.symm.dvd'
  obtain ⟨z,hz,lt,unit,_,hit⟩ := second_exit hu (show 2≤r by omega) hv eq gg
  exact ⟨4*u.val-1,z,by omega,hz,lt,unit,before_second_halving hu (by omega) hv eq gg tern,hit⟩

theorem meeting_6427 (t : ℕ) :
    (T^[11]) (6427+18432*t)=(T^[6]) (5423+15552*t) := by
  obtain ⟨b,_,_,_,sz,hit⟩ := second_exit (u:=1607+4608*t) (r:=6) (v:=113+324*t)
    (by omega) (by decide) (by omega) (by norm_num; omega) (by norm_num; omega)
  have he : b=5423+15552*t := by omega
  rw [he,show 4*(1607+4608*t)-1=6427+18432*t by omega] at hit
  exact hit.symm

#print axioms meeting_6427
#print axioms second_exit
#print axioms sharp_transition
end TwoRunClock.Sieve
