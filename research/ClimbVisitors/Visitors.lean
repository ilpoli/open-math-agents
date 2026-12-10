import Mathlib

/-! Visitors to all-odd shortcut prefixes in a unit ternary residue class.
The dyadic run, signed suffix lift and positive target pullback come from the earlier
Collatz research modules ShortenedRun, OddRayLift and InversePrecision. -/

namespace ClimbVisitors
open Function

def shortcut (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + oddCount k (shortcut n)

theorem oddCount_add (p H m : ℕ) :
    oddCount (p+H) m = oddCount p m + oddCount H ((shortcut^[p]) m) := by
  induction p generalizing m with
  | zero => simp [oddCount]
  | succ p ih =>
    rw [Nat.succ_add, oddCount, ih, oddCount, iterate_succ_apply, Nat.add_assoc]

theorem oddCount_le_clock (k n : ℕ) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [oddCount]
    have := ih (shortcut n)
    split <;> omega

theorem run_from_cofactor (k q : ℕ) (hq : 0 < q) :
    (shortcut^[k]) (2 ^ k * q - 1) = 3 ^ k * q - 1 := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hp := Nat.mul_pos (Nat.pow_pos (by decide : 0 < (2 : ℕ)) : 0 < 2 ^ k) hq
    have h2 : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ]; ring
    have hs : shortcut (2 ^ (k + 1) * q - 1) = 2 ^ k * (3 * q) - 1 := by
      rw [h2, show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ring]
      unfold shortcut
      split <;> omega
    rw [iterate_succ_apply, hs, ih (3*q) (by omega), pow_succ]
    congr 1
    ring

theorem pullback_positive_target (k m y q : ℕ) (hy : 0 < y)
    (h : (shortcut^[k]) m = y + 3^(oddCount k m)*q) :
    ∃ b : ℕ, 0 < b ∧ m = b + 2^k*q ∧ (shortcut^[k]) b = y ∧
      oddCount k b = oddCount k m := by
  induction k generalizing m q with
  | zero => exact ⟨y, hy, by simpa [oddCount] using h, rfl, rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply, oddCount] at h
    have pad : 2^(k+1)*q = 2*(2^k*q) := by rw [pow_succ]; ring
    by_cases he : m%2=0
    · simp only [he, ite_true, zero_add] at h
      obtain ⟨b, hb, hs, ht, ha⟩ := ih (shortcut m) q h
      have hm : shortcut m = m/2 := by simp [shortcut, he]
      have hstep : shortcut (2*b) = b := by simp [shortcut]
      exact ⟨2*b, by omega, by rw [pad]; omega,
        by rw [iterate_succ_apply, hstep, ht], by simp [oddCount, hstep, he, ha]⟩
    · simp only [he, ite_false, pow_add, pow_one] at h
      rw [show 3*3^oddCount k (shortcut m)*q = 3^oddCount k (shortcut m)*(3*q) by ring] at h
      obtain ⟨b, hb, hs, ht, ha⟩ := ih (shortcut m) (3*q) h
      have hm : shortcut m = (3*m+1)/2 := by simp [shortcut, he]
      rw [show 2^k*(3*q) = 3*(2^k*q) by ring] at hs
      let s := m-2*(2^k*q)
      have hpos : 0<s := by dsimp [s]; omega
      have hval : m=s+2^(k+1)*q := by rw [pad]; dsimp [s]; omega
      have ho : s%2 ≠ 0 := by dsimp [s]; omega
      have hstep : shortcut s = b := by simp only [shortcut, ho, ite_false]; dsimp [s]; omega
      exact ⟨s, hpos, hval, by rw [iterate_succ_apply, hstep, ht],
        by simp only [oddCount, he, ho, ite_false, hstep, ha]⟩

private theorem signed_lift (k m b q : ℕ) (hb : 0<b)
    (hit : (shortcut^[k]) m+b=3^oddCount k m*q) :
    ∃ c, 0<c ∧ c≤2^(k-oddCount k m)*b ∧ (c=1 → b=1 ∧ k=oddCount k m) ∧
      m+c=2^k*q := by
  induction k generalizing m q with
  | zero => exact ⟨b,hb,by simp [oddCount],fun h ↦ ⟨h,rfl⟩,by simpa [oddCount] using hit⟩
  | succ k ih =>
    let o := oddCount k (shortcut m)
    have ho : o≤k := oddCount_le_clock ..
    by_cases par : m%2=0
    · have hn : oddCount (k+1) m=o := by simp [oddCount,par,o]
      obtain ⟨c,hc,le,_,eq⟩ := ih (shortcut m) q (by simpa only [iterate_succ_apply,hn] using hit)
      have hm : 2*shortcut m=m := by simp [shortcut,par]; omega
      refine ⟨2*c,by omega,?_,by omega,?_⟩
      · rw [hn,show k+1-o=(k-o)+1 by omega,pow_succ]
        exact (Nat.mul_le_mul_left 2 le).trans_eq (by ring)
      · rw [pow_succ,show 2^k*2*q=2*(2^k*q) by ring,← eq]; omega
    · have hn : oddCount (k+1) m=o+1 := by simp [oddCount,par,o,Nat.add_comm]
      obtain ⟨u,hu,le,one,eq⟩ := ih (shortcut m) (3*q) (by
        simpa only [iterate_succ_apply,hn,pow_succ,Nat.mul_assoc] using hit)
      have hm : 2*shortcut m=3*m+1 := by simp [shortcut,par]; omega
      have sum : shortcut m+u=3*(2^k*q) := eq.trans (by ring)
      let c := (2*u+1)/3
      have edge : 3*c=2*u+1 := by dsimp [c]; omega
      refine ⟨c,by omega,?_,?_,?_⟩
      · rw [hn,Nat.add_sub_add_right]; exact (show c≤u by omega).trans le
      · intro hc
        obtain ⟨hb,he⟩ := one (by omega)
        exact ⟨hb,by change k=o at he; omega⟩
      · rw [pow_succ,show 2^k*2*q=2*(2^k*q) by ring]; omega

private theorem align (k m u : ℕ) (hit : (shortcut^[k]) m+1=3^k*u) :
    let e := k-oddCount k m
    ∃ c, 1 ≤ c ∧ c ≤ 2^e ∧ m+c=3^e*(2^k*u) := by
  let a := oddCount k m
  let e := k-a
  have split : k=a+e := by have := oddCount_le_clock k m; dsimp [a,e]; omega
  obtain ⟨c,pos,cap,_,eq⟩ := signed_lift k m 1 (3^e*u) (by decide) (by
    rw [hit,show 3^k=3^a*3^e by rw [← pow_add,← split],Nat.mul_assoc])
  exact ⟨c,pos,by simpa only [Nat.mul_one] using cap,eq.trans (by ring)⟩

private theorem shifted_gain (k m : ℕ) :
    3^(oddCount k m)*(m+1) ≤ 2^k*((shortcut^[k]) m+1) := by
  induction k generalizing m with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [iterate_succ_apply,oddCount,pow_succ]
    have h := Nat.mul_le_mul_left 2 (ih (shortcut m))
    by_cases par : m%2=0
    · rw [if_pos par,zero_add]
      have edge : m+1 ≤ 2*(shortcut m+1) := by simp [shortcut,par]; omega
      nlinarith only [h,Nat.mul_le_mul_left (3^oddCount k (shortcut m)) edge]
    · rw [if_neg par,show 1+oddCount k (shortcut m)=oddCount k (shortcut m)+1 by omega,pow_succ]
      have edge : 3*(m+1)=2*(shortcut m+1) := by simp [shortcut,par]; omega
      nlinarith only [h,congrArg (fun z => 3^oddCount k (shortcut m)*z) edge]

/-- Every smaller visitor to date j of the climb spends more than j+D odd
departures. Even steps and the visitor's starting congruence are unrestricted. -/
theorem visitor_delay {n D j u m k : ℕ}
    (unit : 3^D ∣ n-1) (run : n+1=2^j*u) (smaller : m<n)
    (hit : (shortcut^[k]) m+1=3^j*u) : j+D < oddCount k m := by
  by_contra! budget
  by_cases early : k ≤ j
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le early
    have H : (shortcut^[k]) m+1=3^k*(3^s*u) := by rw [hit,pow_add]; ring
    obtain ⟨c,_,cap,eq⟩ := align k m _ H
    let e := k-oddCount k m
    have cp : c ≤ 3^e := cap.trans (Nat.pow_le_pow_left (by decide) _)
    have slope : n+1 ≤ 2^k*(3^s*u) := by
      rw [run,pow_add,Nat.mul_assoc]
      gcongr; decide
    have le := Nat.mul_le_mul_left (3^e) slope
    have one : 1 ≤ 3^e := Nat.one_le_pow _ _ (by decide)
    have size := Nat.mul_le_mul_right n one
    change m+c=3^e*(2^k*(3^s*u)) at eq
    rw [←eq,Nat.mul_add,Nat.mul_one] at le
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show j≤k by omega)
  have kt : k=l+j := by omega
  let v := (shortcut^[l]) m
  have suf : (shortcut^[j]) v+1=3^j*u := by
    simpa only [kt,Nat.add_comm l j,iterate_add_apply,v] using hit
  let e := j-oddCount j v
  obtain ⟨c,hc,hcap,eq⟩ := align j v u suf
  change v+c=3^e*(2^j*u) at eq
  rw [←run] at eq
  have cp : c ≤ 3^e := hcap.trans (Nat.pow_le_pow_left (by decide) _)
  let a := oddCount l m
  have ab : a ≤ e+D := by
    rw [kt,oddCount_add] at budget
    have := oddCount_le_clock j v
    dsimp [e,a,v] at *
    omega
  let b := 2*3^e-c
  have powpos : 0<3^e := by positivity
  have bpos : 0<b := by dsimp [b]; omega
  have bc : b+c=2*3^e := by dsimp [b]; omega
  obtain ⟨t,ht⟩ := unit
  let q := 3^(e+D-a)*t
  have scale : 3^a*q=3^e*(n-1) := by
    dsimp [q]
    rw [ht,←Nat.mul_assoc,←pow_add,show a+(e+D-a)=e+D by omega,pow_add,Nat.mul_assoc]
  have vn : v=b+3^a*q := by
    rw [scale]
    have nn : n+1=(n-1)+2 := by omega
    rw [nn,Nat.mul_add] at eq
    omega
  obtain ⟨r,rpos,src,endpoint,count⟩ := pullback_positive_target l m b q bpos vn
  have gain := shifted_gain l r
  rw [endpoint,count] at gain
  change 3^a*(r+1) ≤ 2^l*(b+1) at gain
  have top : b+1 ≤ 2*3^e := by omega
  have gain1 := Nat.mul_le_mul_left (2^l) top
  have gain2 := Nat.mul_le_mul_left (3^a) (show 2≤r+1 by omega)
  have gain3 : 3^a ≤ 2^l*3^e := by nlinarith only [gain,gain1,gain2]
  have lo : 3^a*(n-1) ≤ 3^a*(2^l*q) := by
    calc
      _ ≤ (2^l*3^e)*(n-1) := Nat.mul_le_mul_right _ gain3
      _ = 3^a*(2^l*q) := by rw [Nat.mul_assoc,←scale]; ring
  have small := Nat.le_of_mul_le_mul_left lo (by positivity)
  omega

/-- A concrete size bound on a witness in the surviving class (31 mod 32, 1 mod 9).
All odd sites through date H are protected, including those after the first doubling. -/
theorem witnesses (H D : ℕ) : ∃ n : ℕ,
    2^(H+5) ≤ n+1 ∧ n+1 < 2^(H+5)*3^(D+2) ∧ n%32=31 ∧ n%9=1 ∧
    ∀ j ≤ H, n ≤ (shortcut^[j]) n ∧ ((shortcut^[j]) n)%2=1 ∧
      ∀ m < n, ∀ k, (shortcut^[k]) m = (shortcut^[j]) n → j+D < oddCount k m := by
  let A := 2^(H+5)
  let C := 3^(D+2)
  have cop : Nat.Coprime A C := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let v := Nat.chineseRemainder cop 0 2
  have dv : A ∣ v.val := Nat.modEq_zero_iff_dvd.mp v.property.1
  have tern : C ∣ v.val-2 := v.property.2.symm.dvd'
  have nine : v.val ≡ 2 [MOD 9] := v.property.2.of_dvd (pow_dvd_pow 3 (show 2≤D+2 by omega))
  change v.val%9=2%9 at nine
  have pos : 0<v.val := by omega
  have small := Nat.le_of_dvd pos dv
  have upper := Nat.chineseRemainder_lt_mul cop 0 2 (show A≠0 by dsimp [A]; positivity)
      (show C≠0 by dsimp [C]; positivity)
  have m32 : 32 ∣ v.val := (pow_dvd_pow 2 (show 5≤H+5 by omega)).trans dv
  have eq32 := Nat.mod_eq_zero_of_dvd m32
  let n := v.val-1
  have nv : n+1 = v.val := by dsimp [n]; omega
  have hD : 3^D ∣ n-1 := by
    rw [show n-1=v.val-2 by dsimp [n]; omega]
    exact (pow_dvd_pow 3 (by omega : D≤D+2)).trans tern
  refine ⟨n,nv ▸ small,nv ▸ upper,by dsimp [n]; omega,by dsimp [n]; omega,?_⟩
  intro j hj
  obtain ⟨u,hu⟩ := (show 2^(j+1) ∣ v.val from (pow_dvd_pow 2 (by omega : j+1≤H+5)).trans dv)
  have run : n+1=2^j*(2*u) := by rw [nv,hu,pow_succ]; ring
  have hu' : 0<2*u := by by_contra! h; simp [show u=0 by omega] at hu; omega
  have dest : (shortcut^[j]) n+1 = 3^j*(2*u) := by
    have Hrun := run_from_cofactor j (2*u) hu'
    rw [←run,Nat.add_sub_cancel] at Hrun
    have prod : 0<3^j*(2*u) := Nat.mul_pos (by positivity) hu'
    omega
  have cmp : 2^j*(2*u) ≤ 3^j*(2*u) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j)
  have par : (3^j*(2*u))%2=0 := by rw [show 3^j*(2*u)=2*(3^j*u) by ring]; omega
  exact ⟨by omega,by omega,fun m hm k hk => visitor_delay hD run hm (hk ▸ dest)⟩

#print axioms visitor_delay
#print axioms witnesses
end ClimbVisitors
