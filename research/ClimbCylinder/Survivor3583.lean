import ClimbVisitor

/-! A synchronized smaller-source cylinder inside the long-climb survivor class. -/

namespace ClimbCylinder
open Function TwoRunClock TwoRunClock.Sieve

private theorem seed_class (k r E : ℕ) :
    ∃ u v : ℕ, 0<u ∧ v%2=1 ∧ 3^k*u+1=2^(r+1)*v ∧
      2^k*u ≡ 2 [MOD 3^(E+2)] := by
  let C := 2^(r+1)
  let A := C*2
  let B := 3^(E+2)
  have cp : 0<C := by dsimp [C]; positivity
  have cA : Nat.Coprime (3^k) A :=
    ((((by decide : Nat.Coprime 3 2).pow_left k).pow_right (r+1))).mul_right
      ((by decide : Nat.Coprime 3 2).pow_left k)
  have cB : Nat.Coprime (2^k) B := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have cop : Nat.Coprime A B := Nat.Coprime.mul_left
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
    ((by decide : Nat.Coprime 2 3).pow_right _)
  have bp : 0<B := by dsimp [B]; positivity
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_of_coprime (C-1) cA (by dsimp [A]; omega)
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_of_coprime 2 cB (by omega)
  let w := Nat.chineseRemainder cop a b
  have xa : 3^k*w.val ≡ C-1 [MOD A] := (w.property.1.mul_left _).trans ha
  have xb : 2^k*w.val ≡ 2 [MOD B] := (w.property.2.mul_left _).trans hb
  have h9 := xb.of_dvd (show 9 ∣ B from Nat.pow_dvd_pow 3 (show 2≤E+2 by omega))
  change (2^k*w.val)%9=2%9 at h9
  have hu : 0<w.val := by
    by_contra! h
    rw [show w.val=0 by omega,Nat.mul_zero] at h9
    contradiction
  have hh := xa.add_right 1
  rw [Nat.sub_add_cancel cp] at hh
  have div := (hh.of_dvd (show C ∣ A from dvd_mul_right _ _)).trans (dvd_refl C).modEq_zero_nat
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp div
  rw [hv] at hh
  change (C*v)%(C*2)=C%(C*2) at hh
  rw [Nat.mul_mod_mul_left,show C%(C*2)=C by exact Nat.mod_eq_of_lt (by omega)] at hh
  have odd : v%2=1 := Nat.eq_of_mul_eq_mul_left cp (by simpa using hh : C*(v%2)=C*1)
  exact ⟨w.val,v,hu,odd,hv,xb⟩

private theorem prefix_barrier {k r E u v : ℕ} (hk : 2≤k) (hu : 0<u) (hv : 0<v)
    (shape : 3^k*u+1=2^(r+1)*v) (tern : 3^E ∣ 2^k*u-1-1) :
    let n := 2^k*u-1
    ∀ i≤k+1+r, ∀ b<n, ∀ j, (T^[j]) b=(T^[i]) n →
      Replay.odds i n+E < Replay.odds j b := by
  let n := 2^k*u-1
  have hnu : n+1=2^k*u := Nat.sub_add_cancel (Nat.mul_pos (by positivity) hu)
  have peak := run k u hu
  change (T^[k]) n=3^k*u-1 at peak
  rw [pow_succ (2:ℕ) r,show 2^r*2*v=2*(2^r*v) by ring] at shape
  have turn : ((T^[k]) n)%2=0 := by rw [peak]; omega
  have second : (T^[k+1]) n+1=2^r*v := by
    rw [iterate_succ_apply',peak]
    unfold T
    split <;> omega
  have climb := first_odd hu hnu
  have rise : ∀ s<r, ((T^[k+1+s]) n)%2≠0 := by
    intro s hs
    rw [Nat.add_comm (k+1) s,iterate_add_apply]
    exact first_odd hv second s hs
  have count : Replay.odds (k+1+r) n = k+r := by
    rw [Replay.odds_add,Replay.odds_add,Replay.odds_pure k n climb,
      Replay.odds_pure r _ (fun i hi => by
        simpa only [←iterate_add_apply,Nat.add_comm i (k+1)] using rise i hi)]
    simp [Replay.odds,turn]
  change ∀ i≤k+1+r, ∀ b<n, ∀ j, (T^[j]) b=(T^[i]) n → Replay.odds i n+E < Replay.odds j b
  intro i hi b hb j hit
  let p := k+1+r-i
  have tot : i+p=k+1+r := by dsimp [p]; omega
  have finalHit : (T^[j+p]) b=(T^[k+1+r]) n := by
    rw [Nat.add_comm j p,iterate_add_apply,hit,←iterate_add_apply,Nat.add_comm p i,tot]
  have late := Replay.odd_delay hk climb turn rise tern hb finalHit
  rw [←count,←tot,Replay.odds_add,Replay.odds_add,hit] at late
  omega

/-- Beyond any seed bound, prescribe a long first climb, a second climb
of length s+2k, and the extra odd cost of all smaller visitors through
that prefix. A fixed number of further steps then suffices for the
displayed smaller coprime source, uniformly for the entire family. -/
theorem long_climbs (k s E : ℕ) (hk : 9≤k) (hs : 0<s) :
    let j := tailHorizon (2*k)
    ∀ lower : ℕ, ∃ n m : ℕ, lower < n ∧ n%4608=3583 ∧ 0 < m ∧ m < n ∧ m%3=1 ∧
      (∀ i≤k+1+(s+2*k), ∀ b<n, ∀ l, (T^[l]) b=(T^[i]) n →
        Replay.odds i n+E < Replay.odds l b) ∧
      (T^[k+1+(s+2*k)+(j+1)]) n=(T^[s+(j+1)]) m ∧
      CollatzOrbitIntersection.MeetsSmaller n := by
  let r := s+2*k
  let P := 3^(E+2)
  obtain ⟨u,v,hu,hv,shape,cong⟩ := seed_class k r E
  have hp : P%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have gain : 3^k+1<2^(k+2*k+1) := by
    have le := Nat.pow_le_pow_left (by decide : 3≤4) k
    rw [pow_succ,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    have h2 : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k)
    have h4 : 0<4^k := by positivity
    nlinarith
  let j := tailHorizon (2*k)
  obtain ⟨e,h⟩ := visitor_cylinder (P:=P) (by omega : 0<k) hs hu hv hp (even_two_mul k) shape gain
  dsimp only
  intro lower
  let q := 2^j*(lower+1)+e
  let U := u+2^(r+2)*P*q
  let V := v+2*(3^k*P)*q
  let n := 2^k*U-1
  let m := 2^s*V-1
  have hu' : 0<U := by dsimp [U]; omega
  have hv' : 0<V := by dsimp [V]; omega
  have hnu : n+1=2^k*U := Nat.sub_add_cancel (Nat.mul_pos (by positivity) hu')
  have sh : 3^k*U+1=2^(r+1)*V := by
    dsimp [U,V]; rw [show r+2=(r+1)+1 by omega,pow_succ (2:ℕ) (r+1)]
    nlinarith only [shape]
  have modU : U ≡ u [MOD P] := by
    symm
    apply (Nat.modEq_iff_dvd' (show u≤U by dsimp [U]; omega)).2
    dsimp [U]; rw [Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left P _) _
  have ternU : 2^k*U ≡ 2 [MOD P] := (modU.mul_left _).trans cong
  have tern : 3^E ∣ n-1 := by
    have hh := ternU.symm.dvd'
    rw [←hnu,show n+1-2=n-1 by omega] at hh
    exact (Nat.pow_dvd_pow 3 (show E≤E+2 by omega)).trans hh
  have nine := ternU.of_dvd (show 9 ∣ P from Nat.pow_dvd_pow 3 (show 2≤E+2 by omega))
  change (2^k*U)%9=2%9 at nine
  have bin := Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hk).trans (dvd_mul_right (2^k) U))
  change (2^k*U)%512=0 at bin
  have rem : n%4608=3583 := by omega
  have high : lower<n := by
    have h1 : 0 < 2^j := by positivity
    have h2 : 0 < 2^(r+2)*P := by dsimp [P]; positivity
    have h3 : 0 < 2^k := by positivity
    have a := Nat.le_mul_of_pos_left (lower+1) h1
    have b := Nat.le_mul_of_pos_left q h2
    have c := Nat.le_mul_of_pos_left U h3
    dsimp [q,U] at *; omega
  obtain ⟨hm,lt,unit,hit⟩ := h (lower+1)
  change 0 < m at hm
  change m < n at lt
  change m%3=1 at unit
  change (T^[k+1+r+(j+1)]) n=(T^[s+(j+1)]) m at hit
  refine ⟨n,m,high,rem,hm,lt,unit,prefix_barrier (by omega) hu' hv' sh tern,hit,?_⟩
  exact ⟨m,k+1+r+(j+1),s+(j+1),hm,lt,by omega,by simpa only [upstream_orbit] using hit⟩

#print axioms long_climbs
end ClimbCylinder
