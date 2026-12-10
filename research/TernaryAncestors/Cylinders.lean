import Direct
import AllSurvivors

/-! A direct smaller ancestor and a delayed near-clock meeting on the same seeds. -/
namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection CrestEntry

/-- The factor left after removing the common ternary residue from each anchor. -/
private def index : ℕ → ℕ
  | 31 => 115905
  | 91 => 25902
  | 103 => 13337
  | 127 => 111322
  | 167 => 111750
  | 239 => 100318
  | 283 => 64629
  | 347 => 71906
  | 415 => 8762
  | 511 => 97640
  | 559 => 65770
  | 583 => 74944
  | 667 => 42990
  | 671 => 14830
  | 679 => 115929
  | 703 => 82842
  | 743 => 128838
  | 751 => 104497
  | 763 => 40732
  | 799 => 35016
  | 815 => 111774
  | 859 => 76085
  | 871 => 23584
  | 959 => 88910
  | 1051 => 29308
  | 1135 => 82858
  | 1183 => 19009
  | 1255 => 1945
  | 1279 => 27738
  | 1327 => 115953
  | 1351 => 37298
  | 1447 => 35040
  | 1471 => 93089
  | 1519 => 69176
  | 1531 => 128526
  | 1535 => 105998
  | 1567 => 128442
  | 1607 => 83302
  | 1627 => 828
  | 1639 => 25874
  | 1663 => 86248
  | 1787 => 49090
  | 1819 => 77166
  | 1823 => 43374
  | 1895 => 31942
  | 1951 => 114760
  | 2047 => 110177
  | 2075 => 37666
  | 2095 => 40696
  | 2119 => 87481
  | 2203 => 17916
  | 2215 => 128466
  | 2239 => 57768
  | 2287 => 117034
  | 2299 => 53269
  | 2335 => 47553
  | 2395 => 88622
  | 2407 => 36121
  | 2471 => 43398
  | 2543 => 77534
  | 2587 => 41845
  | 2651 => 9186
  | 2671 => 57784
  | 2687 => 94606
  | 2719 => 31546
  | 2791 => 14482
  | 2815 => 2664
  | 2863 => 128490
  | 2887 => 12224
  | 2975 => 123118
  | 2983 => 47577
  | 3007 => 105626
  | 3055 => 81713
  | 3067 => 103452
  | 3103 => 103368
  | 3119 => 49054
  | 3163 => 13365
  | 3175 => 800
  | 3199 => 98785
  | 3227 => 26274
  | 3263 => 66126
  | 3355 => 52092
  | 3487 => 127297
  | 3583 => 122714
  | 3631 => 53233
  | 3655 => 100018
  | 3695 => 66142
  | 3739 => 30453
  | 3751 => 103392
  | 3775 => 70305
  | 3823 => 91960
  | 3835 => 65806
  | 3839 => 11022
  | 3871 => 60090
  | 3911 => 20582
  | 3931 => 63548
  | 3943 => 48658
  | 4091 => 111810
  | 4123 => 54382
  | 4127 => 111726
  | 4199 => 9158
  | 4207 => 70321
  | 4255 => 6472
  | 4327 => 120480
  | 4351 => 15201
  | 4379 => 60450
  | 4399 => 103416
  | 4423 => 24761
  | 4519 => 60114
  | 4543 => 80552
  | 4591 => 94250
  | 4603 => 115989
  | _ => 0

private abbrev modulus : ℕ := 131072*R
private def anchor (r : ℕ) := R*index r+r%9

private theorem alignOdd (P X B : ℕ) (odd : Odd P) :
    ∃ c v : ℕ, 131072*c+X=P*v+B := by
  let A : ℕ := 131072
  have pos := Odd.pos odd
  have cop : Nat.Coprime A P := (Nat.coprime_two_left.mpr odd).pow_left 17
  let z := B+(P-1)*X
  obtain ⟨x,_,hx⟩ := Nat.exists_mul_mod_eq_of_coprime (z%P) cop (by omega)
  have ex : A*x ≡ z [MOD P] := by simpa [Nat.ModEq] using hx
  have add : z+X=B+P*X := by
    dsimp [z]
    have := Nat.sub_add_cancel (by omega : 1 ≤ P)
    nlinarith only [congrArg (·*X) this]
  have eq : A*x+X ≡ B [MOD P] := (ex.add_right X).trans (by rw [add]; simp [Nat.ModEq])
  let c := x+P*(B+1)
  have lift : c ≡ x [MOD P] := by simp [Nat.ModEq,c]
  have eqc := ((lift.mul_left A).add_right X).trans eq
  have high : B ≤ A*c+X := by
    have := Nat.le_mul_of_pos_left (B+1) pos
    dsimp [c,A]; omega
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' high).mp eqc.symm
  exact ⟨c,v,by change A*c+X=P*v+B; omega⟩

private def checked (r : ℕ) : Bool :=
  let M := modulus
  let n := anchor r
  match affineOrbit 9 (M,n), affineOrbit 17 (M,n) with
  | some (a,b), some (A,B) =>
    decide (n%4608=r ∧ M ≤ a ∧ n ≤ b ∧ a ≤ 64*M ∧ b+1 ≤ 64*n ∧ a%3=0 ∧ b%3 ≠ 0 ∧ a%256=0 ∧ (a/256)%2=1 ∧ (b+1)%256=0) &&
    excludes M n 18 A B
  | _,_ => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table_checked : survivors.all checked=true := by decide +kernel

def Delayed (H n : ℕ) : Prop :=
  (∀ i ≤ 17+H, ∀ m < n, m%3 ≠ 0 → ∀ j ≤ i+1, orbit j m ≠ orbit i n) ∧
  ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ orbit (H+35) n=orbit (H+20) m ∧
    (29 ≤ H → (∀ i ≤ H+35, n ≤ orbit i n) ∧ (∀ j ≤ H+20, m ≤ orbit j m))

/-- The delayed meeting construction survives every additional odd-modulus restriction
on the free cofactor after its nineteen fixed ternary digits. -/
theorem delayed_on {r : ℕ} (mem : r∈survivors) (H low P B0 : ℕ) (odd : Odd P) :
    ∃ n : ℕ, low < n ∧ n%4608=r ∧ (∃ t : ℕ, n=R*(P*t+B0)+r%9) ∧ Delayed H n := by
  let M := modulus
  have good := List.all_eq_true.mp table_checked r mem
  let b0 := anchor r
  have info : 0 < M ∧ M%4608=0 ∧ r%9∈phases := by
    have checkedInfo : survivors.all (fun z => decide (0 < modulus ∧ modulus%4608=0 ∧ z%9∈phases)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checkedInfo r mem)
  unfold checked at good
  cases ef : affineOrbit 9 (M,b0) with
  | none => dsimp only [b0,M] at ef; simp [ef] at good
  | some v =>
    obtain ⟨a,b⟩ := v
    cases eg : affineOrbit 17 (M,b0) with
    | none => dsimp only [b0,M] at ef eg; simp [ef,eg] at good
    | some w =>
      obtain ⟨A,B⟩ := w
      change (match affineOrbit 9 (M,b0), affineOrbit 17 (M,b0) with
        | some (a,b),some (A,B) =>
          decide (b0%4608=r ∧ M ≤ a ∧ b0 ≤ b ∧ a ≤ 64*M ∧ b+1 ≤ 64*b0 ∧ a%3=0 ∧ b%3 ≠ 0 ∧ a%256=0 ∧ (a/256)%2=1 ∧ (b+1)%256=0) &&
            excludes M b0 18 A B
        | _,_ => false)=true at good
      rw [ef,eg] at good
      simp only [Bool.and_eq_true,decide_eq_true_eq] at good
      obtain ⟨⟨rem,la,lb,upperA,upperB,divA,modB,da,oa,db⟩,cert⟩ := good
      obtain ⟨c,v,hv⟩ := alignOdd P (index r) B0 odd
      obtain ⟨w,u,t,wh,ww,align⟩ :=
        aligned (a/256*P) (a/256*c+(b+1)/256) H low ((Nat.odd_iff.mpr oa).mul odd)
      let q := P*w+c
      have high : low < q := by have := Nat.le_mul_of_pos_left w (Odd.pos odd); dsimp [q]; omega
      have eq : a/256*q+(b+1)/256=2^H*u := by
        dsimp [q]; rw [mul_add]; simpa only [mul_assoc,add_assoc] using ww
      let n := M*q+b0
      let y := a*q+b
      have nle : n ≤ y := Nat.add_le_add (Nat.mul_le_mul_right q la) lb
      have sh : y+1=2^(8+H)*u := by
        have aa : 256*(a/256)=a := by omega
        have bb : 256*((b+1)/256)=b+1 := by omega
        calc
          y+1=a*q+(b+1) := by dsimp only [y]; omega
          _=256*(a/256*q+(b+1)/256) := by rw [Nat.mul_add 256,←Nat.mul_assoc,aa,bb]
          _=_ := by rw [eq,pow_add]; norm_num; ring
      have up : 0 < u := by by_contra! hz; rw [show u=0 by omega,mul_zero] at sh; omega
      have base : ∀ m < n, m%3 ≠ 0 → ∀ j ≤ 18, (T^[j]) m ≠ (T^[17]) n := by
        intro m lt unit j clk
        rw [←upstream_orbit 17 n,affineOrbit_apply 17 M b0 A B q eg]
        exact excludes_sound cert q m j unit lt clk
      have first : (T^[9]) n=y := by
        rw [←upstream_orbit]; exact affineOrbit_apply 9 M b0 a b q ef
      have protectedDates := long_exclusion up nle first sh base
      have nrem : n%4608=r := by
        dsimp [n]; simp only [Nat.add_mod,Nat.mul_mod,info.2.1,
          Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod]; exact rem
      have en : n=R*(P*(131072*w+v)+B0)+r%9 := by
        dsimp only [n,M,q,b0,modulus,anchor]
        linear_combination (norm := ring_nf) R*hv
      refine ⟨n,?_,nrem,⟨_,en⟩,?_,?_⟩
      · have grow := Nat.le_mul_of_pos_left q info.1
        dsimp [n]; omega
      · intro i hi m lt unit j clk
        simpa only [upstream_orbit] using protectedDates i (by omega) m lt unit j clk

      · have maxY : y+1 ≤ 64*n := by
          have bound := Nat.mul_le_mul_right q upperA
          dsimp [n,y]; nlinarith only [bound,upperB]
        have unitY : y%3 ≠ 0 := by simpa [y,Nat.add_mod,Nat.mul_mod,divA] using modB
        obtain ⟨m,pos,lt,unit,hit,ms⟩ := short_exit up first sh maxY unitY align
        refine ⟨m,pos,lt,unit,by simpa only [upstream_orbit] using hit,?_⟩
        intro large
        have rUnit : r%3 ≠ 0 := by
          have all : survivors.all (fun z => z%3!=0)=true := by decide
          simpa using List.all_eq_true.mp all r mem
        have nUnit : n%3 ≠ 0 := by omega
        have early : ∀ i ≤ 9, n ≤ (T^[i]) n := by
          intro i hi
          by_contra! less
          exact protectedDates i (by omega) _ less (nonzero_mod nUnit i) 0 (by omega) rfl
        simpa only [upstream_orbit] using both_excursions (n:=n) (m:=m) large up (by rwa [first])
          (by rwa [first]) ms early

#print axioms delayed_on
end TernaryAncestors
