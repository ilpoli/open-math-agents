import ShortExit
import Excursion
import Registered

/-! No surviving class modulo 4608 admits bounded-date coverage with a single extra visitor step. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection

private def M : ℕ := 2^17*3^19

/-- Representatives of the mixed residue classes used in the reverse-tree check. -/
private def anchor : ℕ → ℕ
  | 31 => 134711915332639
  | 91 => 30104896518235
  | 103 => 15501081185383
  | 127 => 129385271029375
  | 167 => 129882718937255
  | 239 => 116595745846511
  | 283 => 75115796350747
  | 347 => 83573573046107
  | 415 => 10183734973855
  | 511 => 113483209637887
  | 559 => 76441936684591
  | 583 => 87104523382855
  | 667 => 49965620466331
  | 671 => 17236337555615
  | 679 => 134739809607847
  | 703 => 96284064449215
  | 743 => 149743442885351
  | 751 => 121452836517103
  | 763 => 47341234073851
  | 799 => 40697747528479
  | 815 => 129910613212463
  | 859 => 88430663716699
  | 871 => 27410774437735
  | 959 => 103336667030975
  | 1051 => 34063559074843
  | 1135 => 96302660632687
  | 1183 => 22093428226207
  | 1255 => 2260598553319
  | 1279 => 32238808571647
  | 1327 => 134767703883055
  | 1351 => 43350028196167
  | 1447 => 40725641803687
  | 1471 => 108193757701567
  | 1519 => 80400599241199
  | 1531 => 149380817307643
  | 1535 => 123197390979071
  | 1567 => 149283187344415
  | 1607 => 96818704724039
  | 1627 => 962352494683
  | 1639 => 30072353197159
  | 1663 => 100242727005823
  | 1787 => 57055415415035
  | 1819 => 89687068362523
  | 1823 => 50411928869663
  | 1895 => 37124955778919
  | 1951 => 133381125952927
  | 2047 => 128054481649663
  | 2075 => 43777740416027
  | 2095 => 47299392661039
  | 2119 => 101675795394631
  | 2203 => 20823076442779
  | 2215 => 149311081619623
  | 2239 => 67141520425663
  | 2287 => 136024108528879
  | 2299 => 61912506085627
  | 2335 => 55269019540255
  | 2395 => 103001935728475
  | 2407 => 41982046449511
  | 2471 => 50439823144871
  | 2543 => 90114780582383
  | 2587 => 48634831086619
  | 2651 => 10676533835867
  | 2671 => 67160116609135
  | 2687 => 109956908347007
  | 2719 => 36664700237983
  | 2791 => 16831870565095
  | 2815 => 3096264548095
  | 2863 => 149338975894831
  | 2887 => 14207484172615
  | 2975 => 143095307294111
  | 2983 => 55296913815463
  | 3007 => 122765029713343
  | 3055 => 94971871252975
  | 3067 => 120238273284091
  | 3103 => 120140643320863
  | 3119 => 57013574002223
  | 3163 => 15533624506459
  | 3175 => 929809173607
  | 3199 => 114813999017599
  | 3227 => 30537257783963
  | 3263 => 76855701766847
  | 3355 => 60544524338971
  | 3487 => 147952397964703
  | 3583 => 142625753661439
  | 3631 => 61870664672815
  | 3655 => 116247067406407
  | 3695 => 76874297950319
  | 3739 => 35394348454555
  | 3751 => 120168537596071
  | 3775 => 81712792437439
  | 3823 => 106881564505327
  | 3835 => 76483778097403
  | 3839 => 12810445889279
  | 3871 => 69840291552031
  | 3911 => 23921665513799
  | 3931 => 73859391704923
  | 3943 => 56553318461287
  | 4091 => 129952454625275
  | 4123 => 63206103098395
  | 4127 => 129854824662047
  | 4199 => 10643990514791
  | 4207 => 81731388620911
  | 4255 => 7522156214431
  | 4327 => 140029261544167
  | 4351 => 17667536559871
  | 4379 => 70258705680155
  | 4399 => 120196431871279
  | 4423 => 28778756184391
  | 4519 => 69868185827239
  | 4543 => 93622485689791
  | 4591 => 109543143264751
  | 4603 => 134809545295867
  | _ => 0

private def checked (r : ℕ) : Bool :=
  let n := anchor r
  match affineOrbit 9 (M,n), affineOrbit 17 (M,n) with
  | some (a,b), some (A,B) =>
    decide (n%4608=r ∧ M≤a ∧ n≤b ∧ a≤64*M ∧ b+1≤64*n ∧ a%3=0 ∧ b%3≠0 ∧ a%256=0 ∧ (a/256)%2=1 ∧ (b+1)%256=0) &&
    excludes M n 18 A B
  | _,_ => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table_checked : survivors.all checked=true := by decide +kernel

/-- In each of the 112 original classes, there are arbitrarily large seeds
with no smaller coprime visitor through any prescribed date, even with
one extra step allowed on the visitor's clock. -/
theorem timed_meeting {r : ℕ} (mem : r∈survivors) (H low : ℕ) :
    ∃ n : ℕ, low < n ∧ n%4608=r ∧
      (∀ i ≤ 17+H, ∀ m < n, m%3≠0 → ∀ j ≤ i+1, orbit j m ≠ orbit i n) ∧
      ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧ orbit (H+35) n=orbit (H+20) m ∧
        (29≤H → (∀ i≤H+35, n≤orbit i n) ∧ (∀ j≤H+20, m≤orbit j m)) := by
  have good := List.all_eq_true.mp table_checked r mem
  let b0 := anchor r
  unfold checked at good
  cases ef : affineOrbit 9 (M,b0) with
  | none => simp [b0,ef] at good
  | some v =>
    obtain ⟨a,b⟩ := v
    cases eg : affineOrbit 17 (M,b0) with
    | none => dsimp only [b0] at ef eg; simp [ef,eg] at good
    | some w =>
      obtain ⟨A,B⟩ := w
      change (match affineOrbit 9 (M,b0), affineOrbit 17 (M,b0) with
        | some (a,b),some (A,B) =>
          decide (b0%4608=r ∧ M≤a ∧ b0≤b ∧ a≤64*M ∧ b+1≤64*b0 ∧ a%3=0 ∧ b%3≠0 ∧ a%256=0 ∧ (a/256)%2=1 ∧ (b+1)%256=0) &&
            excludes M b0 18 A B
        | _,_ => false)=true at good
      rw [ef,eg] at good
      simp only [Bool.and_eq_true,decide_eq_true_eq] at good
      obtain ⟨⟨rem,la,lb,upperA,upperB,divA,modB,da,oa,db⟩,cert⟩ := good
      obtain ⟨q,u,t,high,eq,align⟩ := aligned (a/256) ((b+1)/256) H low (Nat.odd_iff.mpr oa)
      let n := M*q+b0
      let y := a*q+b
      have nle : n≤y := Nat.add_le_add (Nat.mul_le_mul_right q la) lb
      have sh : y+1=2^(8+H)*u := by
        have aa : 256*(a/256)=a := by omega
        have bb : 256*((b+1)/256)=b+1 := by omega
        dsimp [y]; rw [pow_add,show (2:ℕ)^8=256 by decide,mul_assoc,←eq,mul_add,←mul_assoc,aa,bb]
        omega
      have up : 0<u := by by_contra! hz; rw [show u=0 by omega,mul_zero] at sh; omega
      have base : ∀ m < n, m%3≠0 → ∀ j≤18, (T^[j]) m≠(T^[17]) n := by
        intro m lt unit j clk
        rw [←upstream_orbit 17 n,affineOrbit_apply 17 M b0 A B q eg]
        exact excludes_sound cert q m j unit lt clk
      have first : (T^[9]) n=y := by
        rw [←upstream_orbit]; exact affineOrbit_apply 9 M b0 a b q ef
      have protectedDates := long_exclusion up nle first sh base
      have nrem : n%4608=r := by
        dsimp [n]; simp only [Nat.add_mod,Nat.mul_mod,show M%4608=0 by decide,
          Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod]; exact rem
      refine ⟨n,?_,nrem,?_,?_⟩
      · have grow := Nat.le_mul_of_pos_left q (by decide : 0<M)
        dsimp [n]; omega
      · intro i hi m lt unit j clk
        simpa only [upstream_orbit] using protectedDates i (by omega) m lt unit j clk

      · have maxY : y+1≤64*n := by
          have bound := Nat.mul_le_mul_right q upperA
          dsimp [n,y]; nlinarith only [bound,upperB]
        have unitY : y%3≠0 := by simpa [y,Nat.add_mod,Nat.mul_mod,divA] using modB
        obtain ⟨m,pos,lt,unit,hit,ms⟩ := short_exit up first sh maxY unitY align
        refine ⟨m,pos,lt,unit,by simpa only [upstream_orbit] using hit,?_⟩
        intro large
        have rUnit : r%3≠0 := by
          have all : survivors.all (fun z => z%3!=0)=true := by decide
          simpa using List.all_eq_true.mp all r mem
        have nUnit : n%3≠0 := by omega
        have early : ∀ i≤9, n ≤ (T^[i]) n := by
          intro i hi
          by_contra! less
          exact protectedDates i (by omega) _ less (nonzero_mod nUnit i) 0 (by omega) rfl
        simpa only [upstream_orbit] using both_excursions (n:=n) (m:=m) large up (by rwa [first])
          (by rwa [first]) ms early

#print axioms timed_meeting
end CrestEntry
