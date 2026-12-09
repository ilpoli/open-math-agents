import OMAReductions.R_oeis_a347668_R1

/-!
# Bounding Collatz halving-run records on 88 classes modulo 96
Credit: @ilpoli

An odd seed congruent to 2 modulo 3 has a smaller predecessor. For the
other classes in H3, follow the initial odd inputs to the first block
of halvings ending below the starting seed. If its odd part is greater
than one, a smaller explicit seed already attains the record height.
-/

namespace HalvingRunRecords
open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 Function

private theorem height3 : L 3=4 := by
  have v := height_at (x:=3) (t:=7) (by decide)
  exact v

private theorem close_even (h : ℕ) : ∃ e, Even e ∧ h≤e ∧ e≤h+1 := by
  exact ⟨2*((h+1)/2),even_two_mul _,by omega,by omega⟩

private theorem cannot_record {m h : ℕ} (hm : 3 < m) (val : L m=h) (ineq : 2*2^h<3*m+1)
    (rec : IsRecord m) : False := by
  by_cases small : h≤3
  · have cmp := rec.2 3 (by decide) hm
    rw [height3,val] at cmp; omega
  obtain ⟨e,he,lo,hi⟩ := close_even h
  obtain ⟨pk,_,eq,lev⟩ := exact_even e he (by omega)
  have bd := Nat.pow_le_pow_right (by decide : 0<2) hi
  rw [pow_succ] at bd
  have cmp := rec.2 ((2^e-1)/3) (by omega) (by omega)
  rw [lev,val] at cmp; omega

private theorem term_of_record {m : ℕ} (hm : 1 < m) (rec : IsRecord m) :
    ∃ j, collatz^[j] m=1 := by
  have v := rec.2 1 (by decide) hm
  have h1 := power_height 0
  norm_num at h1
  by_contra miss
  rw [h1,L,dif_neg miss] at v
  omega

private theorem no_even_record {m : ℕ} (hm : 2 < m) (ev : m%2=0) (rec : IsRecord m) : False := by
  obtain ⟨h,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show m≠0 by omega)
  have odd := Nat.odd_iff.mp hu
  have pu : 0<u := by omega
  have hp : h≠0 := by intro z; simp [z] at eq; omega
  have pw : 1<2^h := Nat.one_lt_pow hp (by decide)
  have um : u < m := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right pw pu
  have sm := rec.2 u pu um
  have tu := term_iter (term_of_record (by omega : 1 < m) rec) h
  rw [eq,scale_iter] at tu
  have v := dyadic_height odd tu h
  rw [← eq] at v
  have le : 2^h ≤ m := by rw [eq]; exact Nat.le_mul_of_pos_right _ pu
  exact cannot_record (h:=h) (by omega) (by omega) (by omega) rec

theorem outside_three {m : ℕ} (hm : 2 < m) (rec : IsRecord m) (out : m%4≠3) :
    ∃ h : ℕ, Even h ∧ L m=h ∧ 3*m+1=2^h := by
  have odd : m%2=1 := by by_contra hh; exact no_even_record hm (by omega) rec
  have term := term_next (term_of_record (by omega : 1 < m) rec)
  rw [collatz,if_neg (by omega)] at term
  obtain ⟨h,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show 3*m+1≠0 by omega)
  have ou := Nat.odd_iff.mp hu
  have pu : 0<u := by omega
  have hh : 2≤h := by
    by_contra! hh
    interval_cases h <;> norm_num at eq <;> omega
  have p4 : 4≤2^h := Nat.pow_le_pow_right (by decide : 0<2) hh
  have mul := Nat.mul_le_mul_right u p4
  have lt : u < m := by omega
  have tu := term_iter term h
  rw [eq,scale_iter] at tu
  have val := odd_height (by omega : 1 < m) odd term
  rw [eq,dyadic_height ou tu] at val
  have cmp := rec.2 u pu lt
  have l : L m=h := by omega
  by_cases one : u=1
  · rw [one,mul_one] at eq
    refine ⟨h,?_,l,eq⟩
    rw [Nat.even_iff]
    by_contra no
    have hh' : h=2*(h/2)+1 := by omega
    have md := congrArg (·%3) eq
    rw [hh',pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod] at md
    norm_num at md
  · have mul' := Nat.mul_le_mul_left (2^h) (show 3≤u by omega)
    exact (cannot_record (by omega) l (by omega) rec).elim

private theorem block {m u : ℕ} (hm : 1 < m) (odd : m%2=1)
    (term : ∃ j, collatz^[j] m=1) (h : ℕ) (ou : u%2=1) (eq : 3*m+1=2^h*u) :
    (∃ j, collatz^[j] u=1) ∧ L m=max (h:ℤ) (L u) := by
  have t := term_next term
  rw [collatz,if_neg (by omega)] at t
  have tu := term_iter t h
  rw [eq,scale_iter] at tu
  exact ⟨tu,by rw [odd_height hm odd t,eq,dyadic_height ou tu]⟩

private theorem peak {m w D : ℕ} (hm : 3 < m) (rec : IsRecord m) (hw : 1<w)
    (ow : w%2=1) (tw : ∃ j, collatz^[j] w=1) (link : L m ≤ max 2 (L w)) (lo : L w ≤ L m)
    (d : D=4 ∨ D=8) (dv : D ∣ 3*w+1) (des : 3*w+1 < D*m)
    (growth : 2*(3*w+1)<5*(3*m+1)) :
    ∃ h : ℕ, Even h ∧ L m=h ∧ 2^h≤4*(3*m+1) := by
  obtain ⟨h,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show 3*w+1≠0 by omega)
  have ou := Nat.odd_iff.mp hu
  obtain ⟨_,v⟩ := block hw ow tw h ou eq
  have p : D≤2^h := by
    obtain (rfl|rfl) := d
    · change 2^2 ≤ 2^h
      apply Nat.pow_le_pow_right (by decide : 0<2)
      by_contra! hh
      interval_cases h <;> norm_num at eq <;> omega
    · change 2^3 ≤ 2^h
      apply Nat.pow_le_pow_right (by decide : 0<2)
      by_contra! hh
      interval_cases h <;> norm_num at eq <;> omega
  have um : u < m := by
    have le := Nat.mul_le_mul_right u p
    have dp : 0<D := by omega
    exact (Nat.mul_lt_mul_left dp).mp (by omega)
  have prev := rec.2 u (by omega) um
  have base := rec.2 3 (by decide) hm
  rw [height3] at base
  have l : L m=h := by omega
  by_cases one : u=1
  · rw [one,mul_one] at eq
    refine ⟨h,?_,l,by omega⟩
    rw [Nat.even_iff]
    by_contra no
    have hh : h=2*(h/2)+1 := by omega
    have md := congrArg (·%3) eq
    rw [hh,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod] at md
    norm_num at md
  · have u5 : 5≤u := by
      by_contra! small
      interval_cases u <;> norm_num at * <;> omega
    have mul := Nat.mul_le_mul_left (2^h) u5
    exact (cannot_record hm l (by omega) rec).elim

theorem classified {m : ℕ} (hm : 2 < m) (rec : IsRecord m)
    (out : ¬(m%32 ∈ ({7,15,27,31} : Set ℕ) ∧ m%3≠2)) :
    ∃ h : ℕ, Even h ∧ L m=h ∧ 2^h≤4*(3*m+1) := by
  by_cases three : m=3
  · subst m; exact ⟨4,by decide,height3,by decide⟩
  have large : 3 < m := by omega
  by_cases out4 : m%4≠3
  · obtain ⟨h,hh,v,eq⟩ := outside_three hm rec out4
    exact ⟨h,hh,v,by omega⟩
  have odd : m%2=1 := by omega
  have tm := term_of_record (by omega : 1 < m) rec
  have mod3 : m%3≠2 := by
    intro md
    let x := (2*m-1)/3
    have eq : 3*x+1=2*m := by dsimp [x]; omega
    have ox : x%2=1 := by omega
    have tx : ∃ t, collatz^[t] (3*x+1)=1 := by
      obtain ⟨t,ht⟩ := tm
      exact ⟨t+1,by rw [iterate_succ_apply,eq,collatz,if_pos (by omega),
        Nat.mul_div_cancel_left _ (by decide : 0<2),ht]⟩
    have xv := odd_height (by omega : 1<x) ox tx
    have dv := dyadic_height odd tm 1
    norm_num at dv
    have cmp := rec.2 x (by omega) (by omega)
    rw [eq,dv] at xv
    omega
  have excluded : m%32 ∉ ({7,15,27,31} : Set ℕ) := fun h => out ⟨h,mod3⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at excluded
  let y := (3*m+1)/2
  have e1 : 3*m+1=2^1*y := by dsimp [y]; omega
  have oy : y%2=1 := by dsimp [y]; omega
  obtain ⟨ty,vl⟩ := block (by omega : 1 < m) odd tm 1 oy e1
  by_cases c : m%16=3
  · apply peak large rec (by omega : 1<y) oy ty (by omega) (by omega) (D:=8) (Or.inr rfl)
    · omega
    · omega
    · omega
  by_cases b : m%32=23
  · let z := (3*y+1)/2
    have e2 : 3*y+1=2^1*z := by dsimp [z]; omega
    have oz : z%2=1 := by dsimp [z]; omega
    obtain ⟨tz,vl2⟩ := block (by omega : 1<y) oy ty 1 oz e2
    apply peak large rec (by omega : 1<z) oz tz (by omega) (by omega) (D:=8) (Or.inr rfl)
    · omega
    · omega
    · omega
  · have c11 : m%32=11 := by omega
    let z := (3*y+1)/4
    have e2 : 3*y+1=2^2*z := by dsimp [z]; omega
    have oz : z%2=1 := by dsimp [z]; omega
    obtain ⟨tz,vl2⟩ := block (by omega : 1<y) oy ty 2 oz e2
    apply peak large rec (by omega : 1<z) oz tz (by omega) (by omega) (D:=4) (Or.inl rfl)
    · omega
    · omega
    · omega

end HalvingRunRecords

theorem OMA.solution : OMA.R_oeis_a347668_R1.H3 := fun _ h r ex => HalvingRunRecords.classified h r ex
