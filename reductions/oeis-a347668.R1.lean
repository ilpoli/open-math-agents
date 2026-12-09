import OMAStatements.S_oeis_a347668

/-!
# First occurrences of long Collatz halving runs
Credit: @ilpoli

A seed reaching a given even height e is explicitly (2^e-1)/3. A skipped
even height must be crossed strictly before that seed. H1 tests parity
and H2 tests such early crossings on eight classes modulo 96. H3 bounds
all other record seeds by tracing at most three odd inputs.
-/

namespace OMA.R_oeis_a347668_R1
open OMA.S_oeis_a347668 Function

theorem scale_iter (h u : ℕ) : collatz^[h] (2^h*u)=u := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [iterate_succ_apply,pow_succ',Nat.mul_assoc,collatz,
      if_pos (show (2*(2^h*u))%2=0 by omega),Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact ih

theorem extend_run {t x : ℕ} (hit : collatz^[t] x=1) (d c b : ℕ) :
    run (t+d) x c b=run t x c b := by
  induction t generalizing x c b with
  | zero =>
    change x=1 at hit
    subst x
    cases d <;> simp [run]
  | succ t ih =>
    rw [iterate_succ_apply] at hit
    rw [Nat.succ_add,run,run]
    split
    · rfl
    · split <;> apply ih <;> simpa [collatz, *] using hit

theorem height_at {t x : ℕ} (hit : collatz^[t] x=1) :
    L x=(run t x 0 0 : ℕ) := by
  classical
  have h : ∃ j, collatz^[j] x=1 := ⟨t,hit⟩
  rw [L,dif_pos h]
  have le := Nat.find_min' h hit
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  conv_rhs => rw [hd,extend_run (Nat.find_spec h) d]

theorem term_next {x : ℕ} (t : ∃ j, collatz^[j] x=1) :
    ∃ j, collatz^[j] (collatz x)=1 := by
  obtain ⟨j,h⟩ := t
  cases j with
  | zero => change x=1 at h; subst x; exact ⟨2,rfl⟩
  | succ j => exact ⟨j,by rwa [iterate_succ_apply] at h⟩

theorem term_iter {x : ℕ} (t : ∃ j, collatz^[j] x=1) (h : ℕ) :
    ∃ j, collatz^[j] (collatz^[h] x)=1 := by
  induction h with
  | zero => exact t
  | succ h ih => rw [iterate_succ_apply']; exact term_next ih

theorem add_best (f x c b : ℕ) : run f x c b=max b (run f x c 0) := by
  induction f generalizing x c b with
  | zero => simp [run]
  | succ f ih =>
    simp only [run]
    split
    · simp
    · split
      · exact ih _ _ _
      · rw [ih _ _ (max b c),ih _ _ (max 0 c)]
        simp [max_assoc]

theorem at_odd (f u c b : ℕ) (odd : u%2=1) :
    run f u c b=max (max b c) (run f u 0 0) := by
  cases f with
  | zero => simp [run]
  | succ f =>
    simp only [run]
    split
    · simp
    · rw [if_neg (by omega),if_neg (by omega)]
      simpa using add_best f (3*u+1) 0 (max b c)

theorem scale_run (h f u c b : ℕ) (hu : 0<u) :
    run (h+f) (2^h*u) c b=run f u (c+h) b := by
  induction h generalizing c with
  | zero => simp
  | succ h ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos h) hu
    rw [Nat.succ_add,pow_succ',Nat.mul_assoc,run,
      if_neg (by omega),if_pos (by omega),Nat.mul_div_cancel_left _ (by decide : 0<2),ih]
    congr 1; omega

theorem dyadic_height {u : ℕ} (odd : u%2=1) (term : ∃ t, collatz^[t] u=1) (h : ℕ) :
    L (2^h*u)=max (h:ℤ) (L u) := by
  obtain ⟨t,ht⟩ := term
  have hit : collatz^[h+t] (2^h*u)=1 := by rw [Nat.add_comm,iterate_add_apply,scale_iter,ht]
  rw [height_at hit,height_at ht,scale_run _ _ _ _ _ (by omega),at_odd _ _ _ _ odd]
  simp

theorem power_height (h : ℕ) : L (2^h)=h := by
  have h1 := height_at (x:=1) (t:=0) rfl
  change L 1=0 at h1
  simpa [h1] using dyadic_height (u:=1) (by decide) ⟨0,rfl⟩ h

theorem odd_height {n : ℕ} (hn : 1<n) (ho : n%2=1)
    (term : ∃ t, collatz^[t] (3*n+1)=1) : L n=L (3*n+1) := by
  obtain ⟨t,ht⟩ := term
  have hit : collatz^[t+1] n=1 := by rw [iterate_succ_apply,collatz,if_neg (by omega),ht]
  rw [height_at hit,height_at ht,run,if_neg (by omega),if_neg (by omega)]
  rfl

theorem exact_even (e : ℕ) (he : Even e) (large : 2<e) :
    let k := (2^e-1)/3
    1<k ∧ k%2=1 ∧ 3*k+1=2^e ∧ L k=e := by
  have mod3 : 2^e%3=1 := by
    obtain ⟨j,hj⟩ := he
    rw [hj,← two_mul,pow_mul,Nat.pow_mod]
    norm_num
  have big : 8≤2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3≤e)
  have parity : 2^e%2=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
    rw [pow_succ]; omega
  dsimp only
  let k := (2^e-1)/3
  have eq : 3*k+1=2^e := by dsimp [k]; omega
  have one : 1<k := by omega
  have odd : k%2=1 := by omega
  refine ⟨one,odd,eq,?_⟩
  have hit : collatz^[e] (3*k+1)=1 := by simpa [eq] using scale_iter e 1
  exact (odd_height one odd ⟨e,hit⟩).trans (eq ▸ power_height e)

def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → a n % 32 ∈ ({7,15,27,31} : Set ℕ) → a n % 3 ≠ 2 → Even (L (a n))

def H2 : Prop :=
  ∀ e m : ℕ, Even e → 2 < e → IsRecord m → m % 32 ∈ ({7,15,27,31} : Set ℕ) →
    m % 3 ≠ 2 → 3*m+1 < 2^e → (e : ℤ) < L m →
    ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ (e : ℤ) ≤ L j

def H3 : Prop :=
  ∀ m : ℕ, 2 < m → IsRecord m → ¬(m % 32 ∈ ({7,15,27,31} : Set ℕ) ∧ m % 3 ≠ 2) →
    ∃ h : ℕ, Even h ∧ L m=h ∧ 2^h ≤ 4*(3*m+1)

theorem first_level (e : ℕ) :
    ∃ m : ℕ, IsRecord m ∧ (e:ℤ) ≤ L m ∧ ∀ j : ℕ, 1 ≤ j → j < m → L j < e := by
  classical
  have ex : ∃ m : ℕ, 1 ≤ m ∧ (e:ℤ) ≤ L m :=
    ⟨2^e,Nat.two_pow_pos _,(power_height e).ge⟩
  let m := Nat.find ex
  obtain ⟨pos,hm⟩ := Nat.find_spec ex
  have earlier (j : ℕ) (hj : 1≤j) (lt : j < m) : L j < e := by
    by_contra! h
    exact Nat.find_min ex lt ⟨hj,h⟩
  exact ⟨m,⟨pos,fun j hj lt => lt_of_lt_of_le (earlier j hj lt) hm⟩,hm,earlier⟩

theorem infinite_records : (Set.ofPred IsRecord).Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro b
  let bound := (Finset.range (b+1)).sup (fun x => (L x).toNat)
  obtain ⟨m,hrec,hm,_⟩ := first_level (bound+1)
  refine ⟨m,hrec,?_⟩
  by_contra! le
  have bd : (L m).toNat ≤ bound := Finset.le_sup (f:=fun x => (L x).toNat)
    (Finset.mem_range.mpr (by omega : m < b+1))
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a347668.main := by
  classical
  intro parity skipped classified
  constructor
  · intro n hn
    have hrec : IsRecord (a n) := Nat.nth_mem_of_infinite infinite_records _
    have lo := (Nat.nth_strictMono infinite_records).id_le (n-1)
    change n-1 ≤ a n at lo
    by_cases hard : a n % 32 ∈ ({7,15,27,31} : Set ℕ) ∧ a n % 3 ≠ 2
    · exact parity n hn hard.1 hard.2
    · obtain ⟨h,hh,eq,_⟩ := classified (a n) (by omega) hrec hard
      rw [eq]; exact_mod_cast hh
  · intro e he large
    obtain ⟨m,hrec,hm,early⟩ := first_level e
    obtain ⟨pos,_,eq,lev⟩ := exact_even e he large
    let k := (2^e-1)/3
    change 3*k+1=2^e at eq
    change L k=e at lev
    have mk : m ≤ k := by
      by_contra! bad
      have := early k (by omega) bad
      omega
    have val : L m=e := by
      by_contra neq
      have strict : (e:ℤ)<L m := by omega
      have bound : 3*m+1<2^e := by
        have ne : m≠k := by intro mk; rw [mk,lev] at strict; omega
        omega
      have big : 2 < m := by
        have h1 := power_height 0
        have h2 := power_height 1
        norm_num at h1 h2
        have pm := hrec.1
        by_contra! b
        interval_cases m <;> omega
      by_cases hard : m % 32 ∈ ({7,15,27,31} : Set ℕ) ∧ m % 3 ≠ 2
      · obtain ⟨j,hj,lt,v⟩ := skipped e m he large hrec hard.1 hard.2 bound strict
        have := early j hj lt
        omega
      · obtain ⟨h,hh,eqh,bd⟩ := classified m big hrec hard
        have gap : e+2≤h := by
          obtain ⟨i,hi⟩ := hh
          obtain ⟨j,hj⟩ := he
          omega
        have pl := Nat.pow_le_pow_right (by decide : 0<2) gap
        rw [pow_add] at pl
        norm_num at pl
        omega
    refine ⟨Nat.count IsRecord m+1,by omega,?_⟩
    simpa [a,Nat.nth_count hrec] using val

end OMA.R_oeis_a347668_R1
