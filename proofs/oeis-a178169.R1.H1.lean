import OMAReductions.R_oeis_a178169_R1

-- Credit: @ilpoli
-- The Mersenne support lemma was first posted on the A178169 desk (note 1988721).

namespace CollatzTrajectoryProducts

open OMA.S_oeis_a178169 Function

private theorem growth {x n : ℕ} (hx : 1 < x) (hn : 1 < n) :
    (x-1)*n < x^n-1 := by
  obtain ⟨v,rfl⟩ : ∃ v, n = v+2 := ⟨n-2, by omega⟩
  induction v with
  | zero =>
    have h := Nat.sub_add_cancel (show 1 ≤ x by omega)
    simp only [Nat.zero_add, pow_two]
    have := Nat.mul_pos (show 0 < x-1 by omega) (show 0 < x-1 by omega)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ x*x by exact Nat.mul_pos (by omega) (by omega))]
  | succ v ih =>
    rw [show v+1+2=v+2+1 by omega, pow_succ]
    specialize ih (by omega)
    have hp : 1 < x^(v+2) := one_lt_pow₀ hx (by omega)
    have h := Nat.sub_add_cancel (show 1 ≤ x by omega)
    have := Nat.mul_le_mul (show 1 ≤ x-1 by omega) (show 1 ≤ x^(v+2)-1 by omega)
    nlinarith [Nat.sub_add_cancel hp.le, Nat.sub_add_cancel (show 1 ≤ x^(v+2)*x by exact Nat.mul_pos (by omega) (by omega))]

/-- For two positive exponents the larger Mersenne number has a prime
factor outside the support of the smaller one. -/
theorem fresh_prime {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^n-1 ∧ ¬ p ∣ 2^m-1 := by
  by_contra! h
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_right m n
  change n = g*s at hs
  have hgm : g ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)
  have hs' : 1 < s := by
    by_contra! hl
    interval_cases s <;> simp_all <;> omega
  let x := 2^g
  have hx : 1 < x := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hg.ne'
  have foldpow : x^s = 2^n := by dsimp [x]; rw [← pow_mul, ← hs]
  have hpos : 0 < x^s-1 := by have := one_lt_pow₀ hx (show s≠0 by omega); omega
  have hprod : 0 < (x-1)*s := Nat.mul_pos (by omega) (by omega)
  have hd : x^s-1 ∣ (x-1)*s := by
    apply (Nat.factorization_prime_le_iff_dvd hpos.ne' hprod.ne').mp
    intro p hp
    by_cases hz : p ∣ x^s-1
    · have hzn := hz
      rw [foldpow] at hzn
      have hzg : p ∣ x-1 := by
        have both := Nat.dvd_gcd (h p hp hzn) hzn
        simpa [Nat.pow_sub_one_gcd_pow_sub_one,x,g] using both
      have hpx : ¬ p ∣ x := by
        intro hbad
        have both := Nat.dvd_sub hbad hzg
        rw [show x-(x-1) = 1 by omega] at both
        exact hp.not_dvd_one both
      have hodd : Odd p := hp.odd_of_ne_two (by
        rintro rfl
        exact hpx (dvd_pow_self 2 hg.ne'))
      let : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul (by omega : x-1≠0) (by omega : s≠0), Finsupp.add_apply]
      simp only [Nat.factorization_def _ hp]
      exact le_of_eq (by simpa using padicValNat.pow_sub_pow hodd hx hzg hpx (n:=s) (by omega))
    · simp [Nat.factorization_eq_zero_of_not_dvd hz]
  exact (growth hx hs').not_ge (Nat.le_of_dvd hprod hd)



/-- The odd prime support of a Mersenne number determines divisibility
of its exponent. Uses the earlier A178169 prime-support lemma. -/
theorem exponent_dvd_of_support {d m : ℕ} (hd : 0 < d)
    (support : ∀ p : ℕ, p.Prime → p ∣ 2^d-1 → p ∣ 2^m-1) : d ∣ m := by
  let g := d.gcd m
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have gle : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_left d m)
  by_contra fail
  have lt : g < d := by
    have ne : g ≠ d := fun h => fail (h ▸ Nat.gcd_dvd_right d m)
    omega
  obtain ⟨p,hp,pd,pg⟩ := fresh_prime gpos lt
  exact pg (by simpa [Nat.pow_sub_one_gcd_pow_sub_one,g] using Nat.dvd_gcd pd (support p hp pd))

def Smooth (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 11
def Family (n : ℕ) : Prop := ∃ a c : ℕ, c ∈ [1,3,5,21] ∧ n=2^a*c

private theorem terminal_core {x e : ℕ} (hx : x%2=1) (hs : Smooth x)
    (eq : 3*x+1=2^e) : x=1 ∨ x=5 ∨ x=21 := by
  have en : 0<e := by by_contra! h; simp [show e=0 by omega] at eq; omega
  have ee : 2^e-1=3*x := by omega
  have div := exponent_dvd_of_support (m:=60) en (by
    intro p hp h
    rw [ee] at h
    rcases hp.dvd_mul.mp h with h | h
    · have hp3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h
      rcases hp3 with h|rfl
      · exact (hp.ne_one h).elim
      · decide
    · have bound := hs p hp h
      have ne : p ≠ 2 := by rintro rfl; omega
      interval_cases p <;> first | decide | contradiction)
  have he := Nat.le_of_dvd (by decide : 0<60) div
  have tests : ∀ i : Fin 61, i.val ∣ 60 → 2^i.val%3=1 →
      ¬13 ∣ 2^i.val-1 → ¬31 ∣ 2^i.val-1 → i.val=2 ∨ i.val=4 ∨ i.val=6 := by decide
  have avoid (p : ℕ) (hp : p.Prime) (hb : 11<p) : ¬p ∣ 2^e-1 := by
    rw [ee]; intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0<3) h; omega
    · have := hs p hp h; omega
  rcases tests ⟨e,by omega⟩ div (by change 2^e%3=1; omega)
      (avoid 13 (by decide) (by decide)) (avoid 31 (by decide) (by decide)) with h|h|h <;>
    change e=_ at h <;> subst e <;> norm_num at eq <;> omega

private theorem five_core {x e : ℕ} (hx : x%2=1) (hs : Smooth x)
    (eq : 3*x+1=2^e*5) : x=3 := by
  have residues (j : ℕ) : (2^j*5)%7 ∈ [3,5,6] ∧
      (2^j*5)%33 ∈ [5,10,20,7,14,28,23,13,26,19] := by
    induction j with
    | zero => decide
    | succ j ih =>
      have advance (q : ℕ) (u : List ℕ) (hq : 0<q)
          (closed : ∀ i : Fin q, i.val∈u → (i.val*2)%q∈u)
          (mem : (2^j*5)%q∈u) : (2^(j+1)*5)%q∈u := by
        have h := closed ⟨_,Nat.mod_lt (2^j*5) hq⟩ mem
        change ((2^j*5%q)*2)%q∈u at h
        rw [Nat.mod_mul_mod] at h
        simpa [pow_succ, Nat.mul_right_comm] using h
      exact ⟨advance 7 _ (by decide) (by decide) ih.1,
        advance 33 _ (by decide) (by decide) ih.2⟩
  obtain ⟨r7,r11⟩ := residues e
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at r7 r11
  have ex7 : ¬7∣x := by omega
  have ex11 : ¬11∣x := by omega
  have ex5 : ¬5∣x := by omega
  have pow3 := Nat.eq_prime_pow_of_unique_prime_dvd (n:=x) (p:=3) (by omega) (by
    intro p hp h
    have hi := hs p hp h
    interval_cases p <;> first | rfl | omega | norm_num at hp)
  let b := x.primeFactorsList.length
  have mod8 (b : ℕ) : 3^b%8=1 ∨ 3^b%8=3 := by
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ]; omega
  have small : e≤2 := by
    by_contra! big
    have d : 8 ∣ 2^e := (pow_dvd_pow 2 big : 2^3∣2^e)
    have h := mod8 b
    change x=3^b at pow3
    have := d.trans (dvd_mul_right (2^e) 5)
    omega
  interval_cases e <;> norm_num at eq <;> omega

private theorem previous {n : ℕ} (hs : Smooth n) (h : Family (collatz n)) : Family n := by
  obtain ⟨a,c,hc,eq⟩ := h
  unfold collatz at eq
  split at eq
  next even => exact ⟨a+1,c,hc,by rw [pow_succ',Nat.mul_assoc]; omega⟩
  next odd =>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · rw [Nat.mul_one] at eq
      rcases terminal_core (by omega) hs eq with h|h|h <;> subst n <;>
        first | exact ⟨0,1,by decide,by decide⟩ | exact ⟨0,5,by decide,by decide⟩ | exact ⟨0,21,by decide,by decide⟩
    · omega
    · have h := five_core (by omega) hs eq
      exact ⟨0,3,by decide,by simpa using h⟩
    · omega


private abbrev Hits (n : ℕ) := ∃ k, collatz^[k] n = 1

private theorem product_step {n : ℕ} (hn : n ≠ 1) (ht : Hits (collatz n)) :
    trajProd n = n*trajProd (collatz n) := by
  classical
  have hit : Hits n := ⟨Nat.find ht+1, by rw [iterate_succ_apply]; exact Nat.find_spec ht⟩
  have first : Nat.find hit = Nat.find ht+1 := by
    apply le_antisymm (Nat.find_min' hit (by rw [iterate_succ_apply]; exact Nat.find_spec ht))
    obtain ⟨j,hj⟩ : ∃ j, Nat.find hit=j+1 := by
      cases h : Nat.find hit with
      | zero => have := Nat.find_spec hit; simp [h,hn] at this
      | succ j => exact ⟨j,rfl⟩
    rw [hj]
    apply Nat.succ_le_succ (Nat.find_min' ht _)
    have h := Nat.find_spec hit
    rwa [hj,iterate_succ_apply] at h
  rw [trajProd, dif_pos hit,first, Finset.prod_range_succ',trajProd,dif_pos ht]
  simp [iterate_succ_apply, Nat.mul_comm]

private theorem classify {n k : ℕ} (hit : collatz^[k] n=1) (hs : Smooth (trajProd n)) :
    Family n := by
  induction k generalizing n with
  | zero =>
    change n=1 at hit
    exact ⟨0,1,by decide,by simpa using hit⟩
  | succ k ih =>
    by_cases hn : n=1
    · exact ⟨0,1,by decide,by simpa using hn⟩
    rw [iterate_succ_apply] at hit
    have eq := product_step hn ⟨k,hit⟩
    rw [eq] at hs
    exact previous (fun p hp h => hs p hp (h.trans (dvd_mul_right _ _)))
      (ih hit (fun p hp h => hs p hp (h.trans (dvd_mul_left _ _))))

private theorem product_at {n k : ℕ} (hit : collatz^[k] n=1)
    (first : ∀ i : Fin k, collatz^[i.val] n ≠ 1) :
    trajProd n = ∏ i ∈ Finset.range (k+1), collatz^[i] n := by
  classical
  let h : Hits n := ⟨k,hit⟩
  have e : Nat.find h=k := by
    apply le_antisymm (Nat.find_min' h hit)
    by_contra! hlt
    exact first ⟨_,hlt⟩ (Nat.find_spec h)
  rw [trajProd,dif_pos h,e]

private def cores := [1,3,5,21]
private def base (c : ℕ) := if c=1 then 1 else if c=3 then 153600 else if c=5 then 5120 else 44040192
private theorem base_data {c : ℕ} (hc : c ∈ cores) : Hits c ∧ trajProd c=base c ∧ 0<c := by
  simp only [cores,List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  all_goals
    first | (refine ⟨⟨0,by decide⟩,(product_at (k:=0) (by decide) (by decide)).trans (by decide),by decide⟩)
          | (refine ⟨⟨7,by decide⟩,(product_at (k:=7) (by decide) (by decide)).trans (by decide),by decide⟩)
          | (refine ⟨⟨5,by decide⟩,(product_at (k:=5) (by decide) (by decide)).trans (by decide),by decide⟩)

private theorem data_dyadic {c : ℕ} (hc : c ∈ cores) (a : ℕ) :
    Hits (2^a*c) ∧ 0<trajProd (2^a*c) ∧
    ∀ p : ℕ, p.Prime → p≠2 → (p∣trajProd (2^a*c) ↔ p∣base c) := by
  obtain ⟨hit,hval,hpos⟩ := base_data hc
  have bpos : 0<base c := by unfold base; split_ifs <;> decide
  induction a with
  | zero => simpa [hval] using (show Hits c ∧ 0<base c ∧ ∀ p : ℕ, p.Prime → p≠2 →
        (p∣base c ↔ p∣base c) from ⟨hit,bpos,fun _ _ _ => Iff.rfl⟩)
  | succ a ih =>
    let x := 2^a*c
    have pos : 0<x := by dsimp [x]; positivity
    rw [pow_succ',Nat.mul_assoc]
    have step : collatz (2*x)=x := by simp [collatz]
    have px : trajProd (2*x) = 2*x*trajProd x := by
      apply (product_step (n:=2*x) (by omega) (by rw [step]; exact ih.1)).trans
      rw [step]
    obtain ⟨j,hj⟩ := ih.1
    refine ⟨⟨j+1,by change collatz^[j+1] (2*x)=1; rw [iterate_succ_apply,step]; exact hj⟩,
      ?_,?_⟩
    · change 0<trajProd (2*x)
      rw [px]; exact Nat.mul_pos (by omega) ih.2.1
    intro p hp h2
    have no : ¬p∣2 := fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one h2
    have corediv : c∣base c := by
      simp only [cores,List.mem_cons,List.mem_nil_iff,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> decide
    change p∣trajProd (2*x) ↔ _
    rw [px,hp.dvd_mul]
    constructor
    · rintro (h|h)
      · have d := (hp.dvd_mul.mp h).resolve_left no
        have dc := (hp.dvd_mul.mp d).resolve_left (fun f => no (hp.dvd_of_dvd_pow f))
        exact dc.trans corediv
      · exact (ih.2.2 p hp h2).mp h
    · exact fun h => Or.inr ((ih.2.2 p hp h2).mpr h)

private theorem growing {c : ℕ} (hc : c ∈ cores) : StrictMono (fun a : ℕ => trajProd (2^a*c)) := by
  apply strictMono_nat_of_lt_succ; intro a
  let x := 2^a*c
  obtain ⟨h,px,_⟩ := data_dyadic hc a
  have cp := (base_data hc).2.2
  have pos : 0<x := by dsimp [x]; positivity
  have eq : collatz (2*x)=x := by simp [collatz]
  rw [pow_succ',Nat.mul_assoc]
  change trajProd x < trajProd (2*x)
  rw [product_step (n:=2*x) (by omega) (by rw [eq]; exact h),eq]
  exact lt_mul_of_one_lt_left px (by omega)

/-- Exact prime support classification on all first-arrival trajectories. -/
theorem smooth_iff_family {n : ℕ} (hit : ∃ k, collatz^[k] n=1) : Smooth (trajProd n) ↔ Family n := by
  constructor
  · obtain ⟨k,h⟩ := hit; exact classify h
  rintro ⟨a,c,hc,rfl⟩ p hp d
  by_cases h2 : p=2
  · omega
  have h := ((data_dyadic hc a).2.2 p hp h2).mp d
  have db : base c ∣ 210^21 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  have sm : p∣2*3*5*7 := hp.dvd_of_dvd_pow (h.trans db)
  simp only [hp.dvd_mul] at sm
  rcases sm with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

private theorem distinguish {a b c d : ℕ} (hc : c∈cores) (hd : d∈cores)
    (eq : trajProd (2^a*c)=trajProd (2^b*d)) : c=d := by
  have pp (p : ℕ) (hp : p.Prime) (ne : p≠2) : p∣base c ↔ p∣base d := by
    rw [← (data_dyadic hc a).2.2 p hp ne,eq,(data_dyadic hd b).2.2 p hp ne]
  have h3 := pp 3 (by decide) (by decide)
  have h5 := pp 5 (by decide) (by decide)
  have h7 := pp 7 (by decide) (by decide)
  simp only [cores,List.mem_cons,List.mem_nil_iff,or_false] at hc hd
  rcases hc with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;>
    first | rfl | norm_num [base] at *

/-- Global uniqueness for each dyadic multiple of 1, 3, 5 or 21,
against any positive terminating start, without a size bound. -/
theorem unique_product {m n : ℕ} (hm : Family m) (hn : ∃ k, collatz^[k] n=1)
    (eq : trajProd m=trajProd n) : m=n := by
  obtain ⟨a,c,hc,rfl⟩ := hm
  have hs := (smooth_iff_family (data_dyadic hc a).1).mpr ⟨a,c,hc,rfl⟩
  rw [eq] at hs
  obtain ⟨b,d,hd,rfl⟩ := (smooth_iff_family hn).mp hs
  obtain rfl := distinguish hc hd eq
  rw [(growing hc).injective eq]

end CollatzTrajectoryProducts

theorem OMA.solution : OMA.R_oeis_a178169_R1.H1 := by
  intro m n hm hn mh nh small eq
  exact CollatzTrajectoryProducts.unique_product
    ((CollatzTrajectoryProducts.smooth_iff_family mh).mp small) nh eq
