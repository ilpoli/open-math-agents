import OMAStatements.S_oeis_a178169

/-!
# Finite tests for equality of Collatz trajectory products
Credit: @ilpoli

Writing a start as an odd core times a power of two gives a triangular
2-adic valuation increment. Unequal shifts are bounded by the difference
of the valuations of the core products. For equal shifts, a power of the
larger reduced core divides the smaller core's product. Each ordered pair
of distinct odd cores therefore requires only a finite check.
-/

namespace OMA.R_oeis_a178169_R1
open OMA.S_oeis_a178169 Function

/-- Injectivity when the common product has no prime divisor above 11. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → (∃ i, collatz^[i] m=1) → (∃ j, collatz^[j] n=1) →
    (∀ p : ℕ, p.Prime → p ∣ trajProd m → p≤11) → trajProd m=trajProd n → m=n

/-- A finite collection of integer tests for each pair of ordered odd
cores whose smaller core has a prime above 11 in its trajectory product. -/
def H2 : Prop :=
  ∀ u v : ℕ, Odd u → Odd v → u<v → (∃ i, collatz^[i] u=1) → (∃ j, collatz^[j] v=1) →
    (∃ p : ℕ, p.Prime ∧ 11<p ∧ p∣trajProd u) →
    let U := trajProd u
    let V := trajProd v
    let bound := max (Nat.dist (U.factorization 2) (V.factorization 2)) (Nat.log 2 U)
    ∀ a ≤ bound, ∀ b ≤ bound,
      2^((a+1).choose 2)*u^a*U ≠ 2^((b+1).choose 2)*v^b*V

theorem double_data (u : ℕ) :
    ((∃ t, collatz^[t] (2*u)=1) ↔ ∃ t, collatz^[t] u=1) ∧
    ((∃ t, collatz^[t] u=1) → trajProd (2*u)=2*u*trajProd u) := by
  classical
  have shift (t : ℕ) : collatz^[t+1] (2*u)=collatz^[t] u := by
    rw [iterate_succ_apply,show collatz (2*u)=u by simp [collatz]]
  constructor
  · constructor
    · rintro ⟨j,h⟩
      cases j with
      | zero => change 2*u=1 at h; omega
      | succ j => exact ⟨j,(shift j).symm.trans h⟩
    · rintro ⟨j,h⟩; exact ⟨j+1,(shift j).trans h⟩
  intro hit
  have reaches : ∃ t, collatz^[t] (2*u)=1 := ⟨Nat.find hit+1,(shift _).trans (Nat.find_spec hit)⟩
  have first : Nat.find reaches=Nat.find hit+1 := by
    apply le_antisymm (Nat.find_min' reaches ((shift _).trans (Nat.find_spec hit)))
    obtain ⟨j,hj⟩ : ∃ j, Nat.find reaches=j+1 := by
      cases h : Nat.find reaches with
      | zero => have no := Nat.find_spec reaches; rw [h,iterate_zero_apply] at no; omega
      | succ j => exact ⟨j,rfl⟩
    have e := Nat.find_spec reaches
    rw [hj,shift] at e
    rw [hj]; exact Nat.succ_le_succ (Nat.find_min' hit e)
  rw [trajProd,dif_pos reaches,first,Finset.prod_range_succ',trajProd,dif_pos hit]
  simp only [shift,iterate_zero_apply]
  exact Nat.mul_comm _ _

private theorem dyadic (u : ℕ) (a : ℕ) :
    ((∃ t, collatz^[t] (2^a*u)=1) ↔ ∃ t, collatz^[t] u=1) ∧
    ((∃ t, collatz^[t] u=1) → trajProd (2^a*u)=2^((a+1).choose 2)*u^a*trajProd u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc]
    obtain ⟨d,p⟩ := double_data (2^a*u)
    refine ⟨d.trans ih.1,fun h => ?_⟩
    rw [p (ih.1.mpr h),ih.2 h,Nat.choose_succ_succ (a+1) 1,Nat.choose_one_right,
      pow_add,pow_succ,pow_succ]
    ring

private theorem product_pos {u : ℕ} (hu : 0<u) (h : ∃ t, collatz^[t] u=1) : 0<trajProd u := by
  classical
  rw [trajProd,dif_pos h]
  have sp (x : ℕ) (hx : 0 < x) : 0 < collatz x := by unfold collatz; split <;> omega
  have pos (i : ℕ) : 0 < collatz^[i] u := by
    induction i with
    | zero => exact hu
    | succ i ih => rw [iterate_succ_apply']; exact sp _ ih
  exact Finset.prod_pos (fun i _ => pos i)

private theorem valuation {u U : ℕ} (ou : Odd u) (hU : 0<U) (a : ℕ) :
    (2^((a+1).choose 2)*u^a*U).factorization 2 = (a+1).choose 2 + U.factorization 2 := by
  have pos : 0<u := ou.pos
  have no : ¬2∣u := by have := Nat.odd_iff.mp ou; omega
  rw [Nat.factorization_mul (by positivity) hU.ne',
      Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd no,Nat.prime_two.factorization_self]

private theorem shift_gap {a b x y : ℕ} (lt : a<b)
    (eq : (a+1).choose 2+x=(b+1).choose 2+y) : b ≤ Nat.dist x y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  rw [Nat.choose_succ_succ (j+1) 1,Nat.choose_one_right] at eq
  change (a+1).choose 2+x=(j+1)+(j+1).choose 2+y at eq
  have := Nat.choose_le_choose 2 (show a+1≤j+1 by omega)
  unfold Nat.dist
  omega

private theorem equal_shift_bound {u v U V a : ℕ} (hu : 0<u) (lt : u<v)
    (hU : 0<U) (eq : u^a*U=v^a*V) : a ≤ Nat.log 2 U := by
  let g := u.gcd v
  let r := u/g
  let s := v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hu
  have ru : r*g=u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  have sv : s*g=v := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
  have rs : r<s := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    omega
  have rp : r≠0 := by intro h; rw [h,zero_mul] at ru; omega
  have rel : g^a*(r^a*U)=g^a*(s^a*V) := by
    calc g^a*(r^a*U) = (r*g)^a*U := by rw [mul_pow]; ring
         _ = (s*g)^a*V := by rwa [ru,sv]
         _ = _ := by rw [mul_pow]; ring
  have red := Nat.mul_left_cancel (pow_pos gp a) rel
  have cop : s.Coprime r := (Nat.coprime_div_gcd_div_gcd gp).symm
  have divides : s^a∣U := (cop.pow a a).dvd_of_dvd_mul_left (red ▸ dvd_mul_right _ _)
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left ((Nat.succ_le_succ (Nat.pos_of_ne_zero rp)).trans (Nat.succ_le_of_lt rs)) a).trans (Nat.le_of_dvd hU divides))

private theorem bounded {u v U V a b : ℕ} (ou : Odd u) (ov : Odd v) (lt : u<v)
    (hU : 0<U) (hV : 0<V)
    (eq : 2^((a+1).choose 2)*u^a*U=2^((b+1).choose 2)*v^b*V) :
    let B := max (Nat.dist (U.factorization 2) (V.factorization 2)) (Nat.log 2 U)
    a≤B ∧ b≤B := by
  have e := congrArg (fun w : ℕ => w.factorization 2) eq
  simp only [valuation ou hU,valuation ov hV] at e
  dsimp only
  rcases lt_trichotomy a b with h|rfl|h
  · have := shift_gap h e; omega
  · simp only [Nat.mul_assoc] at eq
    have := equal_shift_bound ou.pos lt hU (Nat.mul_left_cancel (by positivity) eq)
    omega
  · have hh := shift_gap h e.symm
    rw [Nat.dist_comm] at hh
    omega

private theorem ordered {a b u v : ℕ} (h1 : H1) (h2 : H2) (ou : Odd u) (ov : Odd v)
    (lt : u<v) (mhit : ∃ t, collatz^[t] (2^a*u)=1) (nhit : ∃ t, collatz^[t] (2^b*v)=1)
    (eq : trajProd (2^a*u)=trajProd (2^b*v)) : 2^a*u=2^b*v := by
  obtain ⟨cu,pu⟩ := dyadic u a
  obtain ⟨cv,pv⟩ := dyadic v b
  have hu := cu.mp mhit
  have hv := cv.mp nhit
  by_cases large : ∃ p : ℕ, p.Prime ∧ 11<p ∧ p∣trajProd u
  · rw [pu hu,pv hv] at eq
    obtain ⟨ba,bb⟩ := bounded ou ov lt (product_pos ou.pos hu) (product_pos ov.pos hv) eq
    exact (h2 u v ou ov lt hu hv large a ba b bb eq).elim
  · apply h1 _ _ (Nat.mul_pos (by positivity) ou.pos) (Nat.mul_pos (by positivity) ov.pos) mhit nhit _ eq
    intro p hp d
    by_contra! big
    rw [pu hu] at d
    have hd : p∣trajProd u := by
      rcases hp.dvd_mul.mp d with h|h
      · rcases hp.dvd_mul.mp h with h|h
        · have := Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow h); omega
        · have du := hp.dvd_of_dvd_pow h
          classical
          rw [trajProd,dif_pos hu,Finset.prod_range_succ']
          exact du.trans (dvd_mul_left _ _)
      · exact h
    exact large ⟨p,hp,big,hd⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178169.main := by
  intro h1 h2 m n hm hn mh nh eq
  obtain ⟨a,u,ou,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m≠0)
  obtain ⟨b,v,ov,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  rcases lt_trichotomy u v with h|rfl|h
  · exact ordered h1 h2 ou ov h mh nh eq
  · obtain ⟨cu,pu⟩ := dyadic u a
    have hit := cu.mp mh
    rw [pu hit,(dyadic u b).2 hit] at eq
    have e := congrArg (fun w : ℕ => w.factorization 2) eq
    simp only [valuation ou (product_pos ou.pos hit)] at e
    rcases lt_trichotomy a b with h|rfl|h
    · have hh := shift_gap h e; simp at hh; omega
    · rfl
    · have hh := shift_gap h e.symm; simp at hh; omega
  · exact (ordered h1 h2 ov ou h nh mh eq.symm).symm

/-- Conversely, each test is necessary for injectivity. -/
theorem tests_of_injective (root : type_of% @OMA.S_oeis_a178169.main) : H1 ∧ H2 := by
  constructor
  · intro m n hm hn mh nh _ eq
    exact root m n hm hn mh nh eq
  intro u v ou ov lt hu hv _
  dsimp only
  intro a _ b _ eq
  obtain ⟨mu,pu⟩ := dyadic u a
  obtain ⟨mv,pv⟩ := dyadic v b
  rw [← pu hu,← pv hv] at eq
  have starts := root _ _ (Nat.mul_pos (by positivity) ou.pos) (Nat.mul_pos (by positivity) ov.pos)
    (mu.mpr hu) (mv.mpr hv) eq
  have exp (k w : ℕ) (hw : Odd w) : (2^k*w).factorization 2=k := by
    have no : ¬2∣w := by have := Nat.odd_iff.mp hw; omega
    rw [Nat.factorization_mul (by positivity) hw.pos.ne']
    simp [Nat.factorization_pow,Nat.factorization_eq_zero_of_not_dvd no,
      Nat.prime_two.factorization_self]
  have same := congrArg (fun z : ℕ => z.factorization 2) starts
  simp only [exp a u ou,exp b v ov] at same
  subst b
  exact lt.ne (Nat.mul_left_cancel (by positivity) starts)

end OMA.R_oeis_a178169_R1
