import OMAStatements.S_oeis_a226625

/-!
# Two even steps in primitive 3x-k cycles

Special case of OEIS A226625. The final theorem is TwoEvenCycles.at_most_two_even_ratio.
The period, positive starting values and odd parameter k > 1 are unbounded.
-/

namespace SingleEvenCycles
open OMA.S_oeis_a226625 Function

/-- The starting point is just after the single even step. -/
def Run (k x : ℤ) (a : ℕ) : Prop :=
  (∀ i < a, Odd ((T k)^[i] x)) ∧ Even ((T k)^[a] x) ∧ (T k)^[a+1] x = x

theorem scale {k x : ℤ} (hk : Odd k) (a : ℕ)
    (h : ∀ i < a, Odd ((T k)^[i] x)) :
    2^a * ((T k)^[a] x - k) = 3^a * (x-k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have prev := ih (fun i hi ↦ h i (by omega))
    have odd := h a (by omega)
    have step : 2 * T k ((T k)^[a] x) = 3 * ((T k)^[a] x) - k := by
      rw [T, if_neg (by obtain ⟨u,hu⟩ := odd; rintro ⟨v,hv⟩; omega)]
      obtain ⟨u,hu⟩ := odd
      obtain ⟨v,hv⟩ := hk
      omega
    rw [iterate_succ_apply', pow_succ, pow_succ]
    linear_combination 2^a * step + 3 * prev

def parameter (a : ℕ) : ℤ := 3^a - 2^(a+1)

theorem parameter_of_run {k x : ℤ} (hk : 1 < k) (hodd : Odd k) (hx : 0 < x)
    (hg : Int.gcd x k = 1) {a : ℕ} (h : Run k x a) : k = parameter a := by
  obtain ⟨odds,even,cycle⟩ := h
  have terminal : (T k)^[a] x = 2*x := by
    rw [iterate_succ_apply',T,if_pos even] at cycle
    obtain ⟨v,hv⟩ := even
    omega
  have eq := scale hodd a odds
  rw [terminal] at eq
  have ha : a ≠ 0 := by
    rintro rfl
    simp at terminal
    omega
  have bigger : (2:ℤ)^a < 3^a := pow_lt_pow_left₀ (by decide) (by decide) ha
  have key : parameter a * x = k * (3^a-2^a) := by
    unfold parameter
    rw [pow_succ]
    linear_combination -eq
  have pos : 0 < parameter a := pos_of_mul_pos_left
    (key ▸ mul_pos (by omega) (by linarith)) hx.le
  have kd : k ∣ parameter a :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hg).symm.dvd_of_dvd_mul_right
      ⟨_,key⟩
  have d2 : Odd (parameter a) := (show Odd (3:ℤ) by decide).pow.sub_even
    ((show Even (2:ℤ) by decide).pow_of_ne_zero (Nat.succ_ne_zero a))
  have cp : IsCoprime (parameter a) (2:ℤ) := by
    obtain ⟨v,hv⟩ := d2
    exact ⟨1,-v,by linarith⟩
  have dk : parameter a ∣ k := cp.pow_right.dvd_of_dvd_mul_right (y := k) (z := (2:ℤ)^a) (by
    refine ⟨x-k,?_⟩
    unfold parameter
    rw [pow_succ]
    linear_combination eq)
  exact Int.dvd_antisymm (by omega) pos.le kd dk

private theorem parameter_mono : StrictMono (fun a : ℕ ↦ parameter (a+1)) := by
  apply strictMono_nat_of_lt_succ
  intro a
  change parameter ((a+1)+1) > parameter (a+1)
  have h : (2:ℤ)^(a+1) < 3^(a+1) := pow_lt_pow_left₀ (by decide) (by decide) (Nat.succ_ne_zero a)
  unfold parameter
  rw [pow_succ 3 (a+1),pow_succ 2 (a+1+1),pow_succ 2 (a+1)]
  linarith

theorem same_odd_count {k x y : ℤ} (hk : 1 < k) (odd : Odd k)
    (hx : 0 < x) (hy : 0 < y) (gx : Int.gcd x k = 1) (gy : Int.gcd y k = 1)
    {a b : ℕ} (rx : Run k x a) (ry : Run k y b) : a = b := by
  have ea := parameter_of_run hk odd hx gx rx
  have eb := parameter_of_run hk odd hy gy ry
  cases a with
  | zero => norm_num [parameter] at ea; omega
  | succ a =>
    cases b with
    | zero => norm_num [parameter] at eb; omega
    | succ b => exact congrArg Nat.succ (parameter_mono.injective (ea.symm.trans eb))

theorem orient {k x : ℤ} (hc : OnPrimitiveCycle k x)
    (one : oddCount k x + 1 = minimalPeriod (T k) x) :
    ∃ z, 0 < z ∧ Int.gcd z k = 1 ∧ Run k z (oddCount k x) := by
  classical
  let p := minimalPeriod (T k) x
  let a := oddCount k x
  have hp : a+1 = p := one
  let ev := (Finset.range p).filter (fun i ↦ ¬ Odd ((T k)^[i] x))
  have card : ev.card = 1 := by
    have := (Finset.range p).card_filter_add_card_filter_not (fun i ↦ Odd ((T k)^[i] x))
    change a + ev.card = (Finset.range p).card at this
    rw [Finset.card_range] at this
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp card
  have mem : r ∈ ev := by rw [hr]; simp
  obtain ⟨bound, parity⟩ := Finset.mem_filter.mp mem
  have rlt : r < p := Finset.mem_range.mp bound
  let z := (T k)^[r+1] x
  have rot (i : ℕ) : (T k)^[i] z = (T k)^[(i+(r+1))%p] x := by
    exact (iterate_add_apply (T k) i (r+1) x).symm.trans
      ((isPeriodicPt_minimalPeriod (T k) x).iterate_mod_apply (i+(r+1))).symm
  refine ⟨z, (hc.2 (r+1)).1, (hc.2 (r+1)).2, ?_, ?_, ?_⟩
  · intro i hi
    rw [rot]
    by_contra hn
    have hmem : (i+(r+1))%p ∈ ev := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hn⟩
    rw [hr, Finset.mem_singleton] at hmem
    by_cases small : i+(r+1) < p
    · rw [Nat.mod_eq_of_lt small] at hmem; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmem
      omega
  · rw [rot, show a+(r+1) = r+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt rlt]
    exact Int.not_odd_iff_even.mp parity
  · change (T k)^[a+1] ((T k)^[r+1] x) = _
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hp]
    exact congrArg ((T k)^[r+1]) (isPeriodicPt_minimalPeriod (T k) x).eq

/-- A226625 for all primitive positive cycles with exactly one even entry each. -/
theorem one_even_ratio {k x y : ℤ} (hk : 1 < k) (odd : Odd k)
    (hx : OnPrimitiveCycle k x) (hy : OnPrimitiveCycle k y)
    (cx : oddCount k x + 1 = minimalPeriod (T k) x)
    (cy : oddCount k y + 1 = minimalPeriod (T k) y) :
    oddCount k x * minimalPeriod (T k) y = oddCount k y * minimalPeriod (T k) x := by
  obtain ⟨z,hz,gz,rz⟩ := orient hx cx
  obtain ⟨w,hw,gw,rw'⟩ := orient hy cy
  have h := same_odd_count hk odd hz hw gz gw rz rw'
  rw [← cx, ← cy, h]

end SingleEvenCycles

namespace TwoEvenArithmetic

/-- Two blocks of odd steps separated by single even steps have this primitive denominator.
Here h is the total number of odd steps and s is the shorter block. -/
def denominator (h s : ℕ) : ℕ :=
  let d := 3^h - 2^(h+2)
  d / d.gcd (3^s + 2^(s+1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem finite_check :
    ∀ a b s t : Fin 13, 2*s.val ≤ a.val → 2*t.val ≤ b.val →
      1 < denominator a s → denominator a s = denominator b t → a = b := by decide

/-- The denominator of a pair of run lengths gives a lower bound from its longest run. -/
theorem longest_run_bound (r s k : ℕ) (large : 6 ≤ r+s)
    (divides : 3^(r+s) - 2^(r+s+2) ≤ k*(3^s + 2^(s+1))) : 3^r ≤ 6*k := by
  have grow (n : ℕ) : 6 ≤ n → 8*2^n ≤ 3^n := by
    intro hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ, pow_succ]
      omega
  have half := grow (r+s) large
  rw [pow_add 2 (r+s) 2] at divides
  have hs : 2^s ≤ 3^s := Nat.pow_le_pow_left (by decide) s
  rw [pow_succ 2 s] at divides
  have hsum : 3^s + 2^s*2 ≤ 3*3^s := by omega
  have step := Nat.mul_le_mul_left k hsum
  norm_num at divides
  have ineq : 3^(r+s) ≤ 2*(k*(3*3^s)) := by omega
  rw [pow_add] at ineq
  have pos : 0 < 3^s := by positivity
  exact Nat.le_of_mul_le_mul_right (by convert ineq using 1; ring : 3^r*3^s ≤ (6*k)*3^s) pos

theorem finite_cutoff (h r k : ℕ) (hr : h ≤ 2*r) (lo : 3^r ≤ 6*k)
    (hi : k ≤ 4*3^(h/3)) : h ≤ 12 := by
  by_contra! contra
  have exp : h/3+3 ≤ r := by omega
  have p := Nat.pow_le_pow_right (n := 3) (by decide) exp
  rw [pow_add] at p
  have pos : 0 < 3^(h/3) := by positivity
  norm_num at p
  omega

private theorem modular_bound {k t : ℕ} (b : ZMod k) (step : b*2 = 3)
    (short : b^t = 4 ∨ 4*b^t = 1) : k ≤ 4*3^t := by
  have ab : b^t*2^t = 3^t := by rw [← mul_pow, step]
  have two : (2:ℕ)^t ≤ 3^t := Nat.pow_le_pow_left (by decide) t
  have pos : 0 < (3:ℕ)^t := by positivity
  have ne : (3:ℕ)^t ≠ 4*2^t := by
    obtain ⟨u,hu⟩ := (show Odd (3:ℕ) by decide).pow (n := t)
    omega
  by_contra! contra
  rcases short with fwd | rev
  · rw [fwd] at ab
    have eq : ((4*2^t : ℕ) : ZMod k) = ((3^t : ℕ) : ZMod k) := by push_cast; exact ab
    have m := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m
    exact ne m.symm
  · have eq : ((4*3^t : ℕ) : ZMod k) = ((2^t : ℕ) : ZMod k) := by
      push_cast
      rw [← ab, ← mul_assoc, rev, one_mul]
    have m := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m
    omega

/-- Two distinct odd counts with exactly two even steps force a short modular relation. -/
theorem short_relation_bound {k g h : ℕ} (b : ZMod k) (four : IsUnit (4:ZMod k))
    (step : b*2 = 3) (smaller : g < h) (gh : b^g = 4) (hh : b^h = 4) :
    k ≤ 4*3^(h/3) := by
  let d := h-g
  have sum : g+d=h := by dsimp [d]; omega
  have per : b^d=1 := by
    apply four.mul_left_cancel
    rw [← gh, ← pow_add, sum, mul_one, gh, hh]
  let r := g%d
  have rlt : r<d := Nat.mod_lt _ (by dsimp [d]; omega)
  have rem : b^r=4 := by
    have split := Nat.mod_add_div g d
    calc b^r = b^(g%d)*((b^d)^(g/d)) := by simp [per,r]
         _ = b^g := by rw [← pow_mul, ← pow_add, split]
         _ = 4 := gh
  have inv : 4*b^(d-r)=1 := by rw [← rem, ← pow_add, Nat.add_sub_of_le rlt.le, per]
  have rle : r ≤ g := Nat.mod_le _ _
  have j : r ≤ h/3 ∨ d-r ≤ h/3 := by omega
  rcases j with u|v
  · exact (modular_bound b step (Or.inl rem)).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) u))
  · exact (modular_bound b step (Or.inr inv)).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) v))

private theorem denominator_data {k h s : ℕ} (hk : 1 < k) (p : k = denominator h s) :
    2^(h+2) < 3^h ∧ k ∣ 3^h - 2^(h+2) ∧
    3^h - 2^(h+2) ≤ k*(3^s+2^(s+1)) := by
  let d := 3^h-2^(h+2)
  let a := 3^s+2^(s+1)
  change k = d / d.gcd a at p
  have eq : k*d.gcd a = d := by rw [p, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have da : 0 < d := lt_of_lt_of_le (by omega : 0 < k) (p ▸ Nat.div_le_self _ _)
  have pa : 0 < a := by dsimp [a]; positivity
  exact ⟨Nat.sub_pos_iff_lt.mp da, ⟨_,eq.symm⟩,
    show d ≤ k*a from eq.ge.trans (Nat.mul_le_mul_left k (Nat.le_of_dvd pa (Nat.gcd_dvd_right _ _)))⟩

private theorem cast_cycle {k h s : ℕ} (hk : 1 < k) (p : k = denominator h s)
    (b : ZMod k) (two : IsUnit (2:ZMod k)) (step : b*2=3) : b^h=4 := by
  obtain ⟨pos,dvd,_⟩ := denominator_data hk p
  have m : 2^(h+2) ≡ 3^h [MOD k] := (Nat.modEq_iff_dvd' pos.le).2 dvd
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr m
  push_cast at eq
  apply (two.pow h).mul_right_cancel
  rw [← mul_pow, step, ← eq, pow_add]
  ring

private theorem impossible_order {k h g s t : ℕ} (hk : 1 < k) (odd : Odd k)
    (p : k = denominator h s) (q : k = denominator g t)
    (hs : 2*s ≤ h) (ht : 2*t ≤ g) (lt : g < h) : False := by
  have two : IsUnit (2:ZMod k) := by
    exact (ZMod.isUnit_iff_coprime 2 k).2 (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rintro ⟨v,hv⟩; obtain ⟨w,hw⟩ := odd; omega))
  obtain ⟨v,hv⟩ := (show IsUnit (2:ZMod k) from two)
  let b := (3:ZMod k)*(↑v⁻¹:ZMod k)
  have step : b*2=3 := by dsimp [b]; rw [← hv, mul_assoc]; simp
  have four : IsUnit (4:ZMod k) := by convert two.pow 2 using 1; norm_num
  have upper := short_relation_bound b four step lt (cast_cycle hk q b two step)
    (cast_cycle hk p b two step)
  have bound : h ≤ 12 := by
    by_cases small : h < 6
    · omega
    let r := h-s
    have hrs : r+s=h := by dsimp [r]; omega
    have lo := longest_run_bound r s k (by omega) (hrs ▸ (denominator_data hk p).2.2)
    exact finite_cutoff h r k (by dsimp [r]; omega) lo upper
  have hh : h < 13 := by omega
  have gg : g < 13 := by omega
  have eq := finite_check ⟨h,hh⟩ ⟨g,gg⟩ ⟨s,by omega⟩ ⟨t,by omega⟩ hs ht
    (p ▸ hk) (p.symm.trans q)
  exact (Nat.ne_of_gt lt) (congrArg Fin.val eq)

/-- All two-even cyclic words of primitive denominator k>1 have the same number
of odd steps. The word may traverse the actual cycle more than once. -/
theorem equal_odd_counts {h g s t k : ℕ} (hk : 1 < k) (odd : Odd k)
    (p : k = denominator h s) (q : k = denominator g t)
    (hs : 2*s ≤ h) (ht : 2*t ≤ g) : h=g := by
  rcases lt_trichotomy h g with lt|eq|gt
  · exact (impossible_order hk odd q p ht hs lt).elim
  · exact eq
  · exact (impossible_order hk odd p q hs ht gt).elim

end TwoEvenArithmetic

namespace TwoEvenCycles
open Function OMA.S_oeis_a226625 TwoEvenArithmetic

def Block (k : ℤ) (r : ℕ) (x y : ℤ) : Prop :=
  (∀ i < r, Odd ((T k)^[i] x)) ∧ Even ((T k)^[r] x) ∧ (T k)^[r+1] x = y

private theorem terminal {k x y : ℤ} {r : ℕ} (h : Block k r x y) :
    (T k)^[r] x = 2*y := by
  obtain ⟨_, even, ending⟩ := h
  rw [iterate_succ_apply', T, if_pos even] at ending
  obtain ⟨v,hv⟩ := even
  omega

private theorem reduced {d k u a : ℕ} (hk : 0 < k) (_hu : 0 < u)
    (ha : 0 < a) (cop : k.Coprime u) (eq : d*u=k*a) : k=d/d.gcd a := by
  obtain ⟨c,hc⟩ := cop.dvd_of_dvd_mul_right (show k ∣ d*u from ⟨a,eq⟩)
  subst d
  have ca : c*u=a := Nat.eq_of_mul_eq_mul_left hk (by simpa [Nat.mul_assoc] using eq)
  have hc : 0 < c := by
    by_contra! h
    have zero : c=0 := by omega
    rw [zero,zero_mul] at ca
    omega
  subst a
  rw [Nat.mul_comm k c, Nat.gcd_mul_left, cop.gcd_eq_one, Nat.mul_one, Nat.mul_div_cancel_left _ hc]

private theorem pair_parameter {k x y : ℤ} {r s : ℕ} (hk : 1 < k) (odd : Odd k)
    (above : k < x) (gcdx : Int.gcd x k = 1)
    (fst : Block k r x y) (snd : Block k s y x) :
    k.toNat = denominator (r+s) s := by
  have f := SingleEvenCycles.scale odd r fst.1
  have g := SingleEvenCycles.scale odd s snd.1
  rw [terminal fst] at f
  rw [terminal snd] at g
  have cop : IsCoprime ((2:ℤ)^r) (3^r) := (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow
  obtain ⟨u,ux⟩ := cop.dvd_of_dvd_mul_left (show (2:ℤ)^r ∣ 3^r*(x-k) from ⟨_,f.symm⟩)
  have hu : 0 < u := pos_of_mul_pos_right (ux ▸ sub_pos.mpr above) (by positivity : 0 ≤ (2:ℤ)^r)
  have ff : 2*y-k=3^r*u := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^r≠0)
    rw [f,ux]; ring
  have eq : (3^(r+s)-2^(r+s+2))*u=k*(3^s+2^(s+1)) := by
    rw [pow_add 3 r s,pow_add 2 (r+s) 2,pow_add 2 r s,pow_succ 2 s]
    linear_combination -(3:ℤ)^s*ff - 2*g + 4*(2:ℤ)^s*ux
  have pos : 0 < (3:ℤ)^(r+s)-2^(r+s+2) := pos_of_mul_pos_left
    (eq ▸ (by positivity : 0 < k*(3^s+2^(s+1)))) hu.le
  obtain ⟨a,b,ab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr gcdx
  have copu : IsCoprime k u := ⟨a+b,a*(2:ℤ)^r,by linear_combination ab - a*ux⟩
  lift k to ℕ using (by omega : 0 ≤ k)
  lift u to ℕ using hu.le
  have cmp : (2:ℕ)^(r+s+2) ≤ 3^(r+s) := by exact_mod_cast (by omega : (2:ℤ)^(r+s+2) ≤ 3^(r+s))
  have eqn : (3^(r+s)-2^(r+s+2))*u=k*(3^s+2^(s+1)) := by
    zify [cmp]; exact eq
  have natcop : k.Coprime u := by
    have := Int.isCoprime_iff_gcd_eq_one.mp copu
    exact this
  exact reduced (by omega) (by omega) (by positivity) natcop eqn

private theorem above_parameter {k x : ℤ} (hk : 1 < k) (hc : OnPrimitiveCycle k x)
    (i : ℕ) : k < (T k)^[i] x := by
  let z := (T k)^[i] x
  have cop := (hc.2 i).2
  change Int.gcd z k = 1 at cop
  have ne : z ≠ k := by
    rintro eq
    rw [eq,Int.gcd_self] at cop
    have := Int.natCast_natAbs k
    rw [abs_of_pos (by omega)] at this
    omega
  by_contra! small
  change z ≤ k at small
  have below : z < k := by omega
  have pos (j : ℕ) : 0 < (T k)^[j] z := by
    rw [show (T k)^[j] z = (T k)^[j+i] x from (iterate_add_apply ..).symm]
    exact (hc.2 _).1
  have step {v : ℤ} (hv : 0 < v) (lt : v < k) : T k v < v := by
    unfold T
    split <;> omega
  have down (j : ℕ) : (T k)^[j+1] z < z := by
    induction j with
    | zero => simpa using step (pos 0) below
    | succ j ih =>
      rw [iterate_succ_apply']
      exact (step (pos _) (lt_trans ih below)).trans ih
  obtain ⟨p,hp,per⟩ := mem_periodicPts.mp hc.1
  have rz : (T k)^[p] z = z := by
    change (T k)^[p] ((T k)^[i] x) = _
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,per.eq]
  have lt := down (p-1)
  rw [show p-1+1=p by omega,rz] at lt
  exact lt_irrefl _ lt

private def Presented (k : ℤ) (h : ℕ) : Prop :=
  ∃ s, 2*s ≤ h ∧ k.toNat = denominator h s

private theorem from_blocks {k x y : ℤ} {r s : ℕ} (hk : 1 < k) (odd : Odd k)
    (ax : k < x) (ay : k < y) (gx : Int.gcd x k = 1) (gy : Int.gcd y k = 1)
    (fst : Block k r x y) (snd : Block k s y x) : Presented k (r+s) := by
  by_cases le : s ≤ r
  · exact ⟨s,by omega,pair_parameter hk odd ax gx fst snd⟩
  · exact ⟨r,by omega,by simpa only [Nat.add_comm s r] using pair_parameter hk odd ay gy snd fst⟩

private theorem two_presented {k x : ℤ} (hk : 1 < k) (odd : Odd k) (hc : OnPrimitiveCycle k x)
    (count : oddCount k x + 2 = minimalPeriod (T k) x) : Presented k (oddCount k x) := by
  classical
  let p := minimalPeriod (T k) x
  let a := oddCount k x
  have hp : a+2=p := count
  let f (i : ℕ) := (T k)^[i] x
  let ev := (Finset.range p).filter (fun i ↦ ¬ Odd (f i))
  have card : ev.card=2 := by
    have h := (Finset.range p).card_filter_add_card_filter_not (fun i ↦ Odd (f i))
    change a + ev.card = (Finset.range p).card at h
    rw [Finset.card_range] at h
    omega
  obtain ⟨v,w,ne,sw⟩ := Finset.card_eq_two.mp card
  obtain ⟨v,w,lt,sw⟩ : ∃ v w : ℕ, v < w ∧ ev = {v,w} := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨v,w,lt,sw⟩
    · exact ⟨w,v,gt,sw.trans (Finset.pair_comm _ _)⟩
  have mem (j : ℕ) : j < p ∧ ¬Odd (f j) ↔ j=v ∨ j=w := by
    simpa [ev,Finset.ext_iff] using (show (j∈ev) ↔ j=v ∨ j=w by rw [sw]; simp)
  have mv := (mem v).2 (Or.inl rfl)
  have mw := (mem w).2 (Or.inr rfl)
  have add (i j : ℕ) : (T k)^[i] (f j) = f (i+j) := (iterate_add_apply ..).symm
  have wrap (i : ℕ) : f (i+p)=f i := by
    change (T k)^[i+p] x = _
    rw [iterate_add_apply,(isPeriodicPt_minimalPeriod (T k) x).eq]
  let r := w-(v+1)
  let s := p+v-(w+1)
  have hr : r+(v+1)=w := by dsimp [r]; omega
  have hs : s+(w+1)=v+p := by dsimp [s]; omega
  have first : Block k r (f (v+1)) (f (w+1)) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [add]
      by_contra h
      have := (mem (i+(v+1))).1 ⟨by omega,h⟩
      omega
    · rw [add,hr]; exact Int.not_odd_iff_even.mp mw.2
    · rw [add,show r+1+(v+1)=w+1 by omega]
  have second : Block k s (f (w+1)) (f (v+1)) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [add]
      by_contra h
      by_cases small : i+(w+1)<p
      · have := (mem _).1 ⟨small,h⟩; omega
      · let j := i+(w+1)-p
        have hj : i+(w+1)=j+p := by dsimp [j]; omega
        rw [hj,wrap] at h
        have := (mem j).1 ⟨by omega,h⟩
        omega
    · rw [add,hs,wrap]; exact Int.not_odd_iff_even.mp mv.2
    · rw [add,show s+1+(w+1)=v+1+p by omega,wrap]
  have res := from_blocks hk odd (above_parameter hk hc (v+1)) (above_parameter hk hc (w+1))
    (hc.2 (v+1)).2 (hc.2 (w+1)).2 first second
  change Presented k a
  rwa [show a=r+s by omega]

private theorem one_presented {k x : ℤ} (hk : 1 < k) (odd : Odd k) (hc : OnPrimitiveCycle k x)
    (count : oddCount k x + 1 = minimalPeriod (T k) x) :
    Presented k (oddCount k x + oddCount k x) := by
  let a := oddCount k x
  obtain ⟨z,hz,gz,run⟩ := SingleEvenCycles.orient hc count
  have par := SingleEvenCycles.parameter_of_run hk odd hz gz run
  change k=3^a-2^(a+1) at par
  have block : Block k a z z := run
  have scale := SingleEvenCycles.scale odd a block.1
  rw [terminal block] at scale
  have eq : k*(z-k)=2^a*k := by
    rw [pow_succ] at par
    linear_combination (z-k)*par - scale
  have diff : z-k=2^a := mul_left_cancel₀ (by omega : k≠0)
    (eq.trans (mul_comm _ _))
  have above : k<z := by
    have hp : 0 < (2:ℤ)^a := by positivity
    omega
  exact from_blocks hk odd above above gz gz block block

private theorem odd_lt_period {k x : ℤ} (hk : 1 < k) (odd : Odd k) (hc : OnPrimitiveCycle k x) :
    oddCount k x < minimalPeriod (T k) x := by
  classical
  let p := minimalPeriod (T k) x
  let idx := Finset.range p
  let odds := idx.filter (fun i ↦ Odd ((T k)^[i] x))
  have le : odds.card ≤ p := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  change odds.card < p
  by_contra! contra
  have all : odds=idx := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    change (Finset.range p).card ≤ odds.card; rwa [Finset.card_range])
  have scale := SingleEvenCycles.scale odd p (x:=x) (by
    intro i hi
    have mem : i ∈ odds := all ▸ Finset.mem_range.mpr hi
    exact (Finset.mem_filter.mp mem).2)
  rw [(isPeriodicPt_minimalPeriod (T k) x).eq] at scale
  have pos : 0 < x-k := by simpa using sub_pos.mpr (above_parameter hk hc 0)
  have ne : p ≠ 0 := (minimalPeriod_pos_of_mem_periodicPts hc.1).ne'
  have strict : (2:ℤ)^p < 3^p := pow_lt_pow_left₀ (by decide) (by decide) ne
  exact (ne_of_lt (mul_lt_mul_of_pos_right strict pos)) scale

private theorem presented_counts {k x : ℤ} (hk : 1 < k) (odd : Odd k) (hc : OnPrimitiveCycle k x)
    (bound : minimalPeriod (T k) x ≤ oddCount k x + 2) :
    (Presented k (oddCount k x) ∧ minimalPeriod (T k) x = oddCount k x+2) ∨
    (Presented k (oddCount k x+oddCount k x) ∧ minimalPeriod (T k) x = oddCount k x+1) := by
  have lt := odd_lt_period hk odd hc
  by_cases two : oddCount k x+2 = minimalPeriod (T k) x
  · exact Or.inl ⟨two_presented hk odd hc two,two.symm⟩
  · have one : oddCount k x+1 = minimalPeriod (T k) x := by omega
    exact Or.inr ⟨one_presented hk odd hc one,one.symm⟩

/-- A226625 for every pair of positive primitive cycles with at most two even
entries each. Both k and both minimal periods are unrestricted. -/
theorem at_most_two_even_ratio {k x y : ℤ} (hk : 1 < k) (odd : Odd k)
    (hx : OnPrimitiveCycle k x) (hy : OnPrimitiveCycle k y)
    (bx : minimalPeriod (T k) x ≤ oddCount k x+2)
    (by' : minimalPeriod (T k) y ≤ oddCount k y+2) :
    oddCount k x * minimalPeriod (T k) y = oddCount k y * minimalPeriod (T k) x := by
  have eq {a b : ℕ} (u : Presented k a) (v : Presented k b) : a=b := by
    obtain ⟨s,sh,p⟩ := u
    obtain ⟨t,tg,q⟩ := v
    have ko : Odd k.toNat := by
      obtain ⟨j,hj⟩ := odd
      exact ⟨j.toNat,by omega⟩
    exact equal_odd_counts (by omega) ko p q sh tg
  rcases presented_counts hk odd hx bx with ⟨px,lx⟩|⟨px,lx⟩ <;>
    rcases presented_counts hk odd hy by' with ⟨py,ly⟩|⟨py,ly⟩ <;>
    rw [lx,ly] <;> have h := eq px py <;> nlinarith

end TwoEvenCycles

#print axioms TwoEvenCycles.at_most_two_even_ratio
