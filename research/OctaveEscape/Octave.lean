import Mathlib

namespace CollatzOctave

def InBand (B x : ℕ) : Prop := B ≤ x ∧ x < 2*B

/-- Count divisions by four, i.e. crossings of the cut in the lifted interval. -/
def winding (B : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => winding B x j + if 4*B ≤ 3*x j+1 then 1 else 0

def Trace (B d : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ j ≤ d, InBand B (x j)) ∧ ∀ j < d,
    3*x j+1 = (if 4*B ≤ 3*x j+1 then 4 else 2) * x (j+1)

/-- In an octave, positivity of the halving exponent leaves just two branches. -/
theorem trace_of_syracuse {B d : ℕ} {x e : ℕ → ℕ}
    (band : ∀ j ≤ d, InBand B (x j))
    (h : ∀ j < d, 0 < e j ∧ 3*x j+1 = 2^(e j)*x (j+1)) : Trace B d x := by
  refine ⟨band, fun j hj => ?_⟩
  obtain ⟨he,eq⟩ := h j hj
  obtain ⟨xl,xh⟩ := band j hj.le
  obtain ⟨yl,yh⟩ := band (j+1) hj
  have he2 : e j ≤ 2 := by
    by_contra! hbig
    have eight : 8 ≤ 2^(e j) := Nat.pow_le_pow_right (by decide : 0 < 2) hbig
    have := Nat.mul_le_mul_right (x (j+1)) eight
    omega
  rcases (show e j = 1 ∨ e j = 2 by omega) with hh|hh <;>
    rw [hh] at eq <;> norm_num at eq <;> split <;> omega

private def Before (a x b y : ℕ) : Prop := a < b ∨ (a = b ∧ x ≤ y)

private theorem before_step {B a b x y u v : ℕ} (h : Before a x b y)
    (hx : InBand B x) (hy : InBand B y) (hv : InBand B v)
    (ex : 3*x+1 = (if 4*B ≤ 3*x+1 then 4 else 2)*u)
    (ey : 3*y+1 = (if 4*B ≤ 3*y+1 then 4 else 2)*v) :
    Before (a + if 4*B ≤ 3*x+1 then 1 else 0) u
           (b + if 4*B ≤ 3*y+1 then 1 else 0) v := by
  unfold Before InBand at *
  split_ifs at * <;> omega

private theorem lift_order {B d : ℕ} {x y : ℕ → ℕ}
    (hx : Trace B d x) (hy : Trace B d y) (a b : ℕ) (h : Before a (x 0) b (y 0))
    {j : ℕ} (hj : j ≤ d) :
    Before (a+winding B x j) (x j) (b+winding B y j) (y j) := by
  induction j with
  | zero => simpa [winding] using h
  | succ k ih =>
    have hk : k < d := hj
    simpa [winding, Nat.add_assoc] using before_step (ih hk.le)
      (hx.1 _ hk.le) (hy.1 _ hk.le) (hy.1 _ hj) (hx.2 k hk) (hy.2 k hk)

private theorem wind_bounds {B d : ℕ} {x y : ℕ → ℕ} (hx : Trace B d x) (hy : Trace B d y)
    (h : x 0 ≤ y 0) {j : ℕ} (hj : j ≤ d) :
    winding B x j ≤ winding B y j ∧ winding B y j ≤ winding B x j+1 := by
  have lo := lift_order hx hy 0 0 (Or.inr ⟨rfl,h⟩) hj
  have hi := lift_order hy hx 0 1 (Or.inl (by decide)) hj
  unfold Before at lo hi
  omega

/-- The sum of the first d winding counts records the entire word on each ordered family. -/
def signature (B d : ℕ) (x : ℕ → ℕ) := ∑ j ∈ Finset.range d, winding B x (j+1)

private theorem sig_bounds {B d : ℕ} {x y : ℕ → ℕ} (hx : Trace B d x) (hy : Trace B d y)
    (h : x 0 ≤ y 0) :
    signature B d x ≤ signature B d y ∧ signature B d y ≤ signature B d x+d := by
  constructor
  · exact Finset.sum_le_sum fun j hj => (wind_bounds hx hy h (Finset.mem_range.mp hj)).1
  · calc
      _ ≤ ∑ j ∈ Finset.range d, (winding B x (j+1)+1) :=
        Finset.sum_le_sum fun j hj => (wind_bounds hx hy h (Finset.mem_range.mp hj)).2
      _ = _ := by simp [signature, Finset.sum_add_distrib]

private theorem same_wind {B d : ℕ} {x y : ℕ → ℕ} (hx : Trace B d x) (hy : Trace B d y)
    (h : x 0 ≤ y 0) (hs : signature B d x = signature B d y) {j : ℕ} (hj : j ≤ d) :
    winding B x j = winding B y j := by
  cases j with
  | zero => rfl
  | succ k =>
    by_contra hh
    have lt := lt_of_le_of_ne (wind_bounds hx hy h hj).1 hh
    have bad : signature B d x < signature B d y := Finset.sum_lt_sum
      (fun i hi => (wind_bounds hx hy h (Finset.mem_range.mp hi)).1)
      ⟨k,Finset.mem_range.mpr hj,lt⟩
    omega

private theorem same_residue {B d : ℕ} {x y : ℕ → ℕ} (hx : Trace B d x) (hy : Trace B d y)
    (h : x 0 ≤ y 0) (hs : signature B d x = signature B d y) {j : ℕ} (hj : j ≤ d) :
    x j ≡ y j [MOD 3^j] := by
  induction j with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have hk : k < d := hj
    have cur := same_wind hx hy h hs hk.le
    have nxt := same_wind hx hy h hs hj
    simp only [winding,cur,Nat.add_left_cancel_iff] at nxt
    have mod3 := ((ih hk.le).mul_left' 3).add_right 1
    rw [←pow_succ', hx.2 k hk,hy.2 k hk] at mod3
    split_ifs at mod3 nxt <;> try contradiction
    · exact mod3.cancel_left_of_coprime ((by decide : Nat.Coprime 3 4).pow_left _)
    · exact mod3.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left _)

private theorem endpoint_eq {B d : ℕ} {x y : ℕ → ℕ} (hx : Trace B d x) (hy : Trace B d y)
    (hB : B ≤ 3^d) (hs : signature B d x = signature B d y) : x d = y d := by
  have hm : x d ≡ y d [MOD 3^d] := by
    rcases le_total (x 0) (y 0) with h|h
    · exact same_residue hx hy h hs le_rfl
    · exact (same_residue hy hx h hs.symm le_rfl).symm
  obtain ⟨lx,ux⟩ := hx.1 d le_rfl
  obtain ⟨ly,uy⟩ := hy.1 d le_rfl
  apply hm.eq_of_abs_lt
  rw [abs_lt]
  omega

/-- At most d+1 different terminal values can occur among d-step octave paths if B ≤ 3^d. -/
theorem endpoints_card_le {ι : Type*} {B d : ℕ} (s : Finset ι) (family : ι → ℕ → ℕ)
    (valid : ∀ i ∈ s, Trace B d (family i)) (hB : B ≤ 3^d) :
    (s.image fun i => family i d).card ≤ d+1 := by
  classical
  rcases s.eq_empty_or_nonempty with h|hn
  · simp [h]
  obtain ⟨m,hm,hmin⟩ := s.exists_min_image (fun i => family i 0) hn
  let base := signature B d (family m)
  let code := fun i => signature B d (family i) - base
  have bounds (i) (hi : i ∈ s) := sig_bounds (valid m hm) (valid i hi) (hmin i hi)
  have hc : s.image code ⊆ Finset.range (d+1) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have := (bounds i hi).2
    exact Finset.mem_range.mpr (by dsimp [code,base]; omega)
  have cardinal : (s.image fun i => family i d).card ≤ (s.image code).card := by
    let representative (q : ℕ) := if h : ∃ i ∈ s, code i = q then family h.choose d else 0
    have sub : (s.image fun i => family i d) ⊆ (s.image code).image representative := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨code i, Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
      have ex : ∃ j ∈ s, code j = code i := ⟨i,hi,rfl⟩
      simp only [representative,dif_pos ex]
      obtain ⟨hj,eq⟩ := ex.choose_spec
      apply endpoint_eq (valid _ hj) (valid _ hi) hB
      have h₁ := (bounds _ hj).1
      have h₂ := (bounds _ hi).1
      dsimp [code,base] at eq
      omega
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  exact cardinal.trans ((Finset.card_le_card hc).trans (by simp))

/-- A confined trajectory of length 2d+1 has a repeated endpoint in its last d+2 visits. -/
theorem octave_repeat {B d : ℕ} {x : ℕ → ℕ} (ht : Trace B (2*d+1) x)
    (hB : B ≤ 3^d) : ∃ i j, d ≤ i ∧ i < j ∧ j ≤ 2*d+1 ∧ x i = x j := by
  let s := Finset.range (d+2)
  let family := fun k j : ℕ => x (k+j)
  have valid (k) (hk : k ∈ s) : Trace B d (family k) := by
    have low : k < d+2 := Finset.mem_range.mp hk
    exact ⟨fun j hj => ht.1 _ (by omega), fun j hj => ht.2 _ (by omega)⟩
  have count := endpoints_card_le s family valid hB
  have small : (s.image fun k => family k d).card < s.card := by
    simpa [s] using (show (s.image fun k => family k d).card < d+2 by omega)
  obtain ⟨a,ha,b,hb,hab,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small
    (fun k (hk : k ∈ s) => Finset.mem_image_of_mem (fun i => family i d) hk)
  have la : a < d+2 := Finset.mem_range.mp ha
  have lb : b < d+2 := Finset.mem_range.mp hb
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨a+d,b+d,by omega,by omega,by omega,he⟩
  · exact ⟨b+d,a+d,by omega,by omega,by omega,he.symm⟩


/-- The gap across the top of the octave is measured to twice the lower integer. -/
def gap (x y : ℕ) := if x ≤ y then y-x else 2*y-x

private theorem gap_step {B x y u v : ℕ}
    (hx : InBand B x) (hy : InBand B y) (hv : InBand B v)
    (ex : 3*x+1 = (if 4*B ≤ 3*x+1 then 4 else 2)*u)
    (ey : 3*y+1 = (if 4*B ≤ 3*y+1 then 4 else 2)*v) :
    (if 4*B ≤ 3*x+1 then 4 else 2)*gap u v = 3*gap x y + if y<x then 1 else 0 := by
  unfold InBand gap at *
  split_ifs at * <;> omega

private theorem pow_eq_one {K L : ℕ} (h : 2^K = 3^L+1) : L ≤ 1 := by
  have res (j : ℕ) : 3^j % 8 = 1 ∨ 3^j % 8 = 3 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with H|H <;> rw [H] <;> decide
  by_contra! hL
  have big : 9 ≤ 3^L := Nat.pow_le_pow_right (by decide : 0<3) hL
  have hk : 3 ≤ K := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show K ≤ 2 by omega)
    norm_num at this
    omega
  have hd : 8 ∣ 2^K := pow_dvd_pow 2 hk
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [h,Nat.add_mod] at hz
  rcases res L with H|H <;> rw [H] at hz <;> contradiction

/-- Only one gap in a lap crosses from a larger integer to a smaller one. -/
private theorem short_of_single_wrap {B L : ℕ} {p q : ℕ → ℕ} (hp : Trace B L p)
    (hq : Trace B L q) (hl : 0<L) (hpL : p L=p 0) (hqL : q L=q 0)
    (hfirst : q 0 < p 0) (rest : ∀ i : ℕ, 0 < i → i < L → p i ≤ q i) : L≤1 := by
  let e (i : ℕ) := if 4*B ≤ 3*p i+1 then 2 else 1
  let E (n : ℕ) := ∑ i ∈ Finset.range n, e i
  let g (i : ℕ) := gap (p i) (q i)
  have next (i) (hi : i<L) : 2^(e i)*g (i+1) = 3*g i + if q i<p i then 1 else 0 := by
    have H := gap_step (hp.1 _ hi.le) (hq.1 _ hi.le) (hq.1 _ hi)
      (hp.2 i hi) (hq.2 i hi)
    dsimp [e,g]
    split_ifs at * <;> exact H
  have run (r : ℕ) (hr : r<L) : 2^(E (r+1))*g (r+1) = 3^r*(3*g 0+1) := by
    induction r with
    | zero => simpa [E,hfirst] using next 0 hl
    | succ r ih =>
      have hh := next (r+1) hr
      have nlt : ¬ q (r+1)<p (r+1) := Nat.not_lt.mpr (rest _ (by omega) hr)
      rw [if_neg nlt,Nat.add_zero] at hh
      have eu : E (r+1+1) = E (r+1)+e (r+1) := Finset.sum_range_succ _ _
      rw [eu,pow_add,Nat.mul_assoc,hh,pow_succ]
      nlinarith only [ih (by omega)]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have eq := run r (by omega)
  have wrap : g (r+1)=g 0 := by simp only [g,hpL,hqL]
  rw [wrap] at eq
  let A := 2^(E (r+1))
  let C := 3^(r+1)
  have sum : A*g 0 = C*g 0 + 3^r := by
    dsimp [A,C]
    rw [eq,pow_succ]
    ring
  have more : C < A := by
    by_contra! hle
    have hd := Nat.mul_le_mul_right (g 0) hle
    have hz : 0 < 3^r := by positivity
    omega
  have diff : (A-C)*g 0 = 3^r := by rw [Nat.sub_mul,sum,Nat.add_sub_cancel_left]
  have divC : A-C ∣ C := by
    dsimp [C]
    exact (show A-C ∣ 3^r from ⟨g 0,diff.symm⟩).trans (pow_dvd_pow 3 (by omega))
  have divA : A-C ∣ A := by
    conv_rhs => rw [←Nat.sub_add_cancel more.le]
    exact dvd_add (dvd_refl _) divC
  have cop : Nat.Coprime A C := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have one := Nat.eq_one_of_dvd_coprimes cop divA divC
  exact pow_eq_one (show A=C+1 by omega)

private theorem before_max {B L : ℕ} {p q z : ℕ → ℕ} (hp : Trace B L p)
    (hq : Trace B L q) (hz : Trace B L z) (lo : q 0 ≤ z 0) (hi : z 0 ≤ p 0)
    {i : ℕ} (hiL : i ≤ L) (wrap : q i < p i) : z i ≤ p i := by
  have a := lift_order hq hz 0 0 (Or.inr ⟨rfl,lo⟩) hiL
  have b := lift_order hz hp 0 0 (Or.inr ⟨rfl,hi⟩) hiL
  have c := lift_order hp hq 0 1 (Or.inl (by decide)) hiL
  unfold Before at *
  omega

open Function

/-- A periodic integer orbit obeying the exact octave branches throughout has period one. -/
theorem octave_period_one {B a K : ℕ} {f : ℕ → ℕ} (hk : 0 < K) (per : IsPeriodicPt f K a)
    (allTrace : ∀ t, Trace B (minimalPeriod f a) (fun j => f^[j] (f^[t] a))) :
    minimalPeriod f a = 1 := by
  let L := minimalPeriod f a
  have pos : 0<L := per.minimalPeriod_pos hk
  let state := fun t => f^[t] a
  let s := Finset.range L
  have nonempty : s.Nonempty := ⟨0, Finset.mem_range.mpr pos⟩
  obtain ⟨m,_,hmax⟩ := s.exists_max_image state nonempty
  obtain ⟨n,_,hmin⟩ := s.exists_min_image state nonempty
  have bounds (j : ℕ) : state n ≤ state j ∧ state j ≤ state m := by
    have mem : j % L ∈ s := Finset.mem_range.mpr (Nat.mod_lt j pos)
    have eq : state (j%L) = state j := iterate_mod_minimalPeriod_eq
    rw [←eq]
    exact ⟨hmin _ mem,hmax _ mem⟩
  let p := fun j => f^[j] (state m)
  let q := fun j => f^[j] (state n)
  have last : ∀ j, f^[L] (state j) = state j := fun j => (isPeriodicPt_minimalPeriod f a).apply_iterate j
  have hfirst : q 0 ≤ p 0 := (bounds n).2
  rcases hfirst.eq_or_lt with same|strict
  · have eq (j : ℕ) : state j = state n := by
      have ⟨lo,hi⟩ := bounds j
      change state n = state m at same
      omega
    apply minimalPeriod_eq_one_iff_isFixedPt.mpr
    exact (eq 1).trans (eq 0).symm
  have pinj : minimalPeriod f (state m) = L := minimalPeriod_apply_iterate (mk_mem_periodicPts hk per) m
  have rest (i : ℕ) (hi : 0 < i) (hiL : i < L) : p i ≤ q i := by
    by_contra! hwrap
    let t := (L-i)+m
    let z := fun j => f^[j] (state t)
    have zm : z i = state m := by
      change f^[i] (f^[((L-i)+m)] a) = state m
      rw [←iterate_add_apply,show i+(L-i+m) = L+m by omega,iterate_add_apply]
      exact last m
    have hzp := before_max (allTrace m) (allTrace n) (allTrace t) (bounds t).1 (bounds t).2 hiL.le hwrap
    change z i ≤ p i at hzp
    rw [zm] at hzp
    have hiMax : p i ≤ state m := by
      change f^[i] (f^[m] a) ≤ state m
      rw [←iterate_add_apply]
      exact (bounds _).2
    have hret : IsPeriodicPt f i (state m) := le_antisymm hiMax hzp
    have hle := hret.minimalPeriod_le hi
    omega
  have small := short_of_single_wrap (allTrace m) (allTrace n) pos (last m) (last n) strict rest
  change L=1
  omega


private def den (B x : ℕ) := if 4*B ≤ 3*x+1 then 4 else 2
private def advance (B x : ℕ) := (3*x+1)/den B x

/-- At every height B>1 some odd state leaves [B,2B) in at most 2d+1 steps. -/
theorem octave_escape {B d : ℕ} {x e : ℕ → ℕ} (hB : 1 < B) (hd : B ≤ 3^d)
    (step : ∀ j < 2*d+1, 0 < e j ∧ 3*x j+1 = 2^(e j)*x (j+1)) :
    ∃ j ≤ 2*d+1, x j < B ∨ 2*B ≤ x j := by
  by_contra! hstay
  have ht := trace_of_syracuse (B := B) (x := x)
    (fun j hj => show InBand B (x j) from ⟨(hstay j hj).1,(hstay j hj).2⟩) step
  obtain ⟨i,j,_,hij,hj,heq⟩ := octave_repeat ht hd
  let f := advance B
  have adv (k : ℕ) (hk : k<2*d+1) : f (x k) = x (k+1) := by
    change (3*x k+1)/den B (x k) = _
    have eq : 3*x k+1 = den B (x k)*x (k+1) := ht.2 k hk
    rw [eq,Nat.mul_div_cancel_left _ (show 0<den B (x k) by unfold den; split <;> decide)]
  let a := x i
  let K := j-i
  have hk : 0<K := by dsimp [K]; omega
  have ore (r : ℕ) (hr : r≤K) : f^[r] a = x (i+r) := by
    induction r with
    | zero => simp [a]
    | succ r ih =>
      rw [iterate_succ_apply',ih (by omega),adv]
      · congr 1
      · dsimp [K] at hr; omega
  have per : IsPeriodicPt f K a := by
    change f^[K] a = x i
    rw [ore K le_rfl,show i+K=j by dsimp [K]; omega,heq]
  have local_step (r : ℕ) : InBand B (f^[r] a) ∧
      3*(f^[r] a)+1 = den B (f^[r] a)*f (f^[r] a) := by
    rw [←per.iterate_mod_apply r]
    have hmod := Nat.mod_lt r hk
    have low : i+r%K < 2*d+1 := by have : K = j-i := rfl; omega
    rw [ore _ hmod.le,adv _ low]
    exact ⟨ht.1 _ low.le,ht.2 _ low⟩
  have data (t : ℕ) : Trace B (minimalPeriod f a) (fun u => f^[u] (f^[t] a)) := by
    constructor
    · intro u _
      dsimp only
      rw [←iterate_add_apply]
      exact (local_step _).1
    · intro u _
      dsimp only
      rw [iterate_succ_apply']
      have H := (local_step (u+t)).2
      simp only [iterate_add_apply,den] at H
      by_cases hh : 4*B ≤ 3*f^[u] (f^[t] a)+1 <;> simpa only [hh,if_true,if_false] using H
  have fixed : f a=a := minimalPeriod_eq_one_iff_isFixedPt.mp (octave_period_one hk per data)
  obtain ⟨hb,rel⟩ := local_step 0
  change InBand B a at hb
  change 3*a+1 = den B a*f a at rel
  rw [fixed] at rel
  unfold den at rel
  obtain ⟨lo,_⟩ := hb
  split at rel <;> omega

#print axioms trace_of_syracuse
#print axioms endpoints_card_le
#print axioms octave_repeat
#print axioms octave_period_one
#print axioms octave_escape
end CollatzOctave
