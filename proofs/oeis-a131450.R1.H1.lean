import OMAReductions.R_oeis_a131450_R1

/-!
# The exponent formula counts odd first arrivals
Credit: @ilpoli
-/

namespace OddLayers
open Function Finset
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def total (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2^(n-1))).filter fun x =>
    T^[n-1] x=1 ∧ ∀ k<n-1, T^[k] x≠1).card

def lhs {m : ℕ} (c : Fin (m+1) → ℕ) (x : ℤ) : ℤ :=
  3^(m+1)*x + (∑ i : Fin m, (3:ℤ)^i.val * 2^(c i.succ)) + 3^m

def Form {m : ℕ} (c : Fin (m+1) → ℕ) (n : ℕ) (x : ℤ) (y : ℕ) : Prop :=
  c 0=n ∧ StrictAnti c ∧ (∀ i, 0<c i) ∧ lhs c x=2^n*y

def Raw (n : ℕ) (x : ℤ) (y : ℕ) := ∃ m c, @Form m c n x y

private theorem lhs_zero (c : Fin 1 → ℕ) (x : ℤ) : lhs c x=3*x+1 := by simp [lhs]
private theorem lhs_succ {m : ℕ} (c : Fin (m+2) → ℕ) (x : ℤ) :
    lhs c x=2^(c 1)+3*lhs (fun i : Fin (m+1) => c i.succ) x := by
  unfold lhs
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
  simp_rw [show ∀ i : Fin m, (3:ℤ)^i.val*3*2^(c i.succ.succ) =
    3*((3:ℤ)^i.val*2^(c i.succ.succ)) by intro; ring, ← Finset.mul_sum]
  rw [show (0:Fin (m+1)).succ=1 by ext; simp]
  ring

private theorem one_form {d u y : ℕ} (hd : 0<d) (eq : 3*u+1=2^d*y) :
    Form (m:=0) (fun _ => d) d u y := by
  refine ⟨rfl,?_,fun _ => hd,?_⟩
  · intro i j h; have := i.isLt; have := j.isLt; omega
  · rw [lhs_zero]; exact_mod_cast eq

private theorem extend {m j d z y : ℕ} {x : ℤ} {c : Fin (m+1) → ℕ}
    (h : Form c j x z) (hd : 0<d) (eq : 3*z+1=2^d*y) :
    Form (Fin.cons (j+d) c) (j+d) x y := by
  obtain ⟨lead,desc,pos,num⟩ := h
  refine ⟨rfl,Fin.strictAnti_iff_succ_lt.mpr ?_,?_,?_⟩
  · intro i; refine Fin.cases ?_ (fun k => ?_) i
    · change c 0 < j+d; omega
    · exact Fin.strictAnti_iff_succ_lt.mp desc k
  · intro i; refine Fin.cases (by change 0<j+d; omega) (fun k => pos k) i
  · rw [lhs_succ,Fin.cons_one,lead]
    change (2:ℤ)^j+3*lhs c x = _
    rw [num,pow_add]
    have eq' : (3:ℤ)*z+1=2^d*y := by exact_mod_cast eq
    linear_combination (2:ℤ)^j*eq'

private theorem block {d z y : ℕ} (hd : 0<d) (eq : 3*z+1=2^d*y) :
    Odd z ∧ T^[d] z=y := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ',Nat.mul_assoc] at eq
  have zo : z%2=1 := by omega
  refine ⟨Nat.odd_iff.mpr zo,?_⟩
  have first : T z=2^b*y := by unfold T; split <;> omega
  have halves (k : ℕ) : T^[k] (2^k*y)=y := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply,pow_succ',Nat.mul_assoc]; simpa [T] using ih
  rw [iterate_succ_apply, first, halves]

private theorem recover {d y : ℕ} {v : ℤ} (_hd : 0<d) (hy : 0<y)
    (eq : 3*v+1=(2:ℤ)^d*y) : ∃ z : ℕ, v=z ∧ 3*z+1=2^d*y := by
  have pos : 0 < (2:ℤ)^d*y := by positivity
  lift v to ℕ using (by omega)
  exact ⟨v,rfl,by exact_mod_cast eq⟩

private theorem peel {m n y : ℕ} {x : ℤ} {c : Fin (m+2) → ℕ}
    (h : Form c n x y) (hy : 0<y) :
    ∃ z : ℕ, Form (fun i : Fin (m+1) => c i.succ) (c 1) x z ∧
      0<z ∧ 3*z+1=2^(n-c 1)*y := by
  obtain ⟨lead,desc,positive,num⟩ := h
  let j := c 1
  let d := n-j
  have lt : j<n := by rw [←lead]; exact desc (by exact Fin.zero_lt_one : (0:Fin (m+2))<1)
  have hd : 0<d := by dsimp [d]; omega
  have hj : n=j+d := by dsimp [d]; omega
  let tail := fun i : Fin (m+1) => c i.succ
  have eq : 3*lhs tail x=(2:ℤ)^j*((2:ℤ)^d*y-1) := by
    rw [lhs_succ,hj,pow_add] at num
    change (2:ℤ)^j+3*lhs tail x=_ at num
    linear_combination num
  have div : (3:ℤ) ∣ (2:ℤ)^d*y-1 := by
    have pr : Prime (3:ℤ) := by norm_num
    have h := pr.dvd_mul.mp (show (3:ℤ)∣2^j*((2:ℤ)^d*y-1) by rw [←eq]; exact dvd_mul_right _ _)
    exact h.resolve_left (fun f => (by decide : ¬(3:ℤ)∣2) (pr.dvd_of_dvd_pow f))
  obtain ⟨v,hv⟩ := div
  obtain ⟨z,rfl,back⟩ := recover hd hy (by linarith : 3*v+1=(2:ℤ)^d*y)
  have zpos : 0<z := (block hd back).1.pos
  refine ⟨z,⟨rfl,fun _ _ h => desc (Fin.succ_lt_succ_iff.mpr h),fun i => positive i.succ,?_⟩,zpos,back⟩
  change lhs tail x=_
  rw [hv] at eq
  change lhs tail x=2^j*↑z
  nlinarith only [eq]

private theorem sound_aux {m n y : ℕ} {x : ℤ} {c : Fin (m+1) → ℕ}
    (h : Form c n x y) (hy : 0<y) : ∃ u : ℕ, x=u ∧ Odd u ∧ T^[n] u=y := by
  induction m generalizing n y with
  | zero =>
    have pos := h.2.2.1 0
    rw [h.1] at pos
    have num := h.2.2.2
    rw [lhs_zero] at num
    obtain ⟨u,rfl,eq⟩ := recover pos hy num
    exact ⟨u,rfl,block pos eq⟩
  | succ m ih =>
    obtain ⟨z,prev,zpos,eq⟩ := peel h hy
    obtain ⟨u,rfl,ou,hit⟩ := ih prev zpos
    have lt : c 1<n := by rw [←h.1]; exact h.2.1 (by exact Fin.zero_lt_one : (0:Fin (m+2))<1)
    have hh := (block (by omega : 0<n-c 1) eq).2
    exact ⟨u,rfl,ou,by rwa [←hit,←iterate_add_apply,Nat.sub_add_cancel lt.le] at hh⟩

private theorem last_odd {u : ℕ} (hu : Odd u) (n : ℕ) (hn : 0<n) :
    ∃ j<n, Odd (T^[j] u) ∧ 3*T^[j] u+1=2^(n-j)*T^[n] u := by
  induction n with
  | zero => omega
  | succ n ih =>
    let w := T^[n] u
    by_cases odd : Odd w
    · refine ⟨n,by omega,odd,?_⟩
      rw [iterate_succ_apply']
      change 3*w+1=2^(n+1-n)*T w
      simp only [Nat.add_sub_cancel_left, pow_one]
      have := Nat.odd_iff.mp odd
      unfold T; split <;> omega
    · have nn : 0<n := by
        by_contra! h
        have e : n=0 := by omega
        subst n
        exact odd hu
      obtain ⟨j,hj,hodd,eq⟩ := ih nn
      have even : w%2=0 := by rw [Nat.odd_iff] at odd; omega
      have hh : w=2*T w := by unfold T; split <;> omega
      refine ⟨j,by omega,hodd,?_⟩
      rw [iterate_succ_apply',show n+1-j=(n-j)+1 by omega,pow_succ,Nat.mul_assoc]
      exact eq.trans (congrArg (fun z => 2^(n-j)*z) hh)

private theorem complete {u : ℕ} (hu : Odd u) (n : ℕ) (hn : 0<n) :
    Raw n u (T^[n] u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨j,hj,_,eq⟩ := last_odd hu n hn
    by_cases zero : j=0
    · subst j
      exact ⟨0,fun _ => n,one_form hn (by simpa using eq)⟩
    · obtain ⟨m,c,h⟩ := ih j hj (by omega)
      have hd : 0<n-j := by omega
      have ex := extend h hd eq
      rw [Nat.add_sub_of_le hj.le] at ex
      exact ⟨m+1,_,ex⟩


def First (n x : ℕ) : Prop := T^[n] x=1 ∧ ∀ i<n, T^[i] x≠1

private theorem cycle (k : ℕ) : T^[k] 1=1 ∨ T^[k] 1=2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

private theorem power_prefix (s l y : ℕ) : T^[s] (2^(s+l)*y)=2^l*y := by
  induction s with
  | zero => simp
  | succ s ih => rw [iterate_succ_apply,Nat.succ_add,pow_succ',Nat.mul_assoc]; simpa [T] using ih

private theorem away {d z : ℕ} (hd : 0<d) (eq : 3*z+1=2^d*1) (hne : d≠2) :
    First d z := by
  obtain ⟨odd,hit⟩ := block hd eq
  refine ⟨hit,?_⟩
  intro i hi
  cases i with
  | zero =>
    change z≠1
    rintro rfl
    have e : (2:ℕ)^d=2^2 := by omega
    exact hne ((Nat.pow_right_injective (by decide : 2≤2)) e)
  | succ i =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hodd := Nat.odd_iff.mp odd
    have init : T z=2^b := by rw [pow_succ',Nat.mul_one] at eq; unfold T; split <;> omega
    rw [iterate_succ_apply,init]
    have dif : 0<b-i := by omega
    have p := power_prefix i (b-i) 1
    simp only [Nat.mul_one, Nat.add_sub_of_le (by omega : i≤b)] at p
    have gt := one_lt_pow₀ (by decide : 1<(2:ℕ)) dif.ne'
    omega

private theorem append_first {j d u z : ℕ} (hit : T^[j] u=z) (odd : Odd z)
    (hd : 0<d) (last : First d z) : First (j+d) u := by
  refine ⟨by rw [Nat.add_comm,iterate_add_apply,hit]; exact last.1,?_⟩
  intro i hi ei
  by_cases early : i≤j
  · have eq : T^[j-i] 1=z := by rwa [←ei,←iterate_add_apply,Nat.sub_add_cancel early]
    rcases cycle (j-i) with h|h
    · exact last.2 0 hd (by change z=1; omega)
    · have := Nat.odd_iff.mp odd; omega
  · apply last.2 (i-j) (by omega)
    rwa [←hit,←iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ i)]

/-- The gate on the two largest exponents removes precisely the extra visit
of the cycle 1,2. For clocks at least three these are ordinary first arrivals
of odd positive starts for the shortcut map. -/
theorem mem_iff {n : ℕ} (hn : 3≤n) (x : ℤ) :
    x∈OMA.S_oeis_a131450.S n ↔ ∃ u : ℕ, x=u ∧ Odd u ∧ First n u := by
  constructor
  · rintro ⟨m,c,lead,desc,pos,gate,eq⟩
    have f : Form c n x 1 := ⟨lead,desc,pos,by unfold lhs; rw [lead] at eq; push_cast; linarith⟩
    cases m with
    | zero =>
      have num := f.2.2.2
      rw [lhs_zero] at num
      obtain ⟨z,rfl,hz⟩ := recover (by omega : 0<n) (by decide : 0<1) num
      exact ⟨z,rfl,(block (by omega) hz).1,away (by omega) hz (by omega)⟩
    | succ m =>
      obtain ⟨z,prev,zpos,back⟩ := peel f (by decide)
      obtain ⟨u,rfl,ou,hit⟩ := sound_aux prev zpos
      have lt : c 1<n := by rw [←lead]; exact desc Fin.zero_lt_one
      have ne : n-c 1≠2 := by rw [←lead]; exact gate (by omega)
      have hd : 0<n-c 1 := by omega
      refine ⟨u,rfl,ou,?_⟩
      have h := append_first hit (block hd back).1 hd (away hd back ne)
      rwa [Nat.add_sub_of_le lt.le] at h
  · rintro ⟨u,rfl,ou,hit⟩
    obtain ⟨j,hj,_,last⟩ := last_odd ou n (by omega)
    rw [hit.1] at last
    suffices ∃ m c, @Form m c n (u:ℤ) 1 ∧ (1 ≤ m → c 0-c 1≠2) by
      obtain ⟨m,c,⟨lead,desc,pos,num⟩,gate⟩ := this
      refine ⟨m,c,lead,desc,pos,gate,?_⟩
      unfold lhs at num
      rw [lead]
      push_cast at num
      linarith
    by_cases zero : j=0
    · subst j
      exact ⟨0,fun _ => n,one_form (by omega) (by simpa using last),by omega⟩
    · obtain ⟨m,c,prev⟩ := complete ou j (by omega)
      have hd : 0<n-j := by omega
      have ex := extend prev hd last
      rw [Nat.add_sub_of_le hj.le] at ex
      refine ⟨m+1,_,ex,fun _ bad => ?_⟩
      rw [Fin.cons_zero,Fin.cons_one,prev.1] at bad
      rw [bad] at last
      exact hit.2 j hj (by omega)


def layer (n : ℕ) : Finset ℕ :=
  (Icc 1 (2^n)).filter fun x => T^[n] x=1 ∧ ∀ i<n, T^[i] x≠1

def odds (n : ℕ) := (layer n).filter (fun x => x%2=1)

private theorem depth_bound (n x : ℕ) : x≤2^n*T^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have step : x≤2*T x := by unfold T; split <;> omega
    rw [iterate_succ_apply,pow_succ',Nat.mul_assoc]
    exact step.trans (Nat.mul_le_mul_left 2 (ih _))

/-- At clock two the single-exponent expression admits the starting point
1 itself, returning through the cycle. This explains the lower bound in
the first-difference identity. -/
theorem clock_two : OMA.S_oeis_a131450.S 2 = {1} := by
  ext x
  constructor
  · rintro ⟨m,c,lead,desc,pos,gate,eq⟩
    have f : Form c 2 x 1 := ⟨lead,desc,pos,by unfold lhs; rw [lead] at eq; push_cast; linarith⟩
    obtain ⟨u,rfl,ou,hit⟩ := sound_aux f (by decide)
    have h := depth_bound 2 u
    rw [hit] at h
    norm_num at h
    have parity := Nat.odd_iff.mp ou
    interval_cases u <;> first | rfl | omega | norm_num [Function.iterate_succ_apply,T] at hit
  · rintro rfl
    refine ⟨0,fun _ => 2,rfl,?_,by decide,by omega,?_⟩
    · intro i j h; have := i.isLt; have := j.isLt; omega
    · norm_num

theorem mem_layer (n x : ℕ) : x ∈ layer n ↔ First n x := by
  simp only [layer,mem_filter,mem_Icc]
  constructor
  · exact And.right
  intro h
  have bound := depth_bound n x; rw [h.1,Nat.mul_one] at bound
  have nz : 0<x := by
    by_contra! h0
    obtain rfl : x=0 := by omega
    have z : T^[n] 0=0 := Function.iterate_fixed (show T 0=0 by decide) n
    have := h.1; omega
  exact ⟨⟨nz,bound⟩,h⟩

private theorem double_first (n x : ℕ) : First (n+1) (2*x) ↔ First n x := by
  have sh (i : ℕ) : T^[i+1] (2*x)=T^[i] x := by rw [iterate_succ_apply]; simp [T]
  constructor
  · rintro ⟨hit,early⟩
    exact ⟨(sh n).symm.trans hit,fun i hi => by rw [←sh]; exact early _ (by omega)⟩
  rintro ⟨hit,early⟩
  refine ⟨(sh n).trans hit,fun i hi => ?_⟩
  cases i with
  | zero => change 2*x≠1; omega
  | succ i => rw [sh]; exact early i (by omega)

theorem layer_recurrence (n : ℕ) : (layer (n+1)).card=(layer n).card+(odds (n+1)).card := by
  let ev := (layer n).image (fun x => 2*x)
  have he (x : ℕ) : x∈ev ↔ x∈layer (n+1) ∧ x%2=0 := by
    constructor
    · rintro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(mem_layer ..).mpr ((double_first n u).mpr ((mem_layer ..).mp hu)),by omega⟩
    · rintro ⟨hx,par⟩
      have e : 2*(x/2)=x := by omega
      refine Finset.mem_image.mpr ⟨x/2,(mem_layer ..).mpr ((double_first n _).mp ?_),e⟩
      rw [e]; exact (mem_layer ..).mp hx
  have part : layer (n+1)=ev∪odds (n+1) := by
    ext x; rw [mem_union,he]; change _ ↔ _ ∨ x∈(layer (n+1)).filter _; rw [mem_filter]; grind
  have dis : Disjoint ev (odds (n+1)) := by
    apply Finset.disjoint_left.mpr
    intro x h h'; have := (he x).mp h; have := (Finset.mem_filter.mp h').2; omega
  rw [part,Finset.card_union_of_disjoint dis]
  change ((layer n).image (fun x => 2*x)).card + _ = _
  rw [Finset.card_image_of_injective _ (fun x y h => by omega)]

theorem count_eq (n : ℕ) (hn : 3≤n) : OMA.S_oeis_a131450.a n=(odds n).card := by
  have e : OMA.S_oeis_a131450.S n = (fun u : ℕ => (u:ℤ)) '' (↑(odds n) : Set ℕ) := by
    ext x
    rw [mem_iff hn]
    simp only [Set.mem_image,Finset.mem_coe,odds,mem_filter,mem_layer,Nat.odd_iff]
    grind
  unfold OMA.S_oeis_a131450.a
  rw [e,Set.ncard_image_of_injective _ Nat.cast_injective,Set.ncard_coe_finset]

/-- A060322 uses index n+1 for the population at clock n. -/
theorem first_difference (n : ℕ) (hn : 3≤n) :
    total (n+1)=total n+OMA.S_oeis_a131450.a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [count_eq _ hn]
  simpa only [total,Nat.add_sub_cancel,Nat.succ_sub_one,layer] using layer_recurrence k

end OddLayers

theorem OMA.solution : OMA.R_oeis_a131450_R1.H1 := OddLayers.first_difference
