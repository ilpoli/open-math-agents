import OMAReductions.R_oeis_a391017_R2

-- Credit: @ilpoli
/-! Joint halving and tripling counts on translated intervals.
The parity moment, endpoint and tail bounds below are from our earlier
MO 514605 result, based on the Terras parity enumeration. -/
namespace HaslerCounts
open Function Finset
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2
noncomputable def T (n : ℕ) : ℕ := sInf {j | f^[j] n=1}

abbrev step := f
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + oddCount k (step n)

private theorem pair_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; omega

private theorem lift_step (a x : ℕ) : step (a + 2 * x) =
    step a + (if a % 2 = 0 then 1 else 3) * x := by
  unfold step f
  by_cases h : a % 2 = 0 <;> simp [Nat.add_mod, h] <;> omega

private theorem child_sum (k a d : ℕ) (hd : Odd d)
    (ih : ∀ b e : ℕ, Odd e → ∑ i ∈ range (2 ^ k), 2 ^ oddCount k (b + e * i) = 3 ^ k) :
    ∑ i ∈ range (2 ^ k), 2 ^ oddCount (k + 1) (a + 2 * (d * i)) = 2 ^ (a % 2) * 3 ^ k := by
  let e := if a % 2 = 0 then d else 3 * d
  have he : Odd e := by
    unfold e
    split
    · exact hd
    · exact (by decide : Odd 3).mul hd
  have eqn (i : ℕ) : 2 ^ oddCount (k + 1) (a + 2 * (d * i)) = 2 ^ (a % 2) * 2 ^ oddCount k (step a + e * i) := by
    simp only [oddCount, lift_step, Nat.add_mul_mod_self_left, pow_add]
    by_cases h : a % 2 = 0 <;> simp [e, h, Nat.mul_assoc]
  simp_rw [eqn]
  rw [← mul_sum, ih _ _ he]

/-- Splitting the progression into its even and odd positions gives two odd-step
progressions. Their weights acquire factors 1 and 2, respectively, in some order. -/
private theorem parity_weight_sum (k b d : ℕ) (hd : Odd d) :
    ∑ i ∈ range (2 ^ k), 2 ^ oddCount k (b + d * i) = 3 ^ k := by
  induction k generalizing b d with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ', pair_sum, sum_add_distrib]
    have even_seed (i : ℕ) : b + d * (2 * i) = b + 2 * (d * i) := by ring
    have odd_seed (i : ℕ) : b + d * (2 * i + 1) = (b + d) + 2 * (d * i) := by ring
    simp_rw [even_seed, odd_seed]
    rw [child_sum k b d hd ih, child_sum k (b + d) d hd ih, pow_succ]
    obtain ⟨t, ht⟩ := hd
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (b + d) % 2 = 1 by omega]; ring
    · rw [h, show (b + d) % 2 = 0 by omega]; ring


private theorem oddCount_le (k n : ℕ) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih => simp only [oddCount]; have := ih (step n); omega

private theorem height (k n : ℕ) :
    2 ^ k * (step^[k] n + 1) ≤ 3 ^ oddCount k n * n + 3 ^ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    have hs : 2 * step n ≤ 3 ^ (n % 2) * n + 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [step, f, h] <;> omega
    have hpower := Nat.pow_le_pow_right (by decide : 0 < 3) (oddCount_le k (step n))
    rw [iterate_succ_apply, oddCount, pow_add (3 : ℕ), pow_succ (2 : ℕ) k, pow_succ (3 : ℕ) k]
    have hscaled := Nat.mul_le_mul_left 2 (ih (step n))
    have hfactor := Nat.mul_le_mul_left (3 ^ oddCount k (step n)) hs
    nlinarith only [hscaled, hfactor, hpower]


private theorem lower (k n : ℕ) :
    3 ^ oddCount k n * n ≤ 2^k * step^[k] n := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    have base : 3^(n%2)*n ≤ 2*step n := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [step,f,h] <;> omega
    rw [oddCount,pow_add,iterate_succ_apply,pow_succ]
    have h := Nat.mul_le_mul_left (3^oddCount k (step n)) base
    have hh := Nat.mul_le_mul_left 2 (ih (step n))
    nlinarith only [h,hh]

def width (m : ℕ) := 2*27^m+1

private theorem low_endpoint (m a t : ℕ) (ht : t < 32^m)
    (hu : oddCount (5*m) (a+t) ≤ 3*m) :
    let k := 5*m
    let u := oddCount k (a+t)
    step^[k] (a+t) ∈ Ico (3^u*a/32^m) (3^u*a/32^m+width m) := by
  dsimp only
  let k := 5*m
  let u := oddCount k (a+t)
  let x := step^[k] (a+t)
  have D : 2^k=32^m := by dsimp [k]; rw [pow_mul]; norm_num
  have P : 3^u ≤ 27^m := by
    have := Nat.pow_le_pow_right (by decide : 0<3) hu
    simpa [u,k,pow_mul] using this
  have err : 3^k ≤ 32^m*27^m := by
    rw [← mul_pow]; dsimp [k]; rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hn := lower k (a+t)
  have hx := height k (a+t)
  change 3^u*(a+t) ≤ 2^k*x at hn
  change 2^k*(x+1) ≤ 3^u*(a+t)+3^k at hx
  rw [D,Nat.mul_add] at hn hx
  have dp : 0<32^m := by positivity
  have small := Nat.mul_le_mul P (Nat.le_of_lt ht)
  have rem := Nat.mod_lt (3^u*a) dp
  have eq := Nat.mod_add_div (3^u*a) (32^m)
  apply mem_Ico.mpr
  constructor
  · change 3^u*a/32^m ≤ x
    apply Nat.div_le_of_le_mul
    exact (Nat.le_add_right _ _).trans hn
  · change x < 3^u*a/32^m+width m
    by_contra! h
    have large := Nat.mul_le_mul_left (32^m) h
    unfold width at large
    simp only [Nat.mul_add] at large hx
    nlinarith only [large,hx,small,err,rem,eq,dp]

private theorem large_count (m a : ℕ) :
    ((range (32^m)).filter (fun t => 3*m < oddCount (5*m) (a+t))).card ≤ 31^m := by
  let S := (range (32^m)).filter (fun t => 3*m < oddCount (5*m) (a+t))
  have top := parity_weight_sum (5*m) a 1 (by decide)
  have D : 2^(5*m)=32^m := by rw [pow_mul]; norm_num
  simp only [D,one_mul] at top
  have bound : S.card*2^(3*m) ≤ 3^(5*m) := by
    calc
      _ = ∑ t ∈ S, 2^(3*m) := by simp
      _ ≤ ∑ t ∈ S, 2^oddCount (5*m) (a+t) := by
        apply sum_le_sum
        intro t ht
        exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (mem_filter.mp ht).2)
      _ ≤ ∑ t ∈ range (32^m), 2^oddCount (5*m) (a+t) := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := top
  have fact : 3^(5*m) ≤ 31^m*2^(3*m) := by
    rw [pow_mul,pow_mul 2,← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_of_mul_le_mul_right (bound.trans fact) (by positivity)

private theorem time_split (n k : ℕ) : T n ≤ k ∨ T n = k+T (step^[k] n) := by
  by_cases small : T n ≤ k
  · exact Or.inl small
  right
  have ex : ∃ t, step^[t] n=1 := by
    by_contra! h
    have empty : {t : ℕ | f^[t] n=1}=∅ := by ext t; simp [h t]
    simp [T,empty] at small
  have hit : step^[T n] n=1 := Nat.sInf_mem ex
  have q : ∀ t, step^[t] (step^[k] n)=1 ↔ step^[t+k] n=1 := by
    intro t; rw [iterate_add_apply]
  have e : T n-k+k=T n := by omega
  have endhit : step^[T n-k] (step^[k] n)=1 := (q _).2 (by rw [e]; exact hit)
  have hle : T (step^[k] n) ≤ T n-k := Nat.sInf_le endhit
  have endmin : step^[T (step^[k] n)] (step^[k] n)=1 := Nat.sInf_mem (show ∃ j, f^[j] (step^[k] n)=1 from ⟨_,endhit⟩)
  have hge : T n ≤ T (step^[k] n)+k := Nat.sInf_le ((q _).1 endmin)
  omega


noncomputable def counts (n : ℕ) : ℕ × ℕ := (T n, oddCount (T n) n)
noncomputable def pairs (a L : ℕ) := (range L).image fun t => counts (a+t)

private theorem odd_add (p q n : ℕ) :
    oddCount (p+q) n = oddCount q n + oddCount p (step^[q] n) := by
  induction q generalizing n with
  | zero => simp [oddCount]
  | succ q ih =>
    rw [show p+(q+1)=(p+q)+1 by omega,oddCount,ih,iterate_succ_apply,oddCount]
    omega

private theorem counts_split (n k : ℕ) :
    (counts n).1 ≤ k ∧ (counts n).2 ≤ k ∨
    counts n = (k+(counts (step^[k] n)).1, oddCount k n+(counts (step^[k] n)).2) := by
  rcases time_split n k with h|h
  · exact Or.inl ⟨h,(oddCount_le _ _).trans h⟩
  · right
    apply Prod.ext
    · exact h
    · change oddCount (T n) n = _
      rw [h,Nat.add_comm k,odd_add]
      rfl

theorem pair_count (m a : ℕ) : (pairs a (32^m)).card ≤
    (5*m+1)^2 + (3*m+1)*width m + 31^m := by
  classical
  let k := 5*m
  let S := (range (32^m)).filter fun t => 3*m < oddCount k (a+t)
  let box := fun u : ℕ => Ico (3^u*a/32^m) (3^u*a/32^m+width m)
  let imageBox := fun u : ℕ => (box u).image fun b => (k+(counts b).1,u+(counts b).2)
  let B := (range (3*m+1)).biUnion imageBox
  let early := (range (k+1)) ×ˢ (range (k+1))
  let high := S.image (fun t => counts (a+t))
  have sub : pairs a (32^m) ⊆ (early ∪ B) ∪ high := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    by_cases large : 3*m < oddCount k (a+t)
    · exact mem_union_right _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,large⟩,rfl⟩)
    apply mem_union_left
    rcases counts_split (a+t) k with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨oddCount k (a+t),mem_range.mpr (by omega),
        mem_image.mpr ⟨_,low_endpoint m a t (mem_range.mp ht) (Nat.le_of_not_gt large),h.symm⟩⟩
  have size : B.card ≤ (3*m+1)*width m := by
    calc
      _ ≤ ∑ u ∈ range (3*m+1), (imageBox u).card := card_biUnion_le
      _ ≤ ∑ u ∈ range (3*m+1), (box u).card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp [box]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ early.card + B.card + high.card := by gcongr; exact card_union_le _ _
    _ ≤ _ := by
      have g : high.card ≤ S.card := card_image_le
      have sc : S.card ≤ 31^m := large_count m a
      have e : early.card=(5*m+1)^2 := by simp [early,k,pow_two]
      omega

private theorem square_bound (m : ℕ) : (5*m+1)^2 ≤ 2*31^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have h := Nat.mul_le_mul_right 31 ih
      rw [pow_succ 31 (m+1)]
      nlinarith only [h,Nat.zero_le m,Nat.zero_le (m*m)]

private theorem scale (m : ℕ) : (m+7)*27^m ≤ 7*31^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have h := Nat.mul_le_mul_right 31 ih
    nlinarith only [h,Nat.zero_le (m*27^m),Nat.zero_le (27^m)]

theorem joint_bound (m a : ℕ) : (pairs a (32^m)).card ≤ 105*31^m := by
  apply (pair_count m a).trans
  unfold width
  have h := scale m
  have p := Nat.pow_le_pow_left (by decide : 27≤31) m
  have pos : 1≤27^m := Nat.one_le_pow _ _ (by decide)
  have h' := Nat.mul_le_mul_left m pos
  nlinarith only [h,p,h',pos,square_bound m,Nat.zero_le (31^m)]


end HaslerCounts
namespace HaslerCounts
open Finset Function
def tripl (n s : ℕ) : ℕ := ((range s).filter (fun i => OMA.S_oeis_a391017.collatz^[i] n % 2 = 1)).card
abbrev raw := OMA.S_oeis_a391017.collatz
noncomputable abbrev clock := HaslerCounts.T

def FirstAt (g : ℕ → ℕ) (n s : ℕ) := g^[s] n=1 ∧ ∀ i<s, g^[i] n≠1

theorem next_first {g n s} (h : FirstAt g n (s+1)) : FirstAt g (g n) s :=
  ⟨by simpa only [iterate_succ_apply] using h.1,
   fun i hi => by simpa only [iterate_succ_apply] using h.2 (i+1) (by omega)⟩

private theorem prepend {g n q} (hn : n≠1) (h : FirstAt g (g n) q) : FirstAt g n (q+1) := by
  refine ⟨by simpa only [iterate_succ_apply] using h.1,?_⟩
  rintro (_|i) hi
  · exact hn
  · simpa only [iterate_succ_apply] using h.2 i (by omega)

theorem next_tripl (n s : ℕ) : tripl n (s+1)=n%2+tripl (raw n) s := by
  simp only [raw,tripl,card_filter,sum_range_succ',iterate_succ_apply,iterate_zero_apply]
  rw [Nat.add_comm (n%2)]
  congr 1
  by_cases h : n%2=1 <;> simp [h] <;> omega

/-- Each shortcut consumes one halving and consumes an additional ordinary
operation exactly when its input is odd. First arrivals agree in both clocks. -/
theorem first_counts {n s : ℕ} (h : FirstAt raw n s) :
    ∃ q, FirstAt step n q ∧ s=q+oddCount q n ∧ tripl n s=oddCount q n := by
  induction s using Nat.strong_induction_on generalizing n with
  | h s ih =>
    cases s with
    | zero =>
      exact ⟨0,⟨h.1,by simp⟩,rfl,by simp [tripl,oddCount]⟩
    | succ r =>
      have hn : n≠1 := h.2 0 (by omega)
      have next := next_first h
      by_cases ev : n%2=0
      · have same : raw n=step n := by simp [raw,OMA.S_oeis_a391017.collatz,step,HaslerCounts.f,ev]
        obtain ⟨q,hq,eq,oc⟩ := ih r (by omega) next
        rw [same] at hq eq oc
        refine ⟨q+1,prepend hn hq,?_,?_⟩
        · rw [oddCount,ev]; omega
        · rw [next_tripl,same,oc,oddCount]
      · have odd : n%2=1 := by omega
        have big : raw n=3*n+1 := by simp [raw,OMA.S_oeis_a391017.collatz,ev]
        have even : raw n%2=0 := by rw [big]; omega
        have same : raw (raw n)=step n := by
          simp only [raw,OMA.S_oeis_a391017.collatz] at even ⊢
          simp [ev,step,HaslerCounts.f] at even ⊢
          omega
        cases r with
        | zero =>
          have := next.1
          change raw n=1 at this
          omega
        | succ r =>
          obtain ⟨q,hq,eq,oc⟩ := ih r (by omega) (next_first next)
          rw [same] at hq eq oc
          refine ⟨q+1,prepend hn hq,?_,?_⟩
          · rw [oddCount,odd]; omega
          · rw [next_tripl,next_tripl,even,same,oc,oddCount]; omega

theorem counts_of_first {n s : ℕ} (h : FirstAt raw n s) : counts n=(s-tripl n s,tripl n s) := by
  obtain ⟨q,fq,eq,odd⟩ := first_counts h
  have t : clock n=q := by
    apply le_antisymm (Nat.sInf_le (s:={i : ℕ | step^[i] n=1}) fq.1)
    have hit := Nat.sInf_mem (s:={i : ℕ | step^[i] n=1}) (show ∃ i, step^[i] n=1 from ⟨q,fq.1⟩)
    by_contra! less
    exact fq.2 _ less hit
  change (clock n,oddCount (clock n) n)=_
  rw [t,odd]
  congr 1; omega


end HaslerCounts
namespace HaslerCounts
open Finset Function

open Real

private theorem first_suffix {n s i : ℕ} (h : FirstAt raw n s) (hi : i ≤ s) :
    FirstAt raw (raw^[i] n) (s-i) := by
  constructor
  · rw [← iterate_add_apply, Nat.sub_add_cancel hi]; exact h.1
  · intro j hj
    rw [← iterate_add_apply]
    exact h.2 _ (by omega)

private theorem time_from_pair {n s : ℕ} (h : FirstAt raw n s) :
    (counts n).1+(counts n).2=s := by
  obtain ⟨q,_,h1,h2⟩ := first_counts h
  rw [counts_of_first h]
  simp only
  omega

private theorem visit_injective {n s : ℕ} (h : FirstAt raw n s) :
    Set.InjOn (fun i => counts (raw^[i] n)) (range s) := by
  intro i hi j hj eq
  have li := mem_range.mp hi
  have lj := mem_range.mp hj
  have hi' := time_from_pair (first_suffix h li.le)
  have hj' := time_from_pair (first_suffix h lj.le)
  change counts (raw^[i] n)=counts (raw^[j] n) at eq
  rw [eq] at hi'
  omega

/-- Uniform local time of a first-arrival trajectory in a height interval. -/
theorem visits_le_pairs {n s : ℕ} (h : FirstAt raw n s) (a L : ℕ) :
    ((range s).filter fun i => raw^[i] n ∈ Ico a (a+L)).card ≤ (pairs a L).card := by
  apply card_le_card_of_injOn (fun i => counts (raw^[i] n))
  · intro i hi
    have e := mem_Ico.mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨raw^[i] n-a,mem_range.mpr (by omega),congrArg counts (by omega)⟩
  · exact (visit_injective h).mono (by intro i hi; exact (mem_filter.mp hi).1)

noncomputable def mass (n : ℕ) (I : Finset ℕ) : ℝ := ∑ i ∈ I, (1:ℝ)/(raw^[i] n : ℕ)

private theorem raw_pos {n : ℕ} (hn : 0<n) (i : ℕ) : 0<raw^[i] n := by
  induction i generalizing n with
  | zero => exact hn
  | succ i ih => rw [iterate_succ_apply]; apply ih; unfold raw OMA.S_oeis_a391017.collatz; split <;> omega

private theorem shell_mass {n s : ℕ} (h : FirstAt raw n s) (m : ℕ) :
    mass n ((range s).filter fun i => raw^[i] n ∈ Ico (32^m) (32^(m+1))) ≤ 
      3255*(31/32 : ℝ)^m := by
  let I := (range s).filter fun i => raw^[i] n ∈ Ico (32^m) (32^(m+1))
  have sub : I ⊆ (range s).filter fun i => raw^[i] n ∈ Ico 0 (0+32^(m+1)) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,mem_Ico.mpr ⟨Nat.zero_le _,by simpa using (mem_Ico.mp (mem_filter.mp hi).2).2⟩⟩
  have size := (card_le_card sub).trans ((visits_le_pairs h 0 (32^(m+1))).trans (joint_bound _ _))
  have rc : (I.card:ℝ) ≤ 105 * (31:ℝ)^(m+1) := by exact_mod_cast size
  calc
    _ ≤ ∑ _i ∈ I, 1/(32:ℝ)^m := by
      apply sum_le_sum
      intro i hi
      have lo := (mem_Ico.mp (mem_filter.mp hi).2).1
      have r : (32:ℝ)^m ≤ (raw^[i] n:ℕ) := by exact_mod_cast lo
      gcongr
    _ = (I.card:ℝ)/(32:ℝ)^m := by simp [div_eq_mul_inv]
    _ ≤ (105*(31:ℝ)^(m+1))/(32:ℝ)^m := by gcongr
    _ = _ := by rw [div_pow,pow_succ]; ring

/-- All first-arrival trajectories have a uniformly summable reciprocal tail. -/
theorem reciprocal_tail {n s : ℕ} (_hn : 0<n) (h : FirstAt raw n s) (m : ℕ) :
    mass n ((range s).filter fun i => 32^m ≤ raw^[i] n) ≤ 104160*(31/32:ℝ)^m := by
  let I (j : ℕ) := (range s).filter fun i => 32^j ≤ raw^[i] n
  let r : ℝ := 31/32
  have divide (j : ℕ) : mass n (I j) ≤ 3255*r^j + mass n (I (j+1)) := by
    let B := (range s).filter fun i => raw^[i] n ∈ Ico (32^j) (32^(j+1))
    have cover : I j = B ∪ I (j+1) := by
      ext i
      simp only [I,B,mem_union,mem_filter,mem_Ico]
      have mono : (32:ℕ)^j ≤ 32^(j+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
      constructor
      · rintro ⟨hit,lo⟩
        rcases lt_or_ge (raw^[i] n) (32^(j+1)) with below|above
        · exact Or.inl ⟨hit,lo,below⟩
        · exact Or.inr ⟨hit,above⟩
      · rintro (⟨hit,lo,_⟩|⟨hit,lo⟩)
        · exact ⟨hit,lo⟩
        · exact ⟨hit,mono.trans lo⟩
    have dis : Disjoint B (I (j+1)) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (mem_Ico.mp (mem_filter.mp hi).2).2.not_ge (mem_filter.mp hi').2
    rw [cover,mass,sum_union dis]
    exact add_le_add (shell_mass h j) le_rfl
  let M := (range s).sup (fun i => raw^[i] n)+1
  have empty (j : ℕ) (hj : M ≤ j) : I j=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have top := le_sup (f:=fun i => raw^[i] n) (mem_filter.mp hi).1
    have bot := (mem_filter.mp hi).2
    have lt := Nat.lt_pow_self (by decide : 1<32) (n:=j)
    dsimp [M] at hj
    omega
  have telescope (k j : ℕ) : M ≤ j+k →
      mass n (I j) ≤ 104160*r^j := by
    induction k generalizing j with
    | zero =>
      intro e
      rw [empty j (by omega),mass]
      simp only [sum_empty]
      dsimp [r]; positivity
    | succ k ih =>
      intro e
      have hh := ih (j+1) (by omega)
      have hd := divide j
      rw [pow_succ] at hh
      dsimp [r] at hh hd ⊢
      linarith
  exact telescope M m (by omega)


end HaslerCounts
namespace ProductCutoff
open OMA.S_oeis_a391017 Finset Function

noncomputable def factor (x : ℕ) : ℝ :=
  if x%6=4 then ((x:ℝ)-1)/x else 1

private theorem factor_bounds (x : ℕ) : 0 ≤ factor x ∧ factor x ≤ 1 ∧
    1-factor x ≤ 1/(x:ℝ) := by
  unfold factor
  split
  · rename_i h
    have pos : 0<x := by omega
    have hp : (0:ℝ)<x := by exact_mod_cast pos
    have one : (1:ℝ)≤x := by exact_mod_cast pos
    constructor
    · exact div_nonneg (by linarith) hp.le
    constructor
    · exact (div_le_one hp).mpr (by linarith)
    · apply le_of_eq; field_simp; ring
  · simp

private theorem product_diff {I : Finset ℕ} (f g : ℕ → ℝ)
    (bounds : ∀ i, 0≤f i ∧ f i≤g i ∧ g i≤1) :
    (∏ i ∈ I, g i) - (∏ i ∈ I, f i) ≤ ∑ i ∈ I, (g i-f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert x I hx ih =>
    rw [prod_insert hx,prod_insert hx,sum_insert hx]
    have sub : ∏ i ∈ I, f i ≤ ∏ i ∈ I, g i :=
      prod_le_prod (fun i _ => (bounds i).1) (fun i _ => (bounds i).2.1)
    have cap : ∏ i ∈ I, g i ≤ 1 := prod_le_one (fun i _ => (bounds i).1.trans (bounds i).2.1)
      (fun i _ => (bounds i).2.2)
    have a := mul_nonneg (sub_nonneg.mpr (bounds x).2.1) (sub_nonneg.mpr cap)
    have b := mul_nonneg (sub_nonneg.mpr ((bounds x).2.1.trans (bounds x).2.2)) (sub_nonneg.mpr sub)
    linarith

noncomputable def below (n s D : ℕ) : ℝ := ∏ i ∈ range s,
  if collatz^[i] n<D then factor (collatz^[i] n) else 1

/-- Uniform error after discarding all factors at height at least 32^m. -/
theorem cutoff {n s : ℕ} (pos : 0<n) (hit : HaslerCounts.FirstAt collatz n s) (m : ℕ) :
    (orbitProduct n s:ℝ) ≤ below n s (32^m) ∧
    below n s (32^m)-(orbitProduct n s:ℝ) ≤ 104160*(31/32:ℝ)^m := by
  let f (i : ℕ) := factor (collatz^[i] n)
  let g (i : ℕ) := if collatz^[i] n<32^m then f i else 1
  have bound (i : ℕ) : 0≤f i ∧ f i≤g i ∧ g i≤1 := by
    have h := factor_bounds (collatz^[i] n)
    dsimp [g,f]; split <;> simp only [le_refl,true_and,and_true] <;> tauto
  have eqprod : (orbitProduct n s:ℝ)=∏ i ∈ range s, f i := by
    unfold orbitProduct
    rw [prod_range_succ,hit.1]
    simp only [Nat.one_mod,OfNat.one_ne_ofNat,if_false,mul_one]
    push_cast
    apply prod_congr rfl
    intro i hi
    dsimp [f,factor]; split <;> simp_all
  rw [eqprod]
  constructor
  · exact prod_le_prod (fun i _ => (bound i).1) (fun i _ => (bound i).2.1)
  · apply (product_diff (I:=range s) f g bound).trans
    apply le_trans _ (HaslerCounts.reciprocal_tail pos hit m)
    unfold HaslerCounts.mass
    rw [Finset.sum_filter]
    apply sum_le_sum
    intro i hi
    change g i-f i ≤ if 32^m≤collatz^[i] n then 1/(collatz^[i] n:ℝ) else 0
    by_cases h : collatz^[i] n<32^m
    · simp [g,h,not_le.mpr h]
    · simpa [g,h,le_of_not_gt h] using (factor_bounds (collatz^[i] n)).2.2

/-- For every first-arrival trajectory there is a start below the cutoff
whose first-arrival product is within the certified one-sided error. -/
theorem finite_seed {n s : ℕ} (hn : 0<n) (hit : HaslerCounts.FirstAt collatz n s)
    (m : ℕ) (hD : 1<32^m) : ∃ b t : ℕ,
    0<b ∧ b<32^m ∧ HaslerCounts.FirstAt collatz b t ∧
    (orbitProduct b t:ℝ) ≤ orbitProduct n s + 104160*(31/32:ℝ)^m := by
  let D := 32^m
  have E : ∃ i : ℕ, collatz^[i] n<D := ⟨s,hit.1 ▸ hD⟩
  let i := Nat.find E
  have entry : collatz^[i] n<D := Nat.find_spec E
  have before : ∀ j < i, ¬ collatz^[j] n<D := fun _ h => Nat.find_min E h
  have le : i ≤ s := Nat.find_min' E (hit.1 ▸ hD)
  let b := collatz^[i] n
  let t := s-i
  have bp : 0<b := by
    have pos (v : ℕ) (hv : 0<v) : 0<collatz v := by unfold collatz; split <;> omega
    have allpos (j : ℕ) : 0<collatz^[j] n := by
      induction j with
      | zero => exact hn
      | succ j ih => rw [iterate_succ_apply']; exact pos _ ih
    exact allpos i
  have suffix (j : ℕ) : collatz^[j] b=collatz^[i+j] n := by
    dsimp [b]; rw [add_comm,iterate_add_apply]
  have bt : HaslerCounts.FirstAt collatz b t := by
    constructor
    · rw [suffix,show i+t=s by dsimp [t]; omega]; exact hit.1
    · intro j hj; rw [suffix]; exact hit.2 _ (by dsimp [t] at hj; omega)
  have both : below n s D=below b t D := by
    unfold below
    conv_lhs => rw [show s=i+t by dsimp [t]; omega,prod_range_add]
    have ones : (∏ j ∈ range i, if collatz^[j] n<D then factor (collatz^[j] n) else 1)=1 :=
      prod_eq_one fun j hj => if_neg (before j (mem_range.mp hj))
    rw [ones,one_mul]
    apply prod_congr rfl
    intro j hj
    rw [suffix]
  have lo := (cutoff bp bt m).1
  have hi := (cutoff hn hit m).2
  change below n s D-_ ≤ _ at hi
  rw [both] at hi
  exact ⟨b,t,bp,entry,bt,by dsimp [D] at hi; linarith⟩

end ProductCutoff

theorem OMA.solution : OMA.R_oeis_a391017_R2.H1 := by
  intro n s m hn hit before hm
  obtain ⟨b,t,bp,bd,bt,err⟩ := ProductCutoff.finite_seed hn ⟨hit,before⟩ m hm
  exact ⟨b,t,bp,bd,bt.1,bt.2,err⟩
