import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R3

-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# Keeping a positive proportion of early arrivals below a linear height cap

Use the shortcut map T. For X = 2^(4000m), take 12 blocks of 1000m
shortcut steps. Except on a set of size o(X), each block has between
490m and 510m odd inputs, and additive error at most 2^m. A block
then saves 189m bits at the scales used here. The blocks need not be
independent. On each fixed odd count, the endpoint lies in a strip
around a line of known slope. Counting the fibres of this strip
transports any sufficiently strong inverse polynomial bound in m to
the preceding block. A square root moment controls the strip width.

For the first 4000m shortcut steps stop the slope at its first
crossing of 4d. Its mean on a full set of binary residues is one.
Afterwards the accumulated contraction pays for the worst growth
within any block. After 12 blocks we are below 2^(1732m), with
at most 11320m ordinary steps left to the target. For a late peak
either at least 3900m steps remain, limiting forward growth, or
fewer remain, limiting growth backwards from the fixed target.

For context on typical trajectories see Manuel Inselmann,
https://arxiv.org/abs/2402.03276
The binary lifting, moment and periodic summation arguments reuse
my proofs for oeis-a386437.R1.H2 and the Collatz clock scaling step,
https://github.com/lefttosolve2/open-math-agents/pull/269140
https://github.com/lefttosolve2/open-math-agents/pull/270284
-/

namespace AlternatingSieve
open Function Finset Filter

def T (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, n => (if n%2=0 then 0 else 1) + count i (T n)

lemma count_add (h k x : ℕ) :
    count (h+k) x = count h x + count k (T^[h] x) := by
  induction h generalizing x with
  | zero => simp [count]
  | succ h ih => rw [Nat.succ_add,count,ih,count,iterate_succ_apply,Nat.add_assoc]

theorem lift (k x u : ℕ) :
    T^[k] (x + 2^k*u) = T^[k] x + 3^count k x*u ∧
    count k (x+2^k*u) = count k x := by
  induction k generalizing x u with
  | zero => simp [count]
  | succ k ih =>
    have pad : (2:ℕ)^(k+1)*u = 2*(2^k*u) := by rw [pow_succ]; ring
    have same : (x+2^(k+1)*u)%2=x%2 := by rw [pad]; omega
    simp only [iterate_succ_apply,count,same]
    by_cases even : x%2=0
    · have step : T (x+2^(k+1)*u) = T x + 2^k*u := by
        unfold T
        rw [same]
        simp only [even,if_true,pad]
        omega
      simpa only [step,even,if_true,zero_add] using ih (T x) u
    · have step : T (x+2^(k+1)*u) = T x + 2^k*(3*u) := by
        unfold T
        rw [same]
        simp only [even,if_false,pad]
        rw [show 2^k*(3*u) = 3*(2^k*u) by ring]
        omega
      obtain ⟨value,num⟩ := ih (T x) (3*u)
      simp only [step,even,if_false,value,num, and_true]
      rw [pow_add,pow_one]
      ring

end AlternatingSieve

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

def slope (h n : ℕ) : ℝ := 3^(count h n) / 2^h
def residue (h n : ℕ) : ℝ := T^[h] n - slope h n * n
def excess (h n : ℕ) : ℝ := 2*(count h n : ℝ) - h

lemma translate (h n u : ℕ) :
    residue h (n + 2^h*u) = residue h n ∧ excess h (n + 2^h*u) = excess h n := by
  obtain ⟨eq,eq'⟩ := lift h n u
  unfold residue slope excess
  rw [eq,eq']
  push_cast
  constructor
  · field_simp
    ring
  · rfl

lemma last (h n : ℕ) :
    residue (h+1) n = (if T^[h] n % 2 = 0 then residue h n / 2 else (3*residue h n+1)/2) ∧
    excess (h+1) n = (if T^[h] n % 2 = 0 then excess h n - 1 else excess h n + 1) := by
  have v := count_add h 1 n
  rw [show count 1 (T^[h] n) = (if T^[h] n % 2 = 0 then 0 else 1) + 0 from rfl, add_zero] at v
  unfold residue slope excess
  rw [v,iterate_succ_apply']
  by_cases e : T^[h] n % 2 = 0
  · have st : (T (T^[h] n):ℝ) * 2 = T^[h] n := by
      exact_mod_cast (show T (T^[h] n)*2 = T^[h] n by rw [T,if_pos e]; omega)
    simp only [e,if_true, add_zero, pow_succ]
    push_cast
    constructor
    · rw [show (T (T^[h] n):ℝ) = T^[h] n / (2:ℝ) by linarith]
      ring
    · ring
  · have st : (T (T^[h] n):ℝ) * 2 = 3*(T^[h] n:ℝ)+1 := by
      exact_mod_cast (show T (T^[h] n)*2 = 3*T^[h] n+1 by rw [T,if_neg e]; omega)
    simp only [e,if_false, pow_succ]
    push_cast
    constructor
    · rw [show (T (T^[h] n):ℝ) = (3*(T^[h] n:ℝ)+1) / 2 by linarith]
      ring
    · ring

lemma residue_nonneg (h n : ℕ) : 0 ≤ residue h n := by
  induction h with
  | zero => simp [residue,slope,count]
  | succ h ih =>
    rw [(last h n).1]
    split <;> positivity

lemma sqrt_pair {x : ℝ} (p : 0 ≤ x) :
    √(x/2) + √((3*x+1)/2) ≤ 39/20 * √x + 1 := by
  have a : √(x/2) ≤ 71/100 * √x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt p]
    linarith
  have b : √((3*x+1)/2) ≤ 124/100 * √x + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt p,Real.sqrt_nonneg x]
  linarith

lemma pair (h n : ℕ) :
    √(residue (h+1) n) + √(residue (h+1) (2^h+n)) ≤ 39/20*√(residue h n)+1 ∧
    excess (h+1) n ^ 2 + excess (h+1) (2^h+n) ^ 2 = 2 * excess h n ^ 2 + 2 := by
  have tr := translate h n 1
  have li := (lift h n 1).1
  simp only [mul_one] at tr li
  rw [Nat.add_comm (2^h) n,(last h n).1,(last h n).2,
    (last h _).1,(last h _).2,tr.1,tr.2,li]
  have od : 3^count h n % 2 = 1 := by rw [Nat.pow_mod]; simp
  have a := sqrt_pair (residue_nonneg h n)
  by_cases e : T^[h] n % 2 = 0
  · rw [if_pos e,if_pos e,if_neg (by omega),if_neg (by omega)]
    exact ⟨a,by ring⟩
  · have e' : (T^[h] n+3^count h n)%2 = 0 := by omega
    rw [if_neg e,if_neg e,if_pos e',if_pos e',add_comm (Real.sqrt _)]
    exact ⟨a,by ring⟩

theorem moments (h : ℕ) :
    (∑ n ∈ range (2^h), √(residue h n)) ≤ 20 * (2:ℝ)^h ∧
    (∑ n ∈ range (2^h), excess h n ^ 2) = h * (2:ℝ)^h := by
  induction h with
  | zero => simp [residue,slope,count,excess]
  | succ h ih =>
    rw [show (2:ℕ)^(h+1) = 2^h+2^h by rw [pow_succ]; omega,
      sum_range_add,sum_range_add,← sum_add_distrib,← sum_add_distrib]
    constructor
    · apply (sum_le_sum (s:=range (2^h)) (fun n _ => (pair h n).1)).trans
      rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,pow_succ]
      push_cast
      linarith [ih.1]
    · apply (sum_congr rfl (fun n _ => (pair h n).2)).trans
      rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,ih.2,pow_succ]
      push_cast
      ring

end
end ClockScaling

namespace ClockScaling
open Function Finset

lemma blocks {Q : ℕ} (p : 0 < Q) (f : ℕ → ℝ) (pos : ∀ i, 0 ≤ f i)
    (period : ∀ i, f (Q+i) = f i) {C : ℝ} (c : 0 ≤ C)
    (bound : ∑ i ∈ range Q, f i ≤ Q*C) (N : ℕ) :
    ∑ i ∈ range N, f i ≤ (N+(Q:ℝ))*C := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ Q
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => pos i)).trans
        (bound.trans (mul_le_mul_of_nonneg_right (by simp) c))
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      have a := ih k (by omega)
      rw [sum_range_add]
      simp_rw [period]
      push_cast
      linarith

end ClockScaling

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

lemma fibreBound {s B : ℝ} (p : 0 < s) (u : s ≤ 1) (b : 1 ≤ B)
    {A S : Finset ℕ} (f : ℕ → ℕ) (maps : ∀ i ∈ A, f i ∈ S)
    (close : ∀ i ∈ A, s*i ≤ f i ∧ (f i:ℝ) ≤ s*i+B) :
    s * (#A : ℝ) ≤ 2*B * (#S : ℝ) := by
  have one (j : ℕ) : s * (#(A.filter (fun i => f i = j)) : ℝ) ≤ 2*B := by
    let V := A.filter (fun i => f i = j)
    change s * (#V : ℝ) ≤ 2*B
    by_cases a : V.Nonempty
    · let x := V.min' a
      let y := V.max' a
      have xin : x ∈ V := min'_mem _ _
      have yin : y ∈ V := max'_mem _ _
      have c := card_le_card (show V ⊆ Ico x (y+1) from fun i h =>
        mem_Ico.mpr ⟨min'_le _ _ h, Nat.lt_succ_of_le (le_max' _ _ h)⟩)
      rw [Nat.card_Ico] at c
      have xy : x ≤ y := min'_le _ _ yin
      have cn : (#V:ℝ) + x ≤ (y:ℝ)+1 := by exact_mod_cast (show #V+x ≤ y+1 by omega)
      have l := (close x (mem_filter.mp xin).1).2
      have r := (close y (mem_filter.mp yin).1).1
      rw [(mem_filter.mp xin).2] at l
      rw [(mem_filter.mp yin).2] at r
      linarith [mul_le_mul_of_nonneg_left cn p.le]
    · rw [not_nonempty_iff_eq_empty.mp a,card_empty]
      push_cast
      linarith
  have total := sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  rw [← total,mul_sum]
  apply (sum_le_sum (s:=S) (fun j _ => one j)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

def mass (P : ℕ → Prop) (N : ℕ) : ℝ := #((range N).filter P)

lemma pushBound {s B L : ℝ} (p : 0 < s) (u : s ≤ 1) (b : 1 ≤ B)
    (l : 0 ≤ L) {N J : ℕ} (big : B ≤ s*N) (high : (J:ℝ) ≤ s*N)
    {P : ℕ → Prop} (thin : ∀ Y ≥ J, L * mass P Y ≤ Y)
    {A : Finset ℕ} (f : ℕ → ℕ) (bound : ∀ i ∈ A, i < N ∧ P (f i))
    (close : ∀ i ∈ A, s*i ≤ f i ∧ (f i:ℝ) ≤ s*i+B) :
    L * (#A : ℝ) ≤ 6*B*N := by
  let Y := ⌊s*N+B⌋₊+1
  have low : s*N+B < (Y:ℝ) := by simpa [Y] using Nat.lt_floor_add_one (s*N+B)
  have by' : 0 ≤ B := by linarith
  have top : (Y:ℝ) ≤ 3*(s*N) := by
    unfold Y
    push_cast
    linarith [Nat.floor_le (show 0 ≤ s*N+B by positivity)]
  have yt : J ≤ Y := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have maps : ∀ i ∈ A, f i ∈ (range Y).filter P := by
    intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, (bound i hi).2⟩
    exact Nat.cast_lt (α:=ℝ) |>.mp (((close i hi).2.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound i hi).1.le) p.le) B)).trans_lt low)
  apply le_of_mul_le_mul_left _ p
  calc
    _ = L * (s * (#A:ℝ)) := by ring
    _ ≤ L * (2*B * mass P Y) := mul_le_mul_of_nonneg_left (fibreBound p u b f maps close) l
    _ = 2*B * (L * mass P Y) := by ring
    _ ≤ 2*B * (3*(s*N)) := mul_le_mul_of_nonneg_left ((thin Y yt).trans top) (by positivity)
    _ = _ := by ring

end
end CappedArrivals

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

lemma count_le (h n : ℕ) : count h n ≤ h := by
  induction h generalizing n with
  | zero => simp [count]
  | succ h ih =>
    rw [count]
    specialize ih (T n)
    split <;> omega

lemma twins (h n : ℕ) :
    (count (h+1) n = count h n ∧ count (h+1) (2^h+n) = count h n+1) ∨
    (count (h+1) n = count h n+1 ∧ count (h+1) (2^h+n) = count h n) := by
  have li := lift h n 1
  simp only [mul_one] at li
  rw [Nat.add_comm (2^h) n,count_add,count_add,li.1,li.2]
  have od : 3^count h n % 2 = 1 := by rw [Nat.pow_mod]; simp
  simp only [count,add_zero]
  split_ifs <;> omega

def weight (a : ℝ) (h n : ℕ) := a ^ count h n + a ^ (h-count h n)

lemma weightSum (a : ℝ) (h : ℕ) :
    ∑ i ∈ range (2^h), weight a h i = 2*(1+a)^h := by
  induction h with
  | zero => simp [weight,count]; ring
  | succ h ih =>
    rw [show (2:ℕ)^(h+1) = 2^h+2^h by rw [pow_succ]; omega,
      sum_range_add,← sum_add_distrib,pow_succ,← mul_assoc,← ih,sum_mul]
    apply sum_congr rfl
    intro i _
    have hl := count_le h i
    unfold weight
    rcases twins h i with ⟨l,r⟩|⟨l,r⟩ <;>
      rw [l,r,show h+1-count h i=h-count h i+1 by omega,
        show h+1-(count h i+1)=h-count h i by omega,pow_succ,pow_succ] <;> ring

def ratio : ℝ := ((101:ℝ)/100)^1000 / ((51:ℝ)/50)^510

lemma ratio_lt : ratio < 1 := by
  unfold ratio
  rw [div_lt_one (by positivity)]
  rw [show 1000=100*10 by rfl,show 510=51*10 by rfl,pow_mul,pow_mul]
  exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)

lemma weightBound (m N : ℕ) (large : 2^(1000*m) ≤ N) :
    (∑ i ∈ range N, weight (51/50) (1000*m) i) ≤
      4*N*ratio^m*((51:ℝ)/50)^(510*m) := by
  let h := 1000*m
  let a := (51:ℝ)/50
  let c := (101:ℝ)/100
  have eq : 1+a = 2*c := by unfold a c; norm_num
  have bound : ∑ i ∈ range (2^h), weight a h i ≤ ((2^h:ℕ):ℝ)*(2*c^h) := by
    rw [weightSum,eq,mul_pow]
    push_cast
    exact le_of_eq (by ring)
  have periodic (i : ℕ) : weight a h (2^h+i) = weight a h i := by
    have li := (lift h i 1).2
    rw [mul_one] at li
    rw [weight,Nat.add_comm,li,weight]
  apply (blocks (by positivity : 0 < (2:ℕ)^h) (weight a h)
    (fun i => by unfold weight a; positivity) periodic (by unfold c; positivity) bound N).trans
  have large' : ((2^h:ℕ):ℝ) ≤ N := by exact_mod_cast large
  have e : ratio^m * a^(510*m) = c^h := by
    change (c^1000 / a^510)^m * a^(510*m) = c^(1000*m)
    rw [div_pow,pow_mul a,pow_mul c,div_mul_cancel₀ _ (by unfold a; positivity)]
  rw [mul_assoc (4*(N:ℝ)), e]
  linarith [mul_le_mul_of_nonneg_right large' (show 0 ≤ c^h by unfold c; positivity)]

end
end CappedArrivals

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

def normal (m n : ℕ) := 490*m ≤ count (1000*m) n ∧ count (1000*m) n ≤ 510*m
def good (m : ℕ) (B : ℝ) (n : ℕ) : Prop := normal m n ∧ residue (1000*m) n ≤ B

lemma charge {P : ℕ → Prop} {N : ℕ} (f : ℕ → ℝ) (pos : ∀ i, 0 ≤ f i)
    {c : ℝ} (pay : ∀ i, P i → c ≤ f i) :
    c * mass P N ≤ ∑ i ∈ range N, f i := by
  let A := (range N).filter P
  calc
    _ = ∑ _ ∈ A, c := by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
    _ ≤ ∑ i ∈ A, f i := sum_le_sum (fun i hi => pay i (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => pos i)

lemma splitMass {P Q R : ℕ → Prop} (N : ℕ) (cases : ∀ i, P i → Q i ∨ R i) :
    mass P N ≤ mass Q N + mass R N := by
  unfold mass
  have sub : (range N).filter P ⊆ (range N).filter Q ∪ (range N).filter R := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    rw [mem_union,mem_filter,mem_filter]
    exact (cases i hp).imp (And.intro hi) (And.intro hi)
  exact_mod_cast ((card_le_card sub).trans (card_union_le _ _))

lemma countTail (m N : ℕ) (large : 2^(1000*m) ≤ N) :
    mass (fun i => ¬normal m i) N ≤ 4*N*ratio^m := by
  let a := (51:ℝ)/50
  have p : 1 ≤ a := by unfold a; norm_num
  have pay (i : ℕ) (bad : ¬normal m i) :
      a^(510*m) ≤ weight a (1000*m) i := by
    unfold weight
    unfold normal at bad
    by_cases h : 490*m ≤ count (1000*m) i
    · exact (pow_le_pow_right₀ p (show 510*m ≤ count (1000*m) i by omega)).trans
        (le_add_of_nonneg_right (by unfold a; positivity))
    · exact (pow_le_pow_right₀ p (show 510*m ≤ 1000*m-count (1000*m) i by omega)).trans
        (le_add_of_nonneg_left (by unfold a; positivity))
  apply le_of_mul_le_mul_left _ (show 0 < a^(510*m) by unfold a; positivity)
  rw [mul_comm _ (4*N*ratio^m)]
  exact (charge _ (fun i => by unfold weight a; positivity) pay).trans (weightBound m N large)

lemma residueTail (m N : ℕ) (large : 2^(1000*m) ≤ N) (R : ℝ) :
    R * mass (fun i => R^2 < residue (1000*m) i) N ≤ 40*N := by
  let h := 1000*m
  let f := fun i => √(residue h i)
  have pay (i : ℕ) (bad : R^2 < residue h i) : R ≤ f i :=
    (Real.le_sqrt_of_sq_le bad.le)
  have bd : ∑ i ∈ range (2^h), f i ≤ ((2^h:ℕ):ℝ)*20 := by
    rw [mul_comm]
    push_cast
    exact (moments h).1
  have period (i : ℕ) : f (2^h+i) = f i := by
    have e := (translate h i 1).1
    rw [mul_one] at e
    unfold f
    rw [Nat.add_comm,e]
  apply (charge f (fun i => Real.sqrt_nonneg _) pay).trans
  apply (blocks (by positivity) f (fun i => Real.sqrt_nonneg _) period (by norm_num) bd N).trans
  linarith [show ((2^h:ℕ):ℝ) ≤ N by exact_mod_cast large]

theorem firstBlock (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ N ≥ 2^(1000*m),
    (m:ℝ)^k * mass (fun i => ¬good m (((m:ℝ)^k)^2) i) N ≤ 44*N := by
  have ev := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by unfold ratio; positivity) ratio_lt).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [ev] with m hm
  change (m:ℝ)^k*ratio^m < 1 at hm
  intro N hn
  let R := (m:ℝ)^k
  have u := splitMass (P:=fun i => ¬good m (R^2) i) (Q:=fun i => ¬normal m i)
    (R:=fun i => R^2 < residue (1000*m) i) N (by unfold good; intro i; simp; tauto)
  have v : R * mass (fun i => ¬normal m i) N ≤ 4*N := by
    apply (mul_le_mul_of_nonneg_left (countTail m N hn) (by unfold R; positivity : 0 ≤ R)).trans
    unfold R
    linarith [mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg (α:=ℝ) N)]
  apply (mul_le_mul_of_nonneg_left u (by unfold R; positivity : 0 ≤ R)).trans
  linarith [residueTail m N hn R]

end
end CappedArrivals

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

def size (r m : ℕ) := 2^((r+3)*250*m)

def rate (m u : ℕ) : ℝ := 3^u / 2^(1000*m)

lemma slopes {m u : ℕ} (a : 490*m ≤ u) (b : u ≤ 510*m) :
    1 ≤ rate m u * 2^(230*m) ∧ rate m u * 2^(190*m) ≤ 1 := by
  have x : (2:ℝ)^770 ≤ 3^490 := by
    exact_mod_cast (show (2:ℕ)^770 ≤ 3^490 by decide +kernel)
  have y : (3:ℝ)^510 ≤ 2^810 := by
    exact_mod_cast (show (3:ℕ)^510 ≤ 2^810 by decide +kernel)
  unfold rate
  constructor
  · rw [div_mul_eq_mul_div,one_le_div (by positivity)]
    calc
      _ = ((2:ℝ)^770)^m * 2^(230*m) := by rw [← pow_mul,← pow_add]; congr 1; omega
      _ ≤ ((3:ℝ)^490)^m * 2^(230*m) := by gcongr
      _ ≤ _ := by rw [← pow_mul]; gcongr; norm_num
  · rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    calc
      _ ≤ ((3:ℝ)^510)^m * 2^(190*m) := by rw [← pow_mul]; gcongr; norm_num
      _ ≤ ((2:ℝ)^810)^m * 2^(190*m) := by gcongr
      _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

lemma scale {m r N u : ℕ} (a : 490*m ≤ u) (b : u ≤ 510*m) (high : size (r+1) m ≤ N) :
    rate m u ≤ 1 ∧ ((size r m):ℝ) ≤ rate m u*N := by
  have p : 0 < rate m u := by unfold rate; positivity
  obtain ⟨l,h⟩ := slopes a b
  constructor
  · exact (le_mul_of_one_le_right p.le (one_le_pow₀ (by norm_num))).trans h
  · have g : 2^(230*m) * size r m ≤ N := by
      apply le_trans _ high
      unfold size
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right m (by omega)
    have g' : (2:ℝ)^(230*m) * size r m ≤ N := by exact_mod_cast g
    calc
      _ ≤ rate m u * 2^(230*m) * size r m :=
        le_mul_of_one_le_left (by positivity) l
      _ ≤ _ := by rw [mul_assoc]; gcongr

lemma transport {m N r : ℕ} (pos : 1 ≤ m) (high : size (r+1) m ≤ N)
    {B L : ℝ} (b : 1 ≤ B) (small : B ≤ 2^m) (l : 0 ≤ L)
    {P : ℕ → Prop} (thin : ∀ Y ≥ size r m, L * mass P Y ≤ Y) :
    L * mass (fun i => good m B i ∧ P (T^[1000*m] i)) N ≤ 126*m*B*N := by
  let h := 1000*m
  let F := T^[h]
  let I := Icc (490*m) (510*m)
  let A (u : ℕ) := (range N).filter (fun i => count h i = u ∧ residue h i ≤ B ∧ P (F i))
  let Q := fun i => good m B i ∧ P (T^[1000*m] i)
  have sub : (range N).filter Q ⊆ I.biUnion A := by
    intro i hi
    obtain ⟨hi,⟨⟨ha,hb⟩,hc⟩,hp⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨count h i,mem_Icc.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨hi,rfl,hc,hp⟩⟩
  have one (u : ℕ) (hu : u ∈ I) : L * (#(A u):ℝ) ≤ 6*B*N := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hu
    obtain ⟨lo,hi⟩ := scale ha hb high
    have big : B ≤ rate m u*N := by
      apply small.trans (le_trans _ hi)
      unfold size
      push_cast
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.le_mul_of_pos_left _ (by positivity)
    apply pushBound (by unfold rate; positivity) lo b l big hi thin F
    · intro i hit
      obtain ⟨hi,_,_,hp⟩ := mem_filter.mp hit
      exact ⟨mem_range.mp hi,hp⟩
    · intro i hit
      obtain ⟨_,hc,hr,_⟩ := mem_filter.mp hit
      have low := residue_nonneg h i
      unfold residue ClockScaling.slope at hr low
      rw [hc] at hr low
      unfold rate F
      unfold h at hr low ⊢
      constructor <;> linarith
  have ni : (#I:ℝ) ≤ 21*m := by
    exact_mod_cast (show #I ≤ 21*m by unfold I; rw [Nat.card_Icc]; omega)
  calc
    _ ≤ L * (∑ u ∈ I, (#(A u):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ l
      unfold mass
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      apply le_trans _ (card_biUnion_le (s:=I) (t:=A))
      apply card_le_card
      intro i hi
      apply sub
      simpa only [Q, mem_filter] using hi
    _ ≤ ∑ _ ∈ I, 6*B*N := by rw [mul_sum]; exact sum_le_sum one
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right ni (show 0 ≤ B*N by have : 0 ≤ B := by linarith
                                                               positivity)]

end
end CappedArrivals

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

def chain (m : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | r+1, n => good m (2^m) n ∧ chain m r (T^[1000*m] n)

lemma most (r k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ N ≥ size r m,
    (m:ℝ)^k * mass (fun i => ¬chain m r i) N ≤ N := by
  induction r generalizing k with
  | zero =>
    exact Eventually.of_forall (fun m N _ => by simp [mass,chain])
  | succ r ih =>
    have sm := (tendsto_pow_const_div_const_pow_of_one_lt ((k+1)*2)
      (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [eventually_ge_atTop 170,sm,firstBlock (k+1),ih ((k+1)*3+1)]
      with m hm hsm first tail
    intro N high
    let R := (m:ℝ)^(k+1)
    let P := fun i => ¬chain m r i
    have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have b : 1 ≤ R := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
    have small : R^2 ≤ 2^m := by
      change (m:ℝ)^((k+1)*2) / 2^m < 1 at hsm
      rw [pow_mul,div_lt_one (by positivity)] at hsm
      exact hsm.le
    have big : 2^(1000*m) ≤ N := by
      apply le_trans _ high
      unfold size
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by omega))
    have bad : R * mass (fun i => ¬good m (R^2) i) N ≤ 44*N := first N big
    let Q := fun i => good m (R^2) i ∧ P (T^[1000*m] i)
    have tb : R * mass Q N ≤ 126*N := by
      have t := transport (by omega : 1 ≤ m) high (one_le_pow₀ b) small
        (by positivity : 0 ≤ (m:ℝ)^((k+1)*3+1)) tail
      rw [pow_succ,pow_mul] at t
      change R^3 * m * mass Q N ≤ _ at t
      apply le_of_mul_le_mul_left _ (show 0 < R^2*m by unfold R; positivity)
      linarith
    have sp := splitMass (P:=fun i => ¬chain m (r+1) i)
      (Q:=fun i => ¬good m (R^2) i) (R:=Q) N (by
        intro i hi
        by_cases g : good m (R^2) i
        · exact Or.inr ⟨g,fun h => hi (by rw [chain]; exact ⟨⟨g.1,g.2.trans small⟩,h⟩)⟩
        · exact Or.inl g)
    have net : R * mass (fun i => ¬chain m (r+1) i) N ≤ 170*N := by
      linarith [mul_le_mul_of_nonneg_left sp (by unfold R; positivity : 0 ≤ R)]
    have gm : (170:ℝ) ≤ m := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ mp
    unfold R at net
    rw [pow_succ] at net
    linarith [mul_le_mul_of_nonneg_right gm (Nat.cast_nonneg (α:=ℝ) N)]

theorem typical : ∀ᶠ m : ℕ in atTop,
    (m:ℝ)*mass (fun i => ¬chain m 12 i) (2^(4000*m)) ≤ ((2^(4000*m):ℕ):ℝ) := by
  filter_upwards [most 12 1] with m h
  simpa only [pow_one] using h (2^(4000*m))
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show (12+3)*250*m ≤ 4000*m by omega))

end
end CappedArrivals

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

def stopped (D : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | h+1, n => if D ≤ stopped D h n then stopped D h n else ClockScaling.slope (h+1) n

lemma stopPeriod (D : ℝ) (h n v : ℕ) :
    stopped D h (n+2^h*v) = stopped D h n := by
  induction h generalizing v with
  | zero => simp [stopped]
  | succ h ih =>
    have e : stopped D h (n+2^(h+1)*v) = stopped D h n := by
      rw [pow_succ,mul_assoc]
      exact ih _
    simp only [stopped,e]
    unfold ClockScaling.slope
    rw [(lift (h+1) n v).2]

lemma stopNonneg (D : ℝ) (h n : ℕ) : 0 ≤ stopped D h n := by
  induction h with
  | zero => simp [stopped]
  | succ h ih =>
    rw [stopped]
    split
    · exact ih
    · unfold ClockScaling.slope; positivity

lemma stopBelow (D : ℝ) (h n : ℕ) (g : stopped D h n < D) :
    stopped D h n = ClockScaling.slope h n ∧
      ∀ j ≤ h, ClockScaling.slope j n < D := by
  induction h with
  | zero =>
    simp [stopped] at g
    simp [stopped,ClockScaling.slope,count,g]
  | succ h ih =>
    rw [stopped] at g ⊢
    split_ifs at g ⊢ with e
    · exact False.elim (not_lt.mpr e g)
    · refine ⟨rfl,fun j hj => ?_⟩
      rcases hj.eq_or_lt with rfl|lt
      · exact g
      · exact (ih (lt_of_not_ge e)).2 j (by omega)

lemma stopPair (D : ℝ) (h n : ℕ) :
    stopped D (h+1) n + stopped D (h+1) (2^h+n) = 2 * stopped D h n := by
  have eq := stopPeriod D h n 1
  rw [mul_one,Nat.add_comm] at eq
  simp only [stopped,eq]
  split_ifs with e
  · ring
  · rw [(stopBelow D h n (lt_of_not_ge e)).1]
    unfold ClockScaling.slope
    rcases twins h n with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,pow_succ,pow_succ] <;> ring

lemma stopSum (D : ℝ) (h : ℕ) :
    ∑ i ∈ range (2^h), stopped D h i = (2:ℝ)^h := by
  induction h with
  | zero => simp [stopped]
  | succ h ih =>
    rw [show (2:ℕ)^(h+1) = 2^h+2^h by rw [pow_succ]; omega,
      sum_range_add,← sum_add_distrib]
    apply (sum_congr rfl (fun n _ => stopPair D h n)).trans
    rw [← mul_sum,ih,pow_succ']

lemma maxBound (D : ℝ) (h : ℕ) :
    D * mass (fun i => D ≤ stopped D h i) (2^h) ≤ (2:ℝ)^h := by
  exact (charge (stopped D h) (stopNonneg D h) (fun _ x => x)).trans_eq (stopSum D h)

lemma errorBound (h n : ℕ) : residue h n ≤ (2:ℝ)^h := by
  induction h with
  | zero => simp [residue,ClockScaling.slope,count]
  | succ h ih =>
    rw [(last h n).1,pow_succ]
    have w : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    split <;> linarith

lemma early {h n D : ℕ} (a : n < 2^h) (g : stopped D h n < D)
    {j : ℕ} (hj : j ≤ h) : T^[j] n ≤ (D+1)*2^h := by
  have u := (stopBelow D h n g).2 j hj
  have v := (errorBound j n).trans (pow_le_pow_right₀ (by norm_num) hj)
  have w : (n:ℝ) ≤ 2^h := by exact_mod_cast a.le
  unfold residue at v
  have o := mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg (α:=ℝ) n)
  have b : (T^[j] n:ℝ) ≤ (D+1)*2^h := by
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) D)]
  exact_mod_cast b

end
end CappedArrivals

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

lemma growth {k b : ℕ} (a : b ≤ 5*k) : 3^b ≤ 2^b * 2^(3*k) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a
  have big : (3:ℕ)^(5*k) ≤ 2^(5*k) * 2^(3*k) := by
    rw [← pow_add,← Nat.add_mul,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  rw [hi,pow_add,pow_add] at big
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^i by positivity)
  have v := Nat.mul_le_mul_left (3^b) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)
  exact (v.trans big).trans_eq (by ring)

lemma grow (x b : ℕ) : 2^b*(T^[b] x + 1) ≤ 3^b*(x+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have step : 2*(T (T^[b] x)+1) ≤ 3*(T^[b] x+1) := by
      unfold T; split <;> omega
    rw [iterate_succ_apply',pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (2^b) step,ih]

lemma shrink {m n E : ℕ} (pos : 1 ≤ m) (large : 191 ≤ E)
    (a : n < 2^(E*m)) (g : good m (2^m) n) :
    T^[1000*m] n < 2^((E-189)*m) := by
  have b := (slopes g.1.1 g.1.2).2
  change ClockScaling.slope (1000*m) n * 2^(190*m) ≤ 1 at b
  have s : 0 < ClockScaling.slope (1000*m) n := by unfold ClockScaling.slope; positivity
  have c : (n:ℝ) < 2^(190*m)*2^((E-190)*m) := by
    rw [← pow_add,← Nat.add_mul,show 190+(E-190) = E by omega]
    exact_mod_cast a
  have d : ClockScaling.slope (1000*m) n * n < 2^((E-190)*m) := by
    apply (mul_lt_mul_of_pos_left c s).trans_le
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) b
  have e : (2:ℝ)^m ≤ 2^((E-190)*m) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
  have er := g.2
  unfold residue at er
  have r : (T^[1000*m] n:ℝ) < 2^((E-189)*m) := by
    have u : (E-190)*m+1 ≤ (E-189)*m := by
      rw [show E-189 = E-190+1 by omega,add_mul]
      omega
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u)
    rw [pow_succ]
    linarith
  exact_mod_cast r

theorem progress {m n : ℕ} (p : 1 ≤ m) (a : n < 2^(4000*m)) (g : chain m 12 n)
    (j : ℕ) (u : j ≤ 12) :
    T^[j*(1000*m)] n < 2^((4000-189*j)*m) ∧
    j*(490*m) ≤ count (j*(1000*m)) n ∧ chain m (12-j) (T^[j*(1000*m)] n) := by
  induction j with
  | zero => simpa [count] using And.intro a g
  | succ j ih =>
    obtain ⟨b,c,d⟩ := ih (by omega)
    rw [show 12-j = 12-(j+1)+1 by omega,chain] at d
    rw [Nat.succ_mul j (1000*m),Nat.succ_mul j (490*m),count_add,
      add_comm (j*(1000*m)),iterate_add_apply]
    have w := shrink p (by omega) b d.1
    rw [show 4000-189*j-189=4000-189*(j+1) by omega] at w
    exact ⟨w,Nat.add_le_add c d.1.1.1,d.2⟩

lemma mid {m n : ℕ} (p : 1 ≤ m) (a : n < 2^(4000*m)) (g : chain m 12 n)
    {i : ℕ} (l : 4000*m ≤ i) (u : i ≤ 12000*m) : T^[i] n ≤ 2^(4000*m) := by
  let h := 1000*m
  let j := i/h
  let b := i%h
  have hp : 0 < h := by unfold h; omega
  have ju : j ≤ 12 := by
    apply Nat.le_of_lt_succ
    unfold j
    rw [Nat.div_lt_iff_lt_mul hp]
    unfold h; omega
  have jl : 4 ≤ j := by
    unfold j
    rw [Nat.le_div_iff_mul_le hp]
    unfold h; omega
  have bj : i = b+j*h := by rw [Nat.mul_comm j h]; exact (Nat.mod_add_div i h).symm
  have bs : b ≤ 5*(200*m) := by have v := Nat.mod_lt i hp; unfold b h; unfold h at v; omega
  let x := T^[j*h] n
  have bnd : x+1 ≤ 2^(3244*m) := by
    apply le_trans (Nat.succ_le_of_lt (progress p a g j ju).1)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by omega))
  rw [bj,iterate_add_apply]
  apply le_trans (Nat.le_succ (T^[b] x))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
  apply (grow x b).trans
  apply (Nat.mul_le_mul (growth bs) bnd).trans
  rw [mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end
end CappedArrivals

/- Growth before a deadline in ordinary time. -/

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

open CollatzConjecture

lemma ordinary (n h : ℕ) :
    collatzStep^[h+count h n] n = T^[h] n ∧
    ∀ j ≤ h+count h n, ∃ i ≤ h, collatzStep^[j] n ≤ 2*T^[i] n := by
  induction h with
  | zero =>
    simp [count]
    omega
  | succ h ih =>
    let x := T^[h] n
    let u := h+count h n
    let e := if x%2=0 then 1 else 2
    have te : h+1+count (h+1) n = u+e := by
      rw [count_add h 1 n]
      unfold u e x
      simp only [count,add_zero]
      split <;> omega
    have eq : collatzStep^[e] x = T x := by
      by_cases a : x%2=0
      · simp [e,a,T,collatzStep,Nat.even_iff]
      · have ae : (3*x+1)%2=0 := by omega
        simp [e,a,T,collatzStep,Nat.even_iff,ae,iterate_succ_apply]
    have xu : collatzStep^[u] n = x := ih.1
    have eq' : collatzStep^[h+1+count (h+1) n] n = T^[h+1] n := by
      rw [te,add_comm u,iterate_add_apply,xu,eq,iterate_succ_apply']
    refine ⟨eq',fun j hj => ?_⟩
    by_cases ju : j ≤ u
    · obtain ⟨i,ii,ie⟩ := ih.2 j ju
      exact ⟨i,by omega,ie⟩
    refine ⟨h+1,le_rfl,?_⟩
    rcases hj.eq_or_lt with rfl|a
    · rw [eq']; omega
    · have e2 : e = 2 := by
        have ub : e ≤ 2 := by unfold e; split <;> omega
        omega
      have odd : x%2 ≠ 0 := by unfold e at e2; split at e2 <;> omega
      rw [show j=u+1 by omega,iterate_succ_apply',xu,iterate_succ_apply']
      change collatzStep x ≤ 2*T x
      simp only [collatzStep,Nat.even_iff,odd,if_false,T]
      omega

lemma backwards (x k : ℕ) : x ≤ 2^k * collatzStep^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u (y : ℕ) : y ≤ 2*collatzStep y := by
      simp only [collatzStep,Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply',pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (u _))

lemma doubleStep (x : ℕ) : 2*(collatzStep (collatzStep x)+2) ≤ 3*(x+2) := by
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

lemma paired (x q : ℕ) :
    2^q*(collatzStep^[2*q] x+2) ≤ 3^q*(x+2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ 2 q,iterate_succ_apply',iterate_succ_apply',pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (2^q) (doubleStep (collatzStep^[2*q] x)),ih]

lemma shortGrowth {x m k : ℕ} (p : 1 ≤ m) (a : x < 2^(1732*m))
    (time : k ≤ 7420*m) : collatzStep^[k] x ≤ 2^(4000*m) := by
  let q := k/2
  have qt : q ≤ 5*(742*m) := by unfold q; omega
  have v : collatzStep^[2*q] x+2 ≤ 2^(3*(742*m))*(x+2) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^q by positivity)
    rw [← mul_assoc]
    exact (paired x q).trans (Nat.mul_le_mul_right _ (growth qt))
  have w : collatzStep^[k] x ≤ 3*(collatzStep^[2*q] x+2) := by
    rcases (show k=2*q ∨ k=2*q+1 by unfold q; omega) with z|z
    · nth_rw 1 [z]
      omega
    · nth_rw 1 [z]
      rw [iterate_succ_apply']
      unfold collatzStep
      split <;> omega
  have c : x+2 ≤ 2^(1732*m+1) := by rw [pow_succ]; omega
  calc
    _ ≤ _ := w
    _ ≤ 3*(2^(3*(742*m))*2^(1732*m+1)) :=
      Nat.mul_le_mul_left _ (v.trans (Nat.mul_le_mul_left _ c))
    _ ≤ 2^2*(2^(3*(742*m))*2^(1732*m+1)) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma late {x m b k t : ℕ} (p : 1 ≤ m) (a : x < 2^(1732*m))
    (small : b ≤ m) (time : t ≤ 11320*m) (arrive : collatzStep^[t] x = b)
    (u : k ≤ t) : collatzStep^[k] x ≤ 2^(4000*m) := by
  by_cases q : k ≤ 7420*m
  · exact shortGrowth p a q
  have z := backwards (collatzStep^[k] x) (t-k)
  rw [← iterate_add_apply,Nat.sub_add_cancel u,arrive] at z
  have h : b ≤ 2^m := small.trans (Nat.lt_two_pow_self).le
  apply z.trans
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end CappedArrivals

/- Transfer from early arrivals to early capped arrivals. -/

namespace CappedArrivals
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open ClockScaling (residue residue_nonneg translate last moments blocks)
open scoped Classical
noncomputable section

open CollatzConjecture

lemma capPath {m n t b D : ℕ} (p : 1 ≤ m) (a : n < 2^(4000*m)) (g : chain m 12 n)
    (low : stopped D (4000*m) n < D) (small : b ≤ m) (ht : t ≤ 29200*m)
    (hit : collatzStep^[t] n = b) (j : ℕ) (hj : j ≤ t) :
    collatzStep^[j] n ≤ 2*(D+1)*2^(4000*m) := by
  let h := 12000*m
  let u := h+count h n
  obtain ⟨eq,way⟩ := ordinary n h
  by_cases q : j ≤ u
  · obtain ⟨i,hi,c⟩ := way j q
    apply c.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    by_cases v : i ≤ 4000*m
    · exact early a low v
    exact (mid p a g (le_of_not_ge v) hi).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨last,steps,_⟩ := progress p a g 12 le_rfl
  rw [show 12*(1000*m)=h by unfold h; omega,show 4000-189*12=1732 by rfl] at last
  rw [show 12*(1000*m)=h by unfold h; omega] at steps
  have lu : 17880*m ≤ u := by unfold u; have hh : h=12000*m := rfl; omega
  have endpt : collatzStep^[t-u] (T^[h] n) = b := by
    rw [← eq,← iterate_add_apply,Nat.sub_add_cancel (show h+count h n ≤ t by change u ≤ t; omega)]
    exact hit
  have safe := late p last small (by omega : t-u ≤ 11320*m) endpt
    (by omega : j-u ≤ t-u)
  rw [← eq,← iterate_add_apply,Nat.sub_add_cancel (show h+count h n ≤ j by change u ≤ j; omega)] at safe
  exact safe.trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma removeLoss (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (X d : ℕ) (orig : X ≤ d * #((range X).filter P))
    (loss : (2:ℝ)*d * mass R X ≤ X)
    (sub : ∀ i < X, P i → Q i ∨ R i) :
    X ≤ 2*d * #((range X).filter Q) := by
  have s : (range X).filter P ⊆ (range X).filter Q ∪ (range X).filter R := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    rw [mem_union,mem_filter,mem_filter]
    exact (sub i (mem_range.mp hi) hp).imp (And.intro hi) (And.intro hi)
  have count := (card_le_card s).trans (card_union_le _ _)
  have bd : 2*d * #((range X).filter R) ≤ X := by
    unfold mass at loss
    exact_mod_cast loss
  have w := Nat.mul_le_mul_left (2*d) count
  rw [mul_add] at w
  rw [mul_assoc 2 d] at w
  omega

end
end CappedArrivals

open CollatzConjecture Function Finset Filter CappedArrivals
open scoped Classical

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R3.H1 := by
  intro b d hb hd
  let D := 4*d
  obtain ⟨M,typ⟩ := eventually_atTop.1 typical
  refine ⟨2*(D+1),M+b+D,by positivity,?_⟩
  intro m hm X
  let A := fun i => ¬chain m 12 i
  let B := fun i => (D:ℝ) ≤ stopped D (4000*m) i
  let R := fun i => A i ∨ B i
  have pm : 1 ≤ m := by omega
  have t : (m:ℝ) * mass A X ≤ X := typ m (by omega)
  have a : (D:ℝ) * mass A X ≤ X :=
    (mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ m by exact_mod_cast (show D ≤ m by omega))
      (show 0 ≤ mass A X by unfold mass; positivity)).trans t
  have c : (D:ℝ) * mass B X ≤ X := by
    unfold X
    push_cast
    exact maxBound D (4000*m)
  have s : mass R X ≤ mass A X + mass B X := splitMass X (fun _ x => x)
  have loss : (2:ℝ)*d * mass R X ≤ X := by
    have e : (D:ℝ) = 4*d := by unfold D; push_cast; rfl
    rw [e] at a c
    linarith [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) d)]
  intro orig
  apply removeLoss (fun n => ∃ t ≤ 29200*m, collatzStep^[t] n = b)
    (fun n => ∃ t ≤ 29200*m, collatzStep^[t] n = b ∧
      ∀ j ≤ t, collatzStep^[j] n ≤ 2*(D+1)*X) R X d orig loss
  intro i hi hit
  by_cases q : R i
  · exact Or.inr q
  obtain ⟨t,ht,eq⟩ := hit
  have g : chain m 12 i := Classical.byContradiction fun ng => q (Or.inl ng)
  have low : stopped D (4000*m) i < D := lt_of_not_ge (fun ge => q (Or.inr ge))
  exact Or.inl ⟨t,ht,eq,capPath pm hi g low (by omega) ht eq⟩
