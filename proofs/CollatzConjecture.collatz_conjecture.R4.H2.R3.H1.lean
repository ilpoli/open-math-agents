import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R3

-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# Concentration of invariant equivalence classes

We use the shortcut Collatz map T. For a block of 2t² steps the expected
odd count is t². Compare the orbit to multiplication by (3/4)^(t²).
The exact second moment of the centered count and a uniform bound for
the mean square root of the intercept control exceptions. The identity
T(2x+1) = 3x+2 lets us pay for each intervening factor of three once.

At t = 2^j the resulting normalized error is at most 420/(j+1)^2.
A bounded number of blocks suffices per level. Their errors sum to a
small tail from a sufficiently high starting level. The resulting integer
cells reproduce a short initial list of classes on large intervals.

Fixed integer dilations preserve the proportion of each class up to an
error tending to zero. This applies to every row of the indicator of
inequivalence. Averaging over cells therefore gives one class that covers
almost all starts at every sufficiently large cutoff.

The binary lift and smooth dilation arguments adapt the author's work
in PRs 269140, 269373 and 269679. Here the edge estimates follow from the
rate hypothesis directly.
-/

namespace AlternatingSieve
open Function

def T (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, n => (if n%2=0 then 0 else 1) + count i (T n)

lemma count_add (h k x : ℕ) :
    count (h+k) x = count h x + count k (T^[h] x) := by
  induction h generalizing x with
  | zero => simp [count]
  | succ h ih => rw [Nat.succ_add,count,ih,count,iterate_succ_apply,Nat.add_assoc]

-- Binary lifting as in the earlier MixedTriple.shortcut_dyadic_shift_with_count.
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

/- Two different 2,3-smooth numbers can have ratio arbitrarily close to one.
Pigeonhole normalized powers of three into short binary mantissa intervals. -/
namespace WindowCover
open Finset
def Smooth (n : ℕ) := ∃ i j : ℕ, n=2^i*3^j

lemma distinguish {i j k l : ℕ} (e : 2^i*3^k = 2^j*3^l) : k=l := by
  have f (a b : ℕ) : (2^a*3^b:ℕ).factorization 3 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),
      Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
    simp
  rw [← f i k,← f j l,e]

lemma close_scales (B : ℕ) (pB : 0 < B) :
    ∃ a b : ℕ, Smooth a ∧ Smooth b ∧ 0 < b ∧ b < a ∧ B*a ≤ (B+1)*b := by
  let L (i : ℕ) := Nat.log 2 (3^i)
  let c (i : ℕ) := B*3^i / 2^L i
  have bound (i : ℕ) : B ≤ c i ∧ c i < B*2 := by
    have low : 2^L i ≤ 3^i := Nat.pow_log_le_self _ (by positivity)
    have high : 3^i < 2^L i*2 := by simpa [L,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) (3^i)
    constructor
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul_left _ low)
    · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      exact (Nat.mul_lt_mul_of_pos_left high pB).trans_eq (by ring)
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (B*2+1)) (t:=range (B*2)) (f:=c) (by simp) (fun n _ => mem_range.mpr (bound n).2)
  have ratio (u v : ℕ) (same : c u = c v) :
      B*(2^L v*3^u) ≤ (B+1)*(2^L u*3^v) := by
    have a : B*3^u < (c v+1)*2^L u := by
      rw [← same]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    have b : c v * 2^L v ≤ B*3^v := Nat.div_mul_le_self _ _
    have d : 2^L v ≤ 3^v := Nat.pow_log_le_self _ (by positivity)
    calc
      _ = 2^L v*(B*3^u) := by ring
      _ ≤ 2^L v*((c v+1)*2^L u) := Nat.mul_le_mul_left _ a.le
      _ = 2^L u * (c v * 2^L v + 2^L v) := by ring
      _ ≤ 2^L u * (B*3^v + 3^v) := Nat.mul_le_mul_left _ (Nat.add_le_add b d)
      _ = _ := by ring
  rcases lt_or_gt_of_ne (show 2^L j*3^i ≠ 2^L i*3^j from fun e => ne (distinguish e)) with h|h
  · exact ⟨_,_,⟨L i,j,rfl⟩,⟨L j,i,rfl⟩,by positivity,h,ratio j i eq.symm⟩
  · exact ⟨_,_,⟨L j,i,rfl⟩,⟨L i,j,rfl⟩,by positivity,h,ratio i j eq⟩

end WindowCover

namespace WindowCover
open Finset Filter Function
open AlternatingSieve (T)
open scoped Classical

variable (b : ℕ → Prop)
def Stable := (∀ n, b (2*n) ↔ b n) ∧ (∀ n, b (2*n+1) ↔ b (3*n+2))

noncomputable def bit (n : ℕ) : ℝ := if b n then 1 else 0
noncomputable def mass (N : ℕ) := ∑ n ∈ range N, bit b n
noncomputable def edge (n : ℕ) := |bit b (n+1)-bit b n|
noncomputable def err (N : ℕ) := ∑ n ∈ range N, edge b n

lemma mass_count (N : ℕ) : mass b N = (#((range N).filter b) : ℝ) := by
  unfold mass bit
  rw [sum_boole]

lemma mass_mono : Monotone (mass b) := by
  intro x y le
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun i _ _ => by unfold bit; split <;> norm_num)

lemma edge_pos (n : ℕ) : 0 ≤ edge b n := abs_nonneg _
lemma err_pos (n : ℕ) : 0 ≤ err b n := sum_nonneg fun i _ => edge_pos b i
lemma err_mono : Monotone (err b) := by
  intro x y le
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun i _ _ => edge_pos b i)

lemma double (hb : Stable b) (N : ℕ) : |mass b (2*N) - 2*mass b N| ≤ err b (2*N) := by
  induction N with
  | zero => simp [mass,err]
  | succ N ih =>
    have e : bit b (2*N) = bit b N := by simp [bit,hb.1]
    have a : |bit b (2*N+1)-bit b N| ≤ edge b (2*N) := by rw [edge,e]
    rw [Nat.mul_succ]
    unfold mass err
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,e]
    unfold mass err at ih
    obtain ⟨l,r⟩ := abs_le.mp ih
    obtain ⟨u,v⟩ := abs_le.mp a
    have := edge_pos b (2*N+1)
    rw [abs_le]
    constructor <;> linarith

lemma triple (hb : Stable b) (N : ℕ) :
    |mass b (3*N) - 3*mass b N| ≤ 2*err b (3*N)+3*err b (2*N) := by
  induction N with
  | zero => simp [mass,err]
  | succ N ih =>
    have e : bit b (2*N) = bit b N := by simp [bit,hb.1]
    have f : bit b (2*N+1) = bit b (3*N+2) := by simp [bit,hb.2]
    have a : |bit b (3*N+2)-bit b N| ≤ edge b (2*N) := by rw [edge,f,e]
    have c := abs_le.mp (le_refl (edge b (3*N)))
    have d := abs_le.mp (le_refl (edge b (3*N+1)))
    rw [Nat.mul_succ,Nat.mul_succ]
    unfold mass err at ih ⊢
    simp only [show ∀ x : ℕ, x+3=x+2+1 from fun _ => rfl,
      show ∀ x : ℕ, x+2=x+1+1 from fun _ => rfl,sum_range_succ]
    obtain ⟨l,r⟩ := abs_le.mp ih
    obtain ⟨u,v⟩ := abs_le.mp a
    have := edge_pos b (2*N+1)
    have h := edge_pos b (3*N+2)
    have h' := edge_pos b (3*N)
    rw [abs_le]
    constructor <;> linarith

def Scales (r : ℕ) := ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ → Prop, Stable b → ∀ N,
  |mass b (r*N) - (r:ℝ)*mass b N| ≤ K * err b (r*N)

lemma two_scale : Scales 2 := by
  refine ⟨1,by norm_num,?_⟩
  intro b hb N
  simpa using double b hb N

lemma three_scale : Scales 3 := by
  refine ⟨5,by norm_num,?_⟩
  intro b hb N
  push_cast
  exact (triple b hb N).trans (by linarith only [err_mono b (show 2*N≤3*N by omega)])

lemma scale_mul {u v : ℕ} (p : 0 < u) (hu : Scales u) (hv : Scales v) : Scales (u*v) := by
  obtain ⟨a,pa,ha⟩ := hu
  obtain ⟨c,pc,hc⟩ := hv
  refine ⟨a+u*c,by positivity,?_⟩
  intro t ht N
  rw [Nat.mul_assoc,Nat.cast_mul]
  have first := ha t ht (v*N)
  have last := hc t ht N
  have cmp := err_mono t (Nat.le_mul_of_pos_left (v*N) p)
  calc
    _ = |(mass t (u*(v*N)) - u*mass t (v*N)) + u*(mass t (v*N)-v*mass t N)| := by
      congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u),add_mul,mul_assoc (u:ℝ)]
      exact add_le_add first (mul_le_mul_of_nonneg_left
        (last.trans (mul_le_mul_of_nonneg_left cmp pc.le)) (Nat.cast_nonneg _))

lemma scale_pow {u : ℕ} (p : 0 < u) (hu : Scales u) (k : ℕ) : Scales (u^k) := by
  induction k with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro b _ N
    simpa using err_pos b N
  | succ k ih => rw [pow_succ']; exact scale_mul p hu ih

lemma smooth_scale {r : ℕ} (hr : Smooth r) : Scales r := by
  obtain ⟨i,j,rfl⟩ := hr
  exact scale_mul (by positivity) (scale_pow (by decide) two_scale i)
    (scale_pow (by decide) three_scale j)

end WindowCover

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
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

def pick (s : ℝ) (i : ℕ) := ⌊s*i⌋₊

lemma pick_le {s : ℝ} (p : 0 ≤ s) (i : ℕ) : (pick s i : ℝ) ≤ s*i :=
  Nat.floor_le (by positivity)

lemma pick_lt (s : ℝ) (i : ℕ) : s*i < (pick s i : ℝ)+1 :=
  Nat.lt_floor_add_one _

lemma fibre {s : ℝ} (p : 0 < s) (u : s ≤ 1) (N j : ℕ) :
    s * (#((range N).filter fun i => pick s i = j) : ℝ) ≤ 2 := by
  let A := (range N).filter fun i => pick s i = j
  change s * (#A : ℝ) ≤ 2
  by_cases a : A.Nonempty
  · let x := A.min' a
    let y := A.max' a
    have xin : x ∈ A := min'_mem _ _
    have yin : y ∈ A := max'_mem _ _
    have c := card_le_card (show A ⊆ Ico x (y+1) from fun i h =>
      mem_Ico.mpr ⟨min'_le _ _ h, Nat.lt_succ_of_le (le_max' _ _ h)⟩)
    rw [Nat.card_Ico] at c
    have xy : x ≤ y := min'_le _ _ yin
    have cn : (#A:ℝ) + x ≤ (y:ℝ)+1 := by exact_mod_cast (show #A+x ≤ y+1 by omega)
    have l := pick_le p.le x
    have r := pick_lt s y
    rw [(mem_filter.mp xin).2] at l
    rw [(mem_filter.mp yin).2] at r
    linarith [mul_le_mul_of_nonneg_left cn p.le]
  · rw [not_nonempty_iff_eq_empty.mp a,card_empty]
    norm_num

theorem samples {s : ℝ} (p : 0 < s) (u : s ≤ 1) (N : ℕ)
    (f : ℕ → ℝ) (pos : ∀ i, 0 ≤ f i) :
    s * (∑ i ∈ range N, f (pick s i)) ≤ 2 * ∑ j ∈ range (pick s N + 1), f j := by
  have maps : ∀ i ∈ range N, pick s i ∈ range (pick s N + 1) := by
    intro i hi
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_range.mp hi).le) p.le)
  rw [← sum_fiberwise_of_maps_to maps (fun i => f (pick s i)),mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [sum_congr rfl (g:=fun _ => f j) (fun i h => congrArg f (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fibre p u N j) (pos j)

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

theorem sampled_period {Q : ℕ} (p : 0 < Q) (f : ℕ → ℝ) (pos : ∀ i, 0 ≤ f i)
    (period : ∀ i, f (Q+i) = f i) {C : ℝ} (c : 0 ≤ C)
    (bound : ∑ i ∈ range Q, f i ≤ Q*C) {s : ℝ} (ps : 0 < s) (u : s ≤ 1)
    {N : ℕ} (big : (Q:ℝ) ≤ s*N) :
    ∑ i ∈ range N, f (pick s i) ≤ 6*N*C := by
  apply le_of_mul_le_mul_left _ ps
  apply (samples ps u N f pos).trans
  apply (mul_le_mul_of_nonneg_left (blocks p f pos period c bound (pick s N+1))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  have h : (pick s N : ℝ)+1+Q ≤ 3*(s*N) := by
    linarith [pick_le ps.le N, show (1:ℝ) ≤ Q by exact_mod_cast p]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h c]

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

def Law (d : ℕ → ℕ → ℝ) :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ x y, d x y ≤ 1) ∧
  (∀ x y, d (T x) y = d x y)

variable {d : ℕ → ℕ → ℝ}

lemma Law.pos (h : Law d) : ∀ x y, 0 ≤ d x y := h.1
lemma Law.refl (h : Law d) : ∀ x, d x x = 0 := h.2.1
lemma Law.symm (h : Law d) : ∀ x y, d x y = d y x := h.2.2.1
lemma Law.tri (h : Law d) : ∀ x y z, d x z ≤ d x y + d y z := h.2.2.2.1
lemma Law.one (h : Law d) : ∀ x y, d x y ≤ 1 := h.2.2.2.2.1
lemma Law.step (h : Law d) : ∀ x y, d (T x) y = d x y := h.2.2.2.2.2

lemma Law.orbit (h : Law d) (k n y : ℕ) : d (T^[k] n) y = d n y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',h.step,ih]

def edge (d : ℕ → ℕ → ℝ) (i : ℕ) := d i (i+1)
def edges (d : ℕ → ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, edge d i
def toll (d : ℕ → ℕ → ℝ) (W x : ℕ) := ∑ i ∈ Ico (x-2) (x+W), edge d i

lemma toll_pos (h : Law d) (W x : ℕ) : 0 ≤ toll d W x := sum_nonneg fun _ _ => h.pos _ _

lemma path (h : Law d) {x y : ℕ} (le : x ≤ y) : d x y ≤ ∑ i ∈ Ico x y, edge d i := by
  induction y, le using Nat.le_induction with
  | base => simp [h.refl]
  | succ y le ih =>
    rw [sum_Ico_succ_top le]
    exact (h.tri x y (y+1)).trans (add_le_add ih le_rfl)

lemma crossing (h : Law d) {x y z W : ℕ}
    (xl : z ≤ x+2) (xr : x ≤ z+W) (yl : z ≤ y+2) (yr : y ≤ z+W) :
    d x y ≤ toll d W z := by
  rcases le_total x y with a|a
  · exact (path h a).trans (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (by omega) yr) (fun _ _ _ => h.pos _ _))
  · rw [h.symm]
    exact (path h a).trans (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (by omega) xr) (fun _ _ _ => h.pos _ _))

lemma sum_toll (h : Law d) (W N : ℕ) :
    (∑ x ∈ range N, toll d W x) ≤ ((W:ℝ)+2) * edges d (N+W) := by
  let f (x i : ℕ) := if i ∈ Ico (x-2) (x+W) then edge d i else 0
  have grow (x : ℕ) (hx : x ∈ range N) :
      toll d W x = ∑ i ∈ range (N+W), f x i := by
    unfold f toll
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    have := mem_range.mp hx
    omega
  rw [sum_congr rfl grow, sum_comm,edges,mul_sum]
  apply sum_le_sum
  intro i hi
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (h.pos _ _)
  have ss : ((range N).filter fun x => i ∈ Ico (x-2) (x+W)) ⊆ Ico (i+1-W) (i+3) := by
    intro x hx
    have := mem_Ico.mp (mem_filter.mp hx).2
    exact mem_Ico.mpr (by omega)
  have c := card_le_card ss
  rw [Nat.card_Ico] at c
  apply Nat.cast_le.mpr (show _ ≤ W+2 by omega) |>.trans
  push_cast
  exact le_rfl

lemma sample_toll (h : Law d) {s : ℝ} (p : 0 < s) (u : s ≤ 1)
    {N W A : ℕ} (big : (W:ℝ)+1 ≤ s*N) (base : (A:ℝ) ≤ s*N)
    {r : ℝ} (rate : ∀ X : ℕ, A ≤ X → r * edges d X ≤ X) (pr : 0 ≤ r) :
    r * (∑ i ∈ range N, toll d W (pick s i)) ≤ 4*((W:ℝ)+2)*N := by
  have a : A ≤ pick s N := Nat.le_floor base
  have b := rate (pick s N+1+W) (by omega)
  have top : ((pick s N+1+W:ℕ):ℝ) ≤ 2*(s*N) := by
    push_cast
    linarith [pick_le p.le N]
  have v := samples p u N (toll d W) (toll_pos h W)
  have w := sum_toll h W (pick s N+1)
  apply le_of_mul_le_mul_left _ p
  calc
    _ = r * (s * ∑ i ∈ range N, toll d W (pick s i)) := by ring
    _ ≤ r * (2 * (((W:ℝ)+2)*edges d (pick s N+1+W))) := by
      exact mul_le_mul_of_nonneg_left (v.trans (by gcongr)) pr
    _ = 2*((W:ℝ)+2)*(r*edges d (pick s N+1+W)) := by ring
    _ ≤ 2*((W:ℝ)+2)*(2*(s*N)) := mul_le_mul_of_nonneg_left (b.trans top) (by positivity)
    _ = _ := by ring

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ → ℝ}

def factor (h j : ℕ) : ℝ := 3^j/2^h

lemma factor_pos (h j : ℕ) : 0 < factor h j := by unfold factor; positivity

lemma factor_succ (h j : ℕ) : factor h (j+1) = 3*factor h j := by
  rw [factor,factor,pow_succ]
  ring

lemma triple (law : Law d) (W : ℕ) (pw : 2 ≤ W) {s : ℝ} (p : 0 ≤ s) (i : ℕ) :
    d (pick s i) (pick (3*s) i) ≤
    toll d W (pick (2*s) i) + toll d W (pick (3*s) i) := by
  let z := pick s i
  have inv : d z (pick (3*s) i) = d (2*z) (pick (3*s) i) := by
    rw [← law.step (2*z),show T (2*z) = z by unfold T; split <;> omega]
  rw [inv]
  apply (law.tri _ (2*z+1) _).trans
  have two : 2*z ≤ pick (2*s) i ∧ pick (2*s) i ≤ 2*z+1 := by
    have a := pick_le p i
    have b := pick_lt s i
    have c := pick_le (show 0 ≤ 2*s by positivity) i
    have e := pick_lt (2*s) i
    have f : (pick (2*s) i : ℝ) < 2*(z:ℝ)+2 := by unfold z; linarith
    have g : (2:ℝ)*z < (pick (2*s) i:ℝ)+1 := by unfold z; linarith
    have f' : pick (2*s) i < 2*z+2 := by exact_mod_cast f
    have g' : 2*z < pick (2*s) i+1 := by exact_mod_cast g
    omega
  have three : 3*z ≤ pick (3*s) i ∧ pick (3*s) i ≤ 3*z+2 := by
    have a := pick_le p i
    have b := pick_lt s i
    have c := pick_le (show 0 ≤ 3*s by positivity) i
    have e := pick_lt (3*s) i
    have f : (pick (3*s) i : ℝ) < 3*(z:ℝ)+3 := by unfold z; linarith
    have g : (3:ℝ)*z < (pick (3*s) i:ℝ)+1 := by unfold z; linarith
    have f' : pick (3*s) i < 3*z+3 := by exact_mod_cast f
    have g' : 3*z < pick (3*s) i+1 := by exact_mod_cast g
    omega
  apply add_le_add
  · apply crossing law <;> omega
  · rw [← law.step (2*z+1),show T (2*z+1)=3*z+2 by unfold T; split <;> omega]
    apply crossing law <;> omega

def charge (d : ℕ → ℕ → ℝ) (W : ℕ) (s : ℝ) (i : ℕ) :=
  toll d W (pick s i) + (toll d W (pick (2*s) i) + toll d W (pick (3*s) i))

lemma charge_pos (law : Law d) (W : ℕ) (s : ℝ) (i : ℕ) : 0 ≤ charge d W s i :=
  add_nonneg (toll_pos law _ _) (add_nonneg (toll_pos law _ _) (toll_pos law _ _))

lemma end_cost (law : Law d) (W h i : ℕ) {s : ℝ} (p : 0 < s) {j : ℕ}
    (jval : count h (pick s i) = j) (small : factor h j ≤ 1)
    (low : residue h (pick s i)+1 ≤ W) :
    d (pick s i) (pick (factor h j * s) i) ≤ charge d W (factor h j * s) i := by
  rw [← law.orbit h]
  apply le_add_of_le_of_nonneg _ (add_nonneg (toll_pos law _ _) (toll_pos law _ _))
  have a := pick_le p.le i
  have b := pick_lt s i
  have pos := factor_pos h j
  have e := pick_le (mul_pos pos p).le i
  have f := pick_lt (factor h j*s) i
  have v := residue_nonneg h (pick s i)
  unfold residue slope at v low
  rw [jval] at v low
  change 0 ≤ (T^[h] (pick s i) : ℝ) - factor h j * pick s i at v
  change (T^[h] (pick s i) : ℝ) - factor h j * pick s i + 1 ≤ W at low
  apply crossing law
  · have c : (pick (factor h j*s) i : ℝ) ≤ (T^[h] (pick s i) : ℝ) + 2 := by
      linarith [mul_lt_mul_of_pos_left b pos]
    exact_mod_cast c
  · have c : (T^[h] (pick s i) : ℝ) ≤ (pick (factor h j*s) i : ℝ) + W := by
      linarith [mul_le_mul_of_nonneg_left a pos.le]
    exact_mod_cast c
  · omega
  · omega

lemma chain (law : Law d) {x y : ℕ} (a : x ≤ y) {f : ℕ → ℕ} {e : ℕ → ℝ}
    (link : ∀ j, d (f j) (f (j+1)) ≤ e j) :
    d (f x) (f y) ≤ ∑ j ∈ Ico x y, e j := by
  induction y, a using Nat.le_induction with
  | base => simp [law.refl]
  | succ y le ih =>
    rw [sum_Ico_succ_top le]
    exact (law.tri _ _ _).trans (add_le_add ih (link y))

theorem ladder (law : Law d) {W : ℕ} (pw : 2 ≤ W) (h k i : ℕ)
    {s : ℝ} (p : 0 < s) {l r : ℕ} (mid : k ∈ Icc l r)
    (inside : count h (pick s i) ∈ Icc l r)
    (small : ∀ j ∈ Icc l r, factor h j ≤ 1)
    (low : residue h (pick s i)+1 ≤ W) :
    d (pick s i) (pick (factor h k * s) i) ≤
      2 * ∑ j ∈ Icc l r, charge d W (factor h j * s) i := by
  let j := count h (pick s i)
  let f := fun u => pick (factor h u*s) i
  let e := fun u => charge d W (factor h u*s) i
  have link (u : ℕ) : d (f u) (f (u+1)) ≤ e u := by
    unfold f e
    rw [factor_succ,mul_assoc]
    exact le_add_of_nonneg_of_le (toll_pos law _ _)
      (triple law W pw (mul_pos (factor_pos h u) p).le i)
  have incl (a b : ℕ) (ma : a ∈ Icc l r) (mb : b ∈ Icc l r) (le : a ≤ b) :
      d (f a) (f b) ≤ ∑ u ∈ Icc l r, e u := by
    apply (chain law le link).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => charge_pos law _ _ _)
    intro w hw
    exact mem_Icc.mpr ⟨(mem_Icc.mp ma).1.trans (mem_Ico.mp hw).1,
      (mem_Ico.mp hw).2.le.trans (mem_Icc.mp mb).2⟩
  rw [two_mul]
  apply (law.tri _ (f j) _).trans
  apply add_le_add
  · exact (end_cost law W h i p rfl (small j inside) low).trans
      (single_le_sum (f:=e) (fun u _ => charge_pos law _ _ _) inside)
  · change d (f j) (f k) ≤ _
    rcases le_total j k with a|a
    · exact incl j k inside mid a
    · rw [law.symm]
      exact incl k j mid inside a

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

def band (t J : ℕ) := Icc (t^2-t*J) (t^2+t*J)

lemma factors {t J : ℕ} (p : 0 < J) (large : 8*J ≤ t) {j : ℕ} (m : j ∈ band t J) :
    3*factor (2*t^2) j ≤ 1 := by
  have v := (mem_Icc.mp m).2
  have c : t*(8*J) ≤ t*t := Nat.mul_le_mul_left _ large
  have q : 1 ≤ t*J := Nat.mul_pos (by omega) p
  have le : 4*(j+1) ≤ 5*t^2 := by nlinarith
  have u : (3:ℝ)^(j+1) ≤ 2^(2*t^2) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
    calc
      _ = (3:ℝ)^(4*(j+1)) := by rw [← pow_mul,Nat.mul_comm (j+1)]
      _ ≤ 3^(5*t^2) := pow_le_pow_right₀ (by norm_num) le
      _ = (3^5:ℝ)^(t^2) := by rw [pow_mul]
      _ ≤ (2^8:ℝ)^(t^2) := by gcongr; norm_num
      _ = ((2:ℝ)^(2*t^2))^4 := by rw [← pow_mul,← pow_mul]; ring_nf
  rw [factor,← mul_div_assoc,← pow_succ']
  exact (div_le_one (by positivity)).mpr u

lemma lower {s : ℝ} {N t : ℕ} (large : (2:ℝ)^(2*t^2) * 2^(2*t^2) ≤ s*N) (j : ℕ) :
    (2:ℝ)^(2*t^2) ≤ factor (2*t^2) j * s * N := by
  rw [factor,mul_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have a : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  exact large.trans (le_mul_of_one_le_left (le_trans (by positivity) large) a)

variable {d : ℕ → ℕ → ℝ}

theorem pointwise (law : Law d) {s : ℝ} (p : 0 < s) {t J : ℕ}
    (pj : 0 < J) (large : 8*J ≤ t) (i : ℕ) :
    (J:ℝ)^2 * d (pick s i) (pick (factor (2*t^2) (t^2) * s) i) ≤
    √(residue (2*t^2) (pick s i)) + excess (2*t^2) (pick s i)^2 / (t:ℝ)^2 +
    (J:ℝ)^2 * (2 * ∑ j ∈ band t J, charge d (J^4+1) (factor (2*t^2) j * s) i) := by
  have pt : 0 < t := by omega
  have add : 0 ≤ (J:ℝ)^2 * (2 * ∑ j ∈ band t J,
      charge d (J^4+1) (factor (2*t^2) j*s) i) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => charge_pos law _ _ _))
  have cap := mul_le_mul_of_nonneg_left (law.one (pick s i)
    (pick (factor (2*t^2) (t^2)*s) i)) (sq_nonneg (J:ℝ))
  rw [mul_one] at cap
  by_cases low : residue (2*t^2) (pick s i)+1 ≤ ((J^4+1:ℕ):ℝ)
  · by_cases inside : count (2*t^2) (pick s i) ∈ band t J
    · have hJ : 0 < J^4 := by positivity
      have m : t^2 ∈ band t J := mem_Icc.mpr ⟨by omega,by omega⟩
      have u (j : ℕ) (h : j ∈ band t J) : factor (2*t^2) j ≤ 1 := by
        linarith [factors pj large h]
      apply le_add_of_nonneg_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (ladder law (by omega) _ _ _ p m inside u low) (by positivity)
    · apply cap.trans
      apply le_add_of_le_of_nonneg _ add
      apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      simp only [band,mem_Icc] at inside
      set u := count (2*t^2) (pick s i)
      have a : u+t*J < t^2 ∨ t^2+t*J < u := by omega
      have b : (u:ℝ)+t*J < (t:ℝ)^2 ∨ (t:ℝ)^2+t*J < u := by exact_mod_cast a
      unfold excess
      push_cast
      change (J:ℝ)^2 * t^2 ≤ (2*(u:ℝ)-2*t^2)^2
      rw [← mul_pow]
      rcases b with b|b
      · rw [← neg_sq (2*(u:ℝ)-2*t^2)]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ (t:ℝ)*J by positivity]) _
      · exact pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ (t:ℝ)*J by positivity]) _
  · apply cap.trans
    apply le_add_of_le_of_nonneg _ add
    apply le_add_of_le_of_nonneg _ (by positivity)
    push_cast at low
    have ll : ((J:ℝ)^2)^2 ≤ residue (2*t^2) (pick s i) := by linarith
    exact (Real.le_sqrt_of_sq_le ll)

lemma time_terms {s : ℝ} (p : 0 < s) (u : s ≤ 1) {N t : ℕ} (pt : 0 < t)
    (big : (2:ℝ)^(2*t^2) ≤ s*N) :
    (∑ i ∈ range N, (√(residue (2*t^2) (pick s i)) +
      excess (2*t^2) (pick s i)^2/(t:ℝ)^2)) ≤ 132*N := by
  let h := 2*t^2
  have large : ((2^h:ℕ):ℝ) ≤ s*N := by push_cast; exact big
  have a := sampled_period (show 0 < (2:ℕ)^h by positivity)
    (fun x => √(residue h x)) (by intro; positivity)
    (fun i => by simpa [add_comm] using congrArg Real.sqrt (translate h i 1).1)
    (C:=20) (by norm_num) (by push_cast; linarith [(moments h).1]) p u large
  have b := sampled_period (show 0 < (2:ℕ)^h by positivity)
    (fun x => excess h x ^ 2) (by intro; positivity)
    (fun i => by simpa [add_comm] using congrArg (fun z : ℝ => z^2) (translate h i 1).2)
    (C:=h) (by positivity) (by push_cast; linarith [(moments h).2]) p u large
  rw [sum_add_distrib,← sum_div]
  have v : (∑ i ∈ range N, excess h (pick s i)^2)/(t:ℝ)^2 ≤ 12*N := by
    rw [div_le_iff₀ (by positivity)]
    exact b.trans (by dsimp [h]; push_cast; exact le_of_eq (by ring))
  change (∑ i ∈ range N, √(residue h (pick s i))) + _ ≤ _
  linarith

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ → ℝ}

lemma price (law : Law d) {s : ℝ} (p : 0 < s) (u : 3*s ≤ 1) {N J A : ℕ}
    (pj : 0 < J) (enough : J^4+1+1 ≤ A) (base : (A:ℝ) ≤ s*N)
    {r : ℝ} (rate : ∀ X : ℕ, A ≤ X → r * edges d X ≤ X) (pr : 0 ≤ r) :
    r * (∑ i ∈ range N, charge d (J^4+1) s i) ≤ 48*(J:ℝ)^4*N := by
  let W := J^4+1
  have large : (W:ℝ)+1 ≤ s*N := by
    exact le_trans (by exact_mod_cast enough : (W:ℝ)+1 ≤ A) base
  have a := sample_toll law p (by linarith) large base rate pr
  have b := sample_toll law (show 0 < 2*s by positivity) (by linarith)
    (W:=W) (N:=N) (by linarith) (by linarith : (A:ℝ) ≤ 2*s*N) rate pr
  have c := sample_toll law (show 0 < 3*s by positivity) u
    (W:=W) (N:=N) (by linarith) (by linarith : (A:ℝ) ≤ 3*s*N) rate pr
  simp only [charge,sum_add_distrib]
  have z : (1:ℝ) ≤ J^4 := one_le_pow₀ (by exact_mod_cast pj)
  have w : (W:ℝ)+2 ≤ 4*(J:ℝ)^4 := by unfold W; push_cast; linarith
  linarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) N)]

lemma enough {t J : ℕ} (p : 0 < J) (large : 8*J ≤ t) :
    J^4+1+1 ≤ (2:ℕ)^(2*t^2) := by
  have v : J^4 ≤ (2^J)^4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have f : 4*J+1 ≤ 2*t^2 := by nlinarith
  have c : 2 ≤ (2:ℕ)^(4*J) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 4*J by omega)
  rw [← pow_mul,Nat.mul_comm J] at v
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) f)
  rw [pow_succ (2:ℕ) (4*J)]
  omega

lemma sum_charge (law : Law d) {s : ℝ} (p : 0 < s) (u : s ≤ 1) {N t J : ℕ}
    (pj : 0 < J) (large : 8*J ≤ t)
    (big : (2:ℝ)^(2*t^2) * 2^(2*t^2) ≤ s*N)
    (rate : ∀ X : ℕ, 2^(2*t^2) ≤ X → t*(J:ℝ)^7 * edges d X ≤ X) :
    (J:ℝ)^2 * (2 * ∑ i ∈ range N, ∑ j ∈ band t J,
      charge d (J^4+1) (factor (2*t^2) j * s) i) ≤ 288*N := by
  have pt : 0 < t := by omega
  let r := t*(J:ℝ)^7
  have pr : 0 < r := by unfold r; positivity
  have a (j : ℕ) (mj : j ∈ band t J) :
      r * (∑ i ∈ range N, charge d (J^4+1) (factor (2*t^2) j * s) i) ≤ 48*(J:ℝ)^4*N := by
    have q := factor_pos (2*t^2) j
    apply price law (mul_pos q p) _ pj (enough pj large) _ rate pr.le
    · rw [← mul_assoc]
      exact (mul_le_of_le_one_left p.le (factors pj large mj)).trans u
    · push_cast
      exact lower big j
  have size : (#(band t J):ℝ) ≤ 3*t*(J:ℝ) := by
    have pos : 1 ≤ t*J := Nat.mul_pos pt pj
    have v : #(band t J) ≤ 3*t*J := by
      rw [band,Nat.card_Icc]
      rw [Nat.mul_assoc]
      omega
    exact_mod_cast v
  rw [sum_comm]
  have v := sum_le_sum a
  rw [← mul_sum,sum_const,nsmul_eq_mul] at v
  have b := v.trans (mul_le_mul_of_nonneg_right size (by positivity))
  apply le_of_mul_le_mul_left _ pr
  apply le_trans (b:= (J:ℝ)^2 * (2 * (3*t*(J:ℝ)*(48*(J:ℝ)^4*N))))
  · rw [show ∀ x : ℝ, r * ((J:ℝ)^2 * (2*x)) = J^2*(2*(r*x)) by intro; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num)) (by positivity)
  · unfold r
    exact le_of_eq (by ring)

def dist (d : ℕ → ℕ → ℝ) (N : ℕ) (s u : ℝ) :=
  ∑ i ∈ range N, d (pick s i) (pick u i)

theorem block (law : Law d) {s : ℝ} (p : 0 < s) (u : s ≤ 1) {N t J : ℕ}
    (pj : 0 < J) (large : 8*J ≤ t)
    (big : (2:ℝ)^(2*t^2) * 2^(2*t^2) ≤ s*N)
    (rate : ∀ X : ℕ, 2^(2*t^2) ≤ X → t*(J:ℝ)^7 * edges d X ≤ X) :
    (J:ℝ)^2 * dist d N s ((3/4:ℝ)^(t^2)*s) ≤ 420*N := by
  have pt : 0 < t := by omega
  have sz : (2:ℝ)^(2*t^2) ≤ s*N :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) big
  have a := time_terms p u pt sz
  have b := sum_charge law p u pj large big rate
  have c := sum_le_sum (s:=range N) fun i _ => pointwise law p pj large i
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at c
  have eq : factor (2*t^2) (t^2) = (3/4:ℝ)^(t^2) := by
    rw [factor,pow_mul,div_pow]; norm_num
  rw [eq] at c
  exact c.trans (by linarith)

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

def span (j : ℕ) := (2^j)^2

lemma span_pos (j : ℕ) : 0 < span j := by unfold span; positivity
lemma span_succ (j : ℕ) : span (j+1) = 4*span j := by unfold span; rw [pow_succ]; ring

lemma span_dvd {j a : ℕ} (le : a ≤ j) : span a ∣ span j := by
  unfold span
  exact pow_dvd_pow_of_dvd (pow_dvd_pow 2 le) _

lemma depth {j : ℕ} (big : 8 ≤ j) : 8*(j+1) ≤ 2^j := by
  induction j, big using Nat.le_induction with
  | base => decide
  | succ j h ih => rw [pow_succ]; omega

def rateAt (d : ℕ → ℕ → ℝ) (j : ℕ) := ∀ X : ℕ, 2^(2*span j) ≤ X →
  (2^j:ℝ) * ((j:ℝ)+1)^7 * edges d X ≤ X

def mag (k : ℕ) := (4/3:ℝ)^k
def scale (y : ℝ) (k : ℕ) := mag k / y

lemma mag_one (k : ℕ) : 1 ≤ mag k := one_le_pow₀ (by norm_num)
lemma mag_mono : Monotone mag := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

lemma mag_large {k j : ℕ} (big : 12*span j ≤ k) :
    (2:ℝ)^(2*span j) * 2^(2*span j) ≤ mag k := by
  calc
    _ = (2:ℝ)^(4*span j) := by rw [← pow_add]; ring_nf
    _ ≤ ((4/3:ℝ)^3)^(4*span j) := by gcongr; norm_num
    _ = mag (12*span j) := by unfold mag; rw [← pow_mul]; ring_nf
    _ ≤ _ := mag_mono big

lemma scale_mul (y : ℝ) (k m : ℕ) :
    (3/4:ℝ)^m * scale y (k+m) = scale y k := by
  unfold scale mag
  rw [pow_add,mul_comm ((4/3:ℝ)^k),← mul_div_assoc,← mul_assoc,← mul_pow]
  norm_num

variable {d : ℕ → ℕ → ℝ}

lemma tri_dist (law : Law d) (N : ℕ) (s u v : ℝ) :
    dist d N s v ≤ dist d N s u + dist d N u v := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => law.tri _ _ _

lemma jump (law : Law d) {j : ℕ} (big : 8 ≤ j) (rate : rateAt d j)
    {y : ℝ} (py : 0 < y) {N k : ℕ} (up : mag (k+span j) ≤ y)
    (base : (2:ℝ)^(2*span j)*2^(2*span j) ≤ scale y (k+span j)*N) :
    dist d N (scale y (k+span j)) (scale y k) ≤ 420*N / ((j:ℝ)+1)^2 := by
  have ps : 0 < scale y (k+span j) := div_pos (by linarith [mag_one (k+span j)]) py
  have u : scale y (k+span j) ≤ 1 := (div_le_one py).mpr up
  have r : ∀ X : ℕ, 2^(2*(2^j)^2) ≤ X → ((2^j:ℕ):ℝ)*((j+1:ℕ):ℝ)^7 * edges d X ≤ X := by
    push_cast
    exact rate
  have a := block law ps u (Nat.succ_pos j) (depth big) base r
  change ((j+1:ℕ):ℝ)^2 * dist d N _ ((3/4:ℝ)^(span j)*scale y (k+span j)) ≤ _ at a
  rw [scale_mul] at a
  push_cast at a
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact a

lemma budget {j : ℕ} (pj : 0 < j) (N : ℕ) :
    (64:ℝ) * (420*N / ((j:ℝ)+1)^2) ≤
      26880*N*(1/(j:ℝ) - 1/(j+1:ℝ)) := by
  field_simp
  nlinarith

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ → ℝ} {a M : ℕ} {y : ℝ}

lemma extend (law : Law d) (py : 0 < y)
    (pm : 0 < M) (base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M)
    {j : ℕ} (le : a ≤ j) (big : 8 ≤ j) (rate : rateAt d j)
    {N : ℕ} (size : (N:ℝ) = y*M) {B : ℕ} (place : j = a ∨ 12*span j ≤ B)
    {C : ℝ} (low : ∀ k ≤ B, span a ∣ k → mag k ≤ y →
      dist d N (scale y k) (scale y 0) ≤ C)
    (r : ℕ) {k : ℕ} (hk : k ≤ B + r*span j) (dvd : span a ∣ k) (up : mag k ≤ y) :
    dist d N (scale y k) (scale y 0) ≤ C + r*(420*N / ((j:ℝ)+1)^2) := by
  induction r generalizing k with
  | zero =>
    simp only [zero_mul,add_zero] at hk
    simpa using low k hk dvd up
  | succ r ih =>
    by_cases h : k ≤ B
    · exact (low k h dvd up).trans (le_add_of_nonneg_right (by positivity))
    have step : span j ≤ k := by
      rcases place with eq|e
      · rw [eq]
        exact Nat.le_of_dvd (by omega) dvd
      · omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' step
    have le' : l ≤ B + r*span j := by rw [Nat.succ_mul] at hk; omega
    have dl := (Nat.dvd_add_iff_left (span_dvd le)).mpr dvd
    have v := ih le' dl ((mag_mono (Nat.le_add_right _ _)).trans up)
    have bound : (2:ℝ)^(2*span j)*2^(2*span j) ≤ scale y (l+span j)*N := by
      rw [size,scale,← mul_assoc,div_mul_cancel₀ _ py.ne']
      rcases place with eq|e
      · rw [eq]
        exact base.trans (le_mul_of_one_le_left (by positivity) (mag_one _))
      · exact (mag_large (e.trans (le_of_not_ge h))).trans
          (le_mul_of_one_le_right (by linarith [mag_one (l+span j)]) (by exact_mod_cast pm))
    apply (tri_dist law N _ (scale y l) _).trans
    apply (add_le_add (jump law big rate py up bound) v).trans
    push_cast
    exact le_of_eq (by ring)

lemma levels (law : Law d) (py : 0 < y)
    (pm : 0 < M) (base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M)
    (big : 8 ≤ a) (rate : ∀ j, a ≤ j → rateAt d j)
    {N : ℕ} (size : (N:ℝ) = y*M)
    {j : ℕ} (le : a ≤ j) {k : ℕ} (hk : k ≤ 64*span j) (dvd : span a ∣ k) (up : mag k ≤ y) :
    dist d N (scale y k) (scale y 0) ≤ 26880*N*(1/(a:ℝ)-1/((j:ℝ)+1)) := by
  induction j, le using Nat.le_induction generalizing k with
  | base =>
    have zero : ∀ k ≤ 0, span a ∣ k → mag k ≤ y →
        dist d N (scale y k) (scale y 0) ≤ (0:ℝ) := by
      intro k h _ _
      simp [show k = 0 by omega,dist,law.refl]
    have v := extend law py pm base (le_refl a) big (rate a le_rfl) size
      (Or.inl rfl) zero 64 (by simpa using hk : k ≤ 0+64*span a) dvd up
    simpa using v.trans (by simpa using budget (show 0 < a by omega) N :
      (0:ℝ) + (↑(64:ℕ):ℝ)*(420*N / ((a:ℝ)+1)^2) ≤ _)
  | succ j aj ih =>
    have next : 12*span (j+1) ≤ 64*span j := by rw [span_succ]; omega
    have low (l : ℕ) (hl : l ≤ 64*span j) (dv : span a ∣ l) (v : mag l ≤ y) := ih hl dv v
    have b : 8 ≤ j+1 := by omega
    have v := extend law py pm base (by omega : a ≤ j+1) b (rate (j+1) (by omega)) size
      (Or.inr next) low 64 (by omega : k ≤ 64*span j + 64*span (j+1)) dvd up
    have w := budget (show 0 < j+1 by omega) N
    push_cast at v w ⊢
    linarith

theorem compare (law : Law d) (py : 0 < y)
    (pm : 0 < M) (base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M)
    (big : 8 ≤ a) (rate : ∀ j, a ≤ j → rateAt d j)
    {N : ℕ} (size : (N:ℝ) = y*M)
    {k : ℕ} (dvd : span a ∣ k) (up : mag k ≤ y) :
    dist d N (scale y k) (scale y 0) ≤ 26880*N/(a:ℝ) := by
  let j := a+k
  have large : k ≤ 64*span j := by
    have h : j < 2^j := Nat.lt_two_pow_self
    have b : k ≤ j := by unfold j; omega
    unfold span
    nlinarith
  apply (levels law py pm base big rate size (Nat.le_add_right a k) large dvd up).trans
  rw [mul_sub,mul_one_div]
  exact sub_le_self _ (by positivity)

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

def side (a k : ℕ) := ⌊mag k / a⌋₊+1
lemma side_pos (a k : ℕ) : 0 < side a k := Nat.succ_pos _

lemma cover {a : ℕ} (p : 0 < a) (k : ℕ) :
    mag k ≤ ((a * side a k:ℕ):ℝ) ∧ ((a * side a k:ℕ):ℝ) ≤ mag k+a := by
  have pos : 0 < (a:ℝ) := by exact_mod_cast p
  have m : 0 ≤ mag k := by linarith [mag_one k]
  have l := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (mag k / a))
  have r := (le_div_iff₀ pos).mp (Nat.floor_le (show 0 ≤ mag k/a by positivity))
  unfold side
  push_cast
  constructor <;> linarith

variable {d : ℕ → ℕ → ℝ} {a M : ℕ}

lemma rounding (law : Law d) (pm : 0 < M) (pa : 0 < a) (rate : ∀ j, a ≤ j → rateAt d j) :
    ∃ B : ℝ, ∀ k : ℕ, B ≤ mag k →
      (a:ℝ) * (∑ i ∈ range ((a*side a k)*M), d i (pick (scale (a*side a k:ℕ) k) i)) ≤
        ((a * side a k * M : ℕ):ℝ) := by
  let W := a*M
  let j := 4*(W+2)*a+a
  let A : ℕ := 2^(2*span j)
  let r := (2:ℝ)^j * ((j:ℝ)+1)^7
  have pr : 0 < r := by unfold r; positivity
  have g : 4*((W:ℝ)+2)*a ≤ r := by
    have e : 4*(W+2)*a ≤ (2:ℕ)^j := le_trans (Nat.le_add_right _ _) (Nat.lt_two_pow_self.le)
    exact le_trans (by exact_mod_cast e : 4*((W:ℝ)+2)*a ≤ (2:ℝ)^j)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  refine ⟨max ((W:ℝ)+1) A,?_⟩
  intro k hk
  let Y := a * side a k
  let N := Y*M
  let s := scale Y k
  have py : 0 < Y := Nat.mul_pos pa (side_pos _ _)
  have ps : 0 < s := div_pos (by linarith [mag_one k]) (by positivity)
  have us : s ≤ 1 := (div_le_one (by positivity : 0 < (Y:ℝ))).mpr (cover pa k).1
  have sz : s*N = mag k * M := by
    unfold N s scale
    rw [Nat.cast_mul Y M,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have l : mag k ≤ s*N := by
    rw [sz]
    exact le_mul_of_one_le_right (by linarith [mag_one k]) (by exact_mod_cast pm)
  have fit : (N:ℝ) ≤ s*N+W := by
    rw [sz]
    dsimp [N,W]
    rw [Nat.cast_mul Y M,Nat.cast_mul a M]
    have v : (Y:ℝ) ≤ mag k+a := (cover pa k).2
    linarith [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) M)]
  have c := sample_toll law ps us ((le_max_left _ _).trans (hk.trans l))
    ((le_max_right _ _).trans (hk.trans l)) (rate j (by unfold j; omega)) pr.le
  change (a:ℝ) * (∑ i ∈ range N, d i (pick s i)) ≤ N
  have pathsum : (∑ i ∈ range N, d i (pick s i)) ≤ ∑ i ∈ range N, toll d W (pick s i) := by
    apply sum_le_sum
    intro i hi
    have w : (i:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
    have v : (i:ℝ) < (pick s i:ℝ)+W+1 := by
      linarith [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr us),pick_lt s i]
    have b : i < pick s i+W+1 := by exact_mod_cast v
    have f : pick s i ≤ i := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) us)
    apply crossing law <;> omega
  apply le_of_mul_le_mul_left _ pr
  rw [← mul_assoc,mul_comm r,mul_assoc]
  apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left pathsum pr.le).trans c)
    (Nat.cast_nonneg (α:=ℝ) a)).trans
  linarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) N)]

theorem cells (law : Law d) (pm : 0 < M) (big : 8 ≤ a)
    (base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M) (rate : ∀ j, a ≤ j → rateAt d j) :
    ∃ B : ℝ, ∀ k : ℕ, span a ∣ k → B ≤ mag k →
      (a:ℝ) * (∑ i ∈ range ((a*side a k)*M), d i (i/(a*side a k))) ≤
        26881 * ((a * side a k * M : ℕ):ℝ) := by
  obtain ⟨B,h⟩ := rounding law pm (show 0 < a by omega) rate
  refine ⟨B,?_⟩
  intro k dvd hk
  let Y := a * side a k
  let N := Y*M
  let s := scale Y k
  have py : 0 < Y := Nat.mul_pos (by omega) (side_pos _ _)
  have v := compare law (by positivity : 0 < (Y:ℝ)) pm base big rate
    (by rw [Nat.cast_mul] : (↑(Y*M):ℝ) = (Y:ℝ)*M) dvd (cover (by omega) k).1
  have e (i : ℕ) : pick (scale Y 0) i = i/Y := by
    unfold pick scale mag
    rw [pow_zero,div_mul_eq_mul_div,one_mul,Nat.floor_div_eq_div]
  unfold dist at v
  simp_rw [e] at v
  have w := (le_div_iff₀ (by positivity : (0:ℝ)<a)).mp v
  change (a:ℝ) * (∑ i ∈ range N, d i (i/Y)) ≤ 26881*N
  have c := sum_le_sum (s:=range N) fun i _ => law.tri i (pick s i) (i/Y)
  rw [sum_add_distrib] at c
  apply (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) a)).trans
  have z := h k hk
  change (a:ℝ) * (∑ i ∈ range N, d i (pick s i)) ≤ N at z
  change (∑ i ∈ range N, d (pick s i) (i/Y)) * a ≤ 26880*N at w
  linarith

end
end ClockScaling

namespace ClockGrid
open WindowCover Filter Finset
open scoped Classical

lemma mass_bounds (b : ℕ → Prop) (N : ℕ) : 0 ≤ mass b N ∧ mass b N ≤ N := by
  rw [mass_count]
  exact ⟨by positivity, Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range _).le)⟩

lemma ratio (j : ℕ) (pj : 0 < j) : ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ Scales a ∧ Scales c ∧
    j*c ≤ a ∧ 2*a ≤ (2*j+1)*c := by
  obtain ⟨u,v,hu,hv,pv,uv,h⟩ := close_scales (2*j) (by omega)
  have ex : ∃ n : ℕ, j*v^n < u^n := by
    have big : 1 < (u:ℝ)/v := (one_lt_div (by positivity)).mpr (by exact_mod_cast uv)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (j:ℝ) big
    rw [div_pow,lt_div_iff₀ (by positivity)] at hn
    exact ⟨n,by exact_mod_cast hn⟩
  let k := Nat.find ex
  have above : j*v^k < u^k := Nat.find_spec ex
  have pu : 0 < u := lt_trans pv uv
  refine ⟨u^k,v^k,by positivity,by positivity,scale_pow pu (smooth_scale hu) k,
    scale_pow pv (smooth_scale hv) k,above.le,?_⟩
  have pk : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,pow_zero,pow_zero,mul_one] at above
    omega
  have below : u^(k-1) ≤ j*v^(k-1) :=
    le_of_not_gt (Nat.find_min ex (m:=k-1) (show k-1<k by omega))
  calc
    2*u^k = 2*u^(k-1)*u := by rw [mul_assoc,← pow_succ,Nat.sub_add_cancel pk]
    _ ≤ 2*(j*v^(k-1))*u := by gcongr
    _ = (2*j*u)*v^(k-1) := by ring
    _ ≤ (2*j+1)*v*v^(k-1) := by gcongr
    _ = (2*j+1)*v^k := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel pk]

def Bounds (d : ℕ → ℕ → ℝ) (b : ℕ → Prop) := ∀ n, edge b n ≤ d n (n+1)
variable {d : ℕ → ℕ → ℝ} {a : ℕ}

lemma small_error (rate : ∀ j, a ≤ j → ClockScaling.rateAt d j)
    (r : ℕ) (pr : 0 < r) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → Prop, Stable b → Bounds d b →
      err b (r*Y) ≤ ε*Y := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((r:ℝ)/ε) (by norm_num : (1:ℝ)<2)
  let j := n+a
  have g : (r:ℝ)/ε ≤ (2:ℝ)^j * ((j:ℝ)+1)^7 :=
    (hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n a))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  filter_upwards [eventually_ge_atTop (2^(2*ClockScaling.span j))] with Y hY b _ eb
  have h := rate j (Nat.le_add_left _ _) (r*Y) (hY.trans (Nat.le_mul_of_pos_left _ pr))
  have ee : err b (r*Y) ≤ ClockScaling.edges d (r*Y) := sum_le_sum fun i _ => eb i
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  have f := (div_le_iff₀ p).mp g
  rw [Nat.cast_mul] at h
  calc
    _ ≤ (2^j*((j:ℝ)+1)^7*ε)*err b (r*Y) := mul_le_mul_of_nonneg_right f (err_pos _ _)
    _ ≤ (2^j*((j:ℝ)+1)^7*ε)*ClockScaling.edges d (r*Y) := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h p.le]

lemma fixed_error (rate : ∀ j, a ≤ j → ClockScaling.rateAt d j) {r : ℕ} (pr : 0 < r) (s : Scales r) :
    ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → Prop, Stable b → Bounds d b →
      |mass b (r*Y) - r*mass b Y| ≤ (Y:ℝ)/4 := by
  obtain ⟨K,pK,h⟩ := s
  filter_upwards [small_error rate r pr (1/(4*K)) (by positivity)] with Y hy b hb eb
  apply (h b hb Y).trans
  apply (mul_le_mul_of_nonneg_left (hy b hb eb) pK.le).trans
  exact le_of_eq (by field_simp)

lemma grid_upper (rate : ∀ j, a ≤ j → ClockScaling.rateAt d j) (j : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → Prop, Stable b → Bounds d b → mass b (j*Y) ≤ j*mass b Y + Y := by
  by_cases z : j=0
  · exact Eventually.of_forall fun Y b _ _ => by simp [z,mass]
  have pj : 0 < j := by omega
  obtain ⟨a,c,pa,pc,sa,sc,low,high⟩ := ratio j pj
  obtain ⟨K,pK,h⟩ := sc
  filter_upwards [fixed_error rate pa sa, small_error rate (c*j) (by positivity) (1/(4*K))
    (by positivity)] with Y hy he b hb eb
  have u := (abs_le.mp (hy b hb eb)).2
  have v : |mass b (c*(j*Y)) - c*mass b (j*Y)| ≤ (Y:ℝ)/4 := by
    apply (h b hb _).trans
    rw [← Nat.mul_assoc]
    exact (mul_le_mul_of_nonneg_left (he b hb eb) pK.le).trans (le_of_eq (by field_simp))
  have mono := mass_mono b (show c*(j*Y) ≤ a*Y by rw [← Nat.mul_assoc,mul_comm c j]; gcongr)
  have hh : 2*(a:ℝ) ≤ (2*j+1)*c := by exact_mod_cast high
  have hc : (1:ℝ) ≤ c := by exact_mod_cast pc
  obtain ⟨mn,mx⟩ := mass_bounds b Y
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<c by positivity)
  linarith only [u,(abs_le.mp v).1,mono,mul_le_mul_of_nonneg_right hh mn,
    mul_le_mul_of_nonneg_left mx (Nat.cast_nonneg (α:=ℝ) c),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) Y)]

lemma grid (rate : ∀ j, a ≤ j → ClockScaling.rateAt d j) (j : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → Prop, Stable b → Bounds d b →
      |mass b (j*Y) - j*mass b Y| ≤ Y := by
  filter_upwards [grid_upper rate j] with Y hy b hb eb
  let g := fun n => ¬ b n
  have hg : Stable g := ⟨fun n => not_congr (hb.1 n),fun n => not_congr (hb.2 n)⟩
  have eq (X : ℕ) : mass g X = X - mass b X := by
    have e (i : ℕ) : bit g i = 1 - bit b i := by
      by_cases h : b i <;> simp [bit,g,h]
    simp [mass,e,sum_sub_distrib]
  have eg : Bounds d g := by
    intro n
    rw [show edge g n = edge b n by unfold edge bit g; split_ifs <;> norm_num]
    exact eb n
  have l := hy g hg eg
  rw [eq,eq,Nat.cast_mul] at l
  exact abs_le.mpr ⟨by linarith, by linarith [hy b hb eb]⟩


end ClockGrid

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

open WindowCover

def Binary (d : ℕ → ℕ → ℝ) := ∀ n z, d n z = 0 ∨ d n z = 1

variable {d : ℕ → ℕ → ℝ} {a M : ℕ}

def total (d : ℕ → ℕ → ℝ) (z X : ℕ) := ∑ i ∈ range X, d i z

lemma mono (law : Law d) (z : ℕ) : Monotone (total d z) := by
  intro x y le
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => law.pos _ _)

lemma uniform (law : Law d) (binary : Binary d) (rate : ∀ j, a ≤ j → rateAt d j)
    (j : ℕ) : ∀ᶠ Y : ℕ in atTop, ∀ z, |total d z (j*Y)-j*total d z Y| ≤ Y := by
  filter_upwards [ClockGrid.grid rate j] with Y H z
  let b := fun i => d i z = 1
  have eq (n : ℕ) : WindowCover.bit b n = d n z := by
    rcases binary n z with v|v <;> simp [WindowCover.bit,b,v]
  have st : Stable b := by
    constructor
    · intro n
      unfold b
      rw [← law.step (2*n) z,show T (2*n) = n by unfold T; split <;> omega]
    · intro n
      unfold b
      rw [← law.step (2*n+1),show T (2*n+1)=3*n+2 by unfold T; split <;> omega]
  have small : ClockGrid.Bounds d b := by
    intro n
    rw [WindowCover.edge,eq,eq,abs_le]
    constructor <;> linarith [law.tri n (n+1) z,law.tri (n+1) n z,law.symm n (n+1)]
  have g := H b st small
  unfold mass at g
  simp_rw [eq] at g
  exact g

lemma interval {Y : ℕ} (p : 0 < Y) (z : ℕ) :
    total d z ((z+1)*Y) = total d z (z*Y) +
      ∑ i ∈ Ico (z*Y) ((z+1)*Y), d i (i/Y) := by
  unfold total
  have h : z*Y ≤ (z+1)*Y := Nat.mul_le_mul_right _ (by omega)
  rw [← sum_range_add_sum_Ico (fun i => d i z) h]
  congr 1
  apply sum_congr rfl
  intro i hi
  have e : i/Y = z := Nat.eq_of_le_of_lt_succ ((Nat.le_div_iff_mul_le p).mpr (mem_Ico.mp hi).1)
    ((Nat.div_lt_iff_lt_mul p).mpr (mem_Ico.mp hi).2)
  rw [e]

lemma averages (law : Law d) (binary : Binary d) (rate : ∀ j, a ≤ j → rateAt d j)
    (pa : 0 < a) (M : ℕ) : ∀ᶠ Y : ℕ in atTop,
    a * (∑ z ∈ range M, total d z Y) ≤
      (∑ i ∈ range (a*Y*M), d i (i/(a*Y))) + 2*M*(Y:ℝ) := by
  induction M with
  | zero => simp
  | succ z ih =>
    filter_upwards [ih,uniform law binary rate (z*a),uniform law binary rate ((z+1)*a),
      eventually_ge_atTop 1] with Y prior lo hi py
    have l := (abs_le.mp (lo z)).2
    have u := (abs_le.mp (hi z)).1
    have v := interval (d:=d) (Nat.mul_pos pa py) z
    rw [mul_assoc] at l u
    rw [mul_comm (a*Y) z] at prior
    push_cast at u l
    rw [sum_range_succ,mul_comm (a*Y) (z+1),
      ← sum_range_add_sum_Ico _ (Nat.mul_le_mul_right (a*Y) (Nat.le_succ z))]
    push_cast
    linarith

theorem small_means (law : Law d) (binary : Binary d) (pm : 0 < M) (big : 8 ≤ a)
    (base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M) (rate : ∀ j, a ≤ j → rateAt d j) :
    ∃ B : ℝ, ∀ k : ℕ, span a ∣ k → B ≤ mag k →
      (a:ℝ) * (∑ z ∈ range M, total d z (side a k)) ≤ 26883*M*(side a k:ℝ) := by
  have pa : 0 < a := by omega
  obtain ⟨B,h⟩ := cells law pm big base rate
  obtain ⟨K,hK⟩ := eventually_atTop.mp (averages law binary rate pa M)
  refine ⟨max B (a*(K:ℝ)),?_⟩
  intro k dvd hk
  have le : K ≤ side a k := by
    have w := (le_max_right _ _).trans (hk.trans (cover pa k).1)
    rw [Nat.cast_mul] at w
    exact_mod_cast (le_of_mul_le_mul_left w (by positivity : 0 < (a:ℝ)))
  have g := h k dvd ((le_max_left _ _).trans hk)
  rw [Nat.cast_mul,Nat.cast_mul] at g
  apply (hK (side a k) le).trans
  have f := le_of_mul_le_mul_left (show (a:ℝ) * (∑ i ∈ range (a*side a k*M), d i (i/(a*side a k))) ≤
      (a:ℝ) * (26881*M*(side a k:ℝ)) from g.trans (le_of_eq (by ring))) (by positivity : 0 < (a:ℝ))
  linarith

end
end ClockScaling

namespace ClockScaling
open Function Finset Filter
open AlternatingSieve (T count count_add lift)
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ → ℝ} {a M : ℕ}

lemma mag_add (k r : ℕ) : mag (k+r) = mag k * mag r := by unfold mag; rw [pow_add]

lemma grow (a : ℕ) (B : ℝ) : ∃ n : ℕ, B < mag (span a*n) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ)<4/3)
  exact ⟨n, hn.trans_le (mag_mono (Nat.le_mul_of_pos_left _ (span_pos a)))⟩

lemma anchor (law : Law d) (binary : Binary d) (pm : 0 < M) (big : 8 ≤ a)
    (base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M) (rate : ∀ j, a ≤ j → rateAt d j) :
    ∃ z : ℕ, ∃ B : ℝ, ∀ k : ℕ, span a ∣ k → B ≤ mag k →
      (a:ℝ) * total d z (side a k) ≤ 53766*(side a k:ℝ) := by
  obtain ⟨B,h⟩ := small_means law binary pm big base rate
  obtain ⟨n,hn⟩ := grow a B
  let Y := side a (span a*n)
  have w := h (span a*n) (dvd_mul_right _ _) hn.le
  unfold total at w
  rw [sum_comm, mul_sum] at w
  have v : (∑ i ∈ range Y, (a:ℝ) * ∑ j ∈ range M, d i j) ≤
      ∑ _ ∈ range Y, (26883:ℝ)*M := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm (Y:ℝ)]
    exact w
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (side_pos _ _).ne') v
  refine ⟨z,B,?_⟩
  intro k dvd hk
  let X := side a k
  have b := h k dvd hk
  have triangle (i j : ℕ) : d i z ≤ d i j + d z j := by
    simpa only [law.symm j z] using law.tri i j z
  have box := sum_le_sum (s:=range M) fun j _ =>
    sum_le_sum (s:=range X) fun i _ => triangle i j
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at box
  change (M:ℝ)*total d z X ≤ (∑ j ∈ range M, total d j X) + X*(∑ j ∈ range M, d z j) at box
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
  have p := mul_le_mul_of_nonneg_left box (Nat.cast_nonneg (α:=ℝ) a)
  have q := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) X)
  change (a:ℝ) * (∑ j ∈ range M, total d j X) ≤ 26883*M*(X:ℝ) at b
  change (M:ℝ) * ((a:ℝ) * total d z X) ≤ M * (53766*(X:ℝ))
  linarith

lemma bracket {X : ℕ} (p : 0 < X) (a : ℕ) :
    ∃ k, span a ∣ k ∧ mag k ≤ X ∧ (X:ℝ) < mag k * mag (span a) := by
  have h := grow a X
  have t := Nat.find_spec h
  have pn : Nat.find h ≠ 0 := by
    intro e
    rw [e,mul_zero,mag,pow_zero] at t
    exact (not_lt.mpr (by exact_mod_cast p : (1:ℝ) ≤ X)) t
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pn
  have l := Nat.find_min h (show n < Nat.find h by omega)
  rw [hn,Nat.mul_succ,mag_add] at t
  exact ⟨span a*n,dvd_mul_right _ _,le_of_not_gt l,t⟩

theorem extensive (law : Law d) (binary : Binary d) (big : 8 ≤ a)
    (rate : ∀ j, a ≤ j → rateAt d j) :
    ∃ z : ℕ, ∀ᶠ X : ℕ in atTop, (a:ℝ)*total d z X ≤ 161300*X := by
  let M := (2:ℕ)^(2*span a)*2^(2*span a)
  have base : (2:ℝ)^(2*span a)*2^(2*span a) ≤ M := by unfold M; push_cast; exact le_rfl
  obtain ⟨z,B,hz⟩ := anchor law binary (by unfold M; positivity : 0 < M) big base rate
  obtain ⟨C,hC⟩ := exists_nat_gt (mag (span a))
  have pr : 0 < mag (span a) := by linarith [mag_one (span a)]
  have all : ∀ᶠ Y : ℕ in atTop, ∀ j ∈ range (a*C+1),
      |total d z (j*Y)-j*total d z Y| ≤ Y :=
    (Finset.eventually_all _).mpr fun j _ => (uniform law binary rate j).mono (fun _ f => f z)
  obtain ⟨K,hK⟩ := eventually_atTop.mp all
  obtain ⟨D,hD⟩ := exists_nat_gt (max B ((a:ℝ)*K) * mag (span a))
  refine ⟨z,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop a] with X xd xa
  have pa : 0 < a := by omega
  obtain ⟨k,dvd,u,v⟩ := bracket (pa.trans_le xa) a
  let Y := side a k
  have py : 0 < Y := side_pos _ _
  have g : max B ((a:ℝ)*K) ≤ mag k :=
    le_of_mul_le_mul_right (hD.le.trans ((Nat.cast_le.mpr xd).trans v.le)) pr
  obtain ⟨l,r⟩ := cover pa k
  rw [Nat.cast_mul] at l r
  have enough : K ≤ Y := by
    exact_mod_cast le_of_mul_le_mul_left ((le_max_right _ _).trans (g.trans l))
      (by positivity : 0 < (a:ℝ))
  have top : X < a*C*Y := by
    have t : (X:ℝ) < a*C*(Y:ℝ) := by
      apply v.trans_le
      exact (mul_le_mul l hC.le pr.le (by positivity)).trans (le_of_eq (by unfold Y; ring))
    exact_mod_cast t
  let j := X/Y+1
  have sj : j < a*C+1 := by have := (Nat.div_lt_iff_lt_mul py).mpr top; unfold j; omega
  have q := (abs_le.mp (hK Y enough j (mem_range.mpr sj))).2
  have low : X ≤ j*Y := ((Nat.div_lt_iff_lt_mul py).mp (Nat.lt_succ_self _)).le
  have upper : j*Y ≤ X+Y := by unfold j; rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self X Y) _
  have s : (a:ℝ)*Y ≤ 2*X := by
    apply r.trans
    linarith [show (a:ℝ) ≤ X by exact_mod_cast xa]
  have tmp : (j:ℝ)*Y ≤ 3*X := by
    have yl : (Y:ℝ) ≤ (a:ℝ)*Y := le_mul_of_one_le_left (by positivity) (by exact_mod_cast pa)
    linarith [show (j:ℝ)*Y ≤ (X:ℝ)+Y by exact_mod_cast upper]
  have prior : (a:ℝ)*total d z Y ≤ 53766*Y := hz k dvd ((le_max_left _ _).trans g)
  have av : total d z X ≤ j*total d z Y + Y := by linarith [mono law z low]
  linarith [mul_le_mul_of_nonneg_left av (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_left prior (Nat.cast_nonneg (α:=ℝ) j)]

end
end ClockScaling

/- Transfer from the shortcut clock to arbitrary invariant equivalence relations. -/
namespace ClockScaling
open CollatzConjecture Finset Filter
open AlternatingSieve (T)
open scoped Classical
noncomputable section

def apart (R : ℕ → ℕ → Prop) (n z : ℕ) : ℝ := if ¬ R n z then 1 else 0

lemma apart_law {R : ℕ → ℕ → Prop} (e : Equivalence R)
    (inv : ∀ n, R n (collatzStep n)) : Law (apart R) := by
  have invT (n : ℕ) : R n (T n) := by
    by_cases q : n % 2 = 0
    · simpa [collatzStep,T,Nat.even_iff,q] using inv n
    · have h : collatzStep n = 3*n+1 := by simp [collatzStep,Nat.even_iff,q]
      have g := e.trans (inv n) (inv (collatzStep n))
      rw [h] at g
      simpa [collatzStep,T,Nat.even_iff,q,show (3*n+1)%2=0 by omega] using g
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold apart
    split <;> norm_num
  · intro x
    simp [apart,e.refl x]
  · intro x y
    have h : R x y ↔ R y x := ⟨e.symm,e.symm⟩
    simp [apart,h]
  · intro x y z
    by_cases a : R x y
    · by_cases b : R y z
      · simp [apart,a,b,e.trans a b]
      · simp only [apart,if_pos b]
        split_ifs <;> norm_num
    · simp only [apart,if_pos a]
      split_ifs <;> norm_num
  · intro x y
    unfold apart
    split <;> norm_num
  · intro x y
    have h : R (T x) y ↔ R x y :=
      ⟨e.trans (invT x),e.trans (e.symm (invT x))⟩
    simp [apart,h]

lemma edge_count (R : ℕ → ℕ → Prop) (X : ℕ) :
    edges (apart R) X = (#((range X).filter (fun n => ¬ R n (n+1))):ℝ) := by
  unfold edges edge apart
  rw [sum_boole]

lemma total_count (R : ℕ → ℕ → Prop) (z X : ℕ) :
    total (apart R) z X = (#((range X).filter (fun n => ¬ R n z)):ℝ) := by
  unfold total apart
  rw [sum_boole]

end
end ClockScaling

open ClockScaling Finset Filter
open scoped Classical

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R3.H1 := by
  intro R e inv rate D
  obtain ⟨J,H⟩ := rate
  let a := J+8+161300*D
  have big : 8 ≤ a := by unfold a; omega
  have h : ∀ j, a ≤ j → rateAt (apart R) j := by
    intro j hj X hx
    rw [edge_count]
    exact_mod_cast H j (by unfold a at hj; omega) X hx
  have binary : Binary (apart R) := by intro n z; unfold apart; split <;> simp
  obtain ⟨z,w⟩ := extensive (apart_law e inv) binary big h
  obtain ⟨N,hN⟩ := eventually_atTop.mp w
  refine ⟨z,N,?_⟩
  intro X hx
  have v := hN X hx
  rw [total_count] at v
  have g : a * #((range X).filter fun n => ¬ R n z) ≤ 161300 * X := by exact_mod_cast v
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 161300)
  rw [← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (by unfold a; omega : 161300*D ≤ a)) g
