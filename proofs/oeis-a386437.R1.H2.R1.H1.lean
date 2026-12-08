import OMAReductions.R_oeis_a386437_R1_H2_R1

/-!
# The initial sum along ordinary Collatz trajectories
Credit: @ilpoli

For a uniform block of length 2^(8j), the sum of 2 raised to the
number of odd shortcut inputs is 3^(8j). Thus a fraction at most
(6561/8192)^j have more than 5j odd inputs. On every other start,
the height at time 8j decays relative to the starting height as
(243/256)^j, up to a factor of two, as long as 2^(8j) is at most
the seed. Summing the heights in blocks of eight and bounding the
union of exceptional starts gives the claimed tightness.

The parity-weight and affine-height lemmas reuse the earlier Terras
density proof for the main Collatz reduction.
-/

namespace AlternatingEarly
open Finset Function OMA.S_oeis_a386437
def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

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
  unfold step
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
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [step, h] <;> omega
    have hpower := Nat.pow_le_pow_right (by decide : 0 < 3) (oddCount_le k (step n))
    rw [iterate_succ_apply, oddCount, pow_add (3 : ℕ), pow_succ (2 : ℕ) k, pow_succ (3 : ℕ) k]
    have hscaled := Nat.mul_le_mul_left 2 (ih (step n))
    have hfactor := Nat.mul_le_mul_left (3 ^ oddCount k (step n)) hs
    nlinarith only [hscaled, hfactor, hpower]


private theorem step_le_double (n : ℕ) : step n ≤ 2*n := by
  unfold step; split <;> omega

private theorem multi_le (r n : ℕ) : step^[r] n ≤ 2^r*n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply,pow_succ,Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (step_le_double _))

private theorem regular_height (j n : ℕ) (hs : 2^(8*j) ≤ n)
    (hg : oddCount (8*j) n ≤ 5*j) :
    (step^[8*j] n : ℝ) ≤ 2 * n * (243/256 : ℝ)^j := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 3) hg
  have add : 3^(8*j) ≤ 243^j*n := by
    calc
      _ = 6561^j := by rw [pow_mul]; norm_num
      _ ≤ (243*256)^j := Nat.pow_le_pow_left (by decide) j
      _ = 243^j*2^(8*j) := by rw [mul_pow,pow_mul 2]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  have h := height (8*j) n
  have h' : 256^j * step^[8*j] n ≤ 2*n*243^j := by
    have q : 3^(5*j) = 243^j := by rw [pow_mul]; norm_num
    have u : 2^(8*j) = 256^j := by rw [pow_mul]; norm_num
    rw [u] at h; rw [q] at p
    calc
      _ ≤ 256^j * (step^[8*j] n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := h
      _ ≤ 243^j*n + 243^j*n := Nat.add_le_add (Nat.mul_le_mul_right n p) add
      _ = _ := by ring
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast (by simpa only [Nat.mul_comm (256^j)] using h' :
    step^[8*j] n * 256^j ≤ 2*n*243^j)

private theorem ordinary_sum (t x : ℕ) :
    ∑ i ∈ range t, collatzStep^[i] x ≤ ∑ i ∈ range t, (4*step^[i] x + 1) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    by_cases h : x%2=0
    · have eqn : collatzStep x = step x := by simp [step,collatzStep,h]
      simp only [sum_range_succ',iterate_succ_apply,iterate_zero_apply,eqn]
      have := ih (step x)
      omega
    · have oddStep : collatzStep x = 3*x+1 := by simp [collatzStep,h]
      have evenStep : collatzStep (collatzStep x) = step x := by
        simp [step,collatzStep,h,show (3*x+1)%2=0 by omega]
      cases t with
      | zero => simp; omega
      | succ t =>
        rw [sum_range_succ',sum_range_succ',sum_range_succ' (f:=fun i => 4*step^[i] x+1)]
        simp only [iterate_succ_apply,iterate_zero_apply,evenStep]
        have := ih (step x)
        have hle : ∑ i ∈ range t, collatzStep^[i] (step x) ≤
            ∑ i ∈ range (t+1), collatzStep^[i] (step x) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
        rw [oddStep]
        omega

private theorem block_sum (m n : ℕ) :
    ∑ i ∈ range (8*m), step^[i] n ≤ 1024 * ∑ j ∈ range m, step^[8*j] n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,sum_range_succ (f:=fun j => step^[8*j] n) m,Nat.mul_add]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _i ∈ range 8, 128*step^[8*m] n := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [Nat.add_comm,iterate_add_apply]
        exact (multi_le _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show i ≤ 7 by omega)))
      _ = _ := by simp; ring

private theorem early_bound (J m n : ℕ) (hn : 2^(8*m) ≤ n)
    (good : ∀ j < m, J ≤ j → oddCount (8*j) n ≤ 5*j) :
    ∑ i ∈ range (8*m), collatzStep^[i] n ≤ (4096*(J*2^(8*J)+40)+1)*n := by
  let r : ℝ := 243/256
  have point (j : ℕ) (hj : j < m) :
      (step^[8*j] n : ℝ) ≤ (if j < J then (2:ℝ)^(8*J)*n else 0) + 2*n*r^j := by
    by_cases h : j < J
    · rw [if_pos h]
      have p := (multi_le (8*j) n).trans (Nat.mul_le_mul_right n
        (Nat.pow_le_pow_right (by decide) (show 8*j ≤ 8*J by omega)))
      have q : (step^[8*j] n : ℝ) ≤ 2^(8*J)*(n:ℝ) := by exact_mod_cast p
      have : 0 ≤ r := by norm_num [r]
      exact q.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h,zero_add]
      exact regular_height _ _ ((Nat.pow_le_pow_right (by decide) (by omega)).trans hn)
        (good j hj (by omega))
  have shortSum : (∑ j ∈ range m, if j < J then (2:ℝ)^(8*J)*n else 0) ≤
      J*(2:ℝ)^(8*J)*n := by
    rw [← sum_filter]
    have sub : (range m).filter (fun j => j < J) ⊆ range J := by
      intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans_eq (by simp; ring)
  have geo : ∑ j ∈ range m, r^j ≤ 20 := by
    have := geom_sum_mul r m
    have nonneg : 0 ≤ r^m := by dsimp [r]; positivity
    dsimp [r] at *
    linarith
  have all : (∑ j ∈ range m, (step^[8*j] n : ℝ)) ≤
      (J*(2:ℝ)^(8*J)+40)*n := by
    have total := sum_le_sum (fun j (mem : j ∈ range m) => point j (mem_range.mp mem))
    rw [sum_add_distrib,← mul_sum] at total
    linarith only [total,shortSum,mul_le_mul_of_nonneg_left geo (show 0 ≤ 2*(n:ℝ) by positivity)]
  have natAll : (∑ j ∈ range m, step^[8*j] n) ≤ (J*2^(8*J)+40)*n := by exact_mod_cast all
  have len : 8*m ≤ n := (Nat.lt_two_pow_self (n:=8*m)).le.trans hn
  calc
    _ ≤ _ := ordinary_sum (8*m) n
    _ = 4*(∑ i ∈ range (8*m), step^[i] n) + 8*m := by rw [sum_add_distrib,← mul_sum]; simp
    _ ≤ 4*(1024*((J*2^(8*J)+40)*n)) + n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ((block_sum m n).trans (Nat.mul_le_mul_left _ natAll))) len
    _ = _ := by ring

private def count (j b len : ℕ) :=
  ((range len).filter fun i => 5*j < oddCount (8*j) (b+i)).card

private theorem count_block (j b : ℕ) : count j b (2^(8*j)) * 32^j ≤ 6561^j := by
  let E := (range (2^(8*j))).filter fun i => 5*j < oddCount (8*j) (b+i)
  change E.card * 32^j ≤ _
  calc
    _ = ∑ _i ∈ E, 32^j := by simp
    _ ≤ ∑ i ∈ E, 2^oddCount (8*j) (b+i) := by
      apply sum_le_sum
      intro i hi
      have h := (mem_filter.mp hi).2
      exact (show 32^j = 2^(5*j) by rw [pow_mul]; norm_num).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h))
    _ ≤ ∑ i ∈ range (2^(8*j)), 2^oddCount (8*j) (b+i) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = 3^(8*j) := by simpa only [one_mul] using parity_weight_sum (8*j) b 1 (by decide)
    _ = _ := by rw [pow_mul]; norm_num

private theorem count_partial (j X : ℕ) (fits : 2^(8*j) ≤ X) :
    (count j 0 X : ℝ) ≤ 2*X*(6561/8192:ℝ)^j := by
  let B := 2^(8*j)
  have bp : 0 < B := by dsimp [B]; positivity
  have chunks (u : ℕ) : count j 0 (u*B)*32^j ≤ u*6561^j := by
    induction u with
    | zero => simp [count]
    | succ u ih =>
      have add : count j 0 (u*B+B) = count j 0 (u*B) + count j (u*B) B := by
        simp only [count,card_filter,sum_range_add,Nat.zero_add]
      rw [Nat.succ_mul,add,Nat.add_mul,Nat.succ_mul]
      exact Nat.add_le_add ih (count_block j (u*B))
  let u := X/B+1
  have cover : X ≤ u*B ∧ u*B ≤ 2*X := by
    have := Nat.mod_add_div X B
    have := Nat.mod_lt X bp
    dsimp [u]; rw [Nat.succ_mul,Nat.mul_comm (X/B)]
    change B ≤ X at fits
    omega
  have mono : count j 0 X ≤ count j 0 (u*B) :=
    card_le_card (filter_subset_filter _ (range_mono cover.1))
  have raw := (Nat.mul_le_mul_right _ mono).trans (chunks u)
  have full : count j 0 X * 8192^j ≤ 2*X*6561^j := by
    calc
      _ = count j 0 X * 32^j * B := by
        dsimp [B]; rw [pow_mul 2, Nat.mul_assoc, ← mul_pow]; norm_num
      _ ≤ u*6561^j*B := Nat.mul_le_mul_right _ raw
      _ = u*B*6561^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ cover.2
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast full

theorem density :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      (((Icc 1 n).filter (fun k => ¬ (let m := Nat.log 2 k / 32
        ∑ j ∈ range (32*m), collatzStep^[j] k ≤ C*k))).card : ℝ) / n < ε := by
  intro ε he
  let q : ℝ := 6561/8192
  have qp : 0 ≤ q := by norm_num [q]
  have qt : q < 1 := by norm_num [q]
  obtain ⟨J,hJ⟩ := (tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one qp qt)).2
    (ε/24) (by positivity) |>.exists
  let C := 4096*(J*2^(8*J)+40)+1
  refine ⟨C,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  let U := Nat.log 2 n/8 + 1
  let B (j : ℕ) := (range (n+1)).filter (fun k => 5*j < oddCount (8*j) k)
  let E := (Icc 1 n).filter (fun k => ¬ (let m := Nat.log 2 k / 32
    ∑ j ∈ range (32*m), collatzStep^[j] k ≤ C*k))
  have cover : E ⊆ (Ico J U).biUnion B := by
    intro k hk
    have mem := mem_filter.mp hk
    have rangeK := mem_Icc.mp mem.1
    let m := Nat.log 2 k / 32
    have hp : 2^(8*(4*m)) ≤ k := Nat.pow_le_of_le_log (by omega) (by dsimp [m]; omega)
    have hbad : ¬ ∀ j < 4*m, J ≤ j → oddCount (8*j) k ≤ 5*j := by
      intro hall
      have := early_bound J (4*m) k hp hall
      exact mem.2 (by simpa only [show 8*(4*m)=32*m by omega] using this)
    push Not at hbad
    obtain ⟨j,hjm,hjJ,hj⟩ := hbad
    have bound := Nat.log_mono_right (b:=2) rangeK.2
    apply mem_biUnion.mpr
    refine ⟨j,mem_Ico.mpr ⟨hjJ,?_⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩⟩
    dsimp [m] at hjm
    dsimp [U]; omega
  have card : E.card ≤ ∑ j ∈ Ico J U, (B j).card :=
    (card_le_card cover).trans card_biUnion_le
  have estim (j : ℕ) (hj : j ∈ Ico J U) : ((B j).card : ℝ) ≤ 2*(n+1)*q^j := by
    have jU := (mem_Ico.mp hj).2
    have fits : 2^(8*j) ≤ n := Nat.pow_le_of_le_log (by omega) (by dsimp [U] at jU; omega)
    have := count_partial j (n+1) (by omega)
    simpa only [count,Nat.zero_add,Nat.cast_add,Nat.cast_one,B,q] using this
  have geo (s : ℕ) : ∑ j ∈ range s, q^j ≤ 6 := by
    have h := geom_sum_mul q s
    have hq : 0 ≤ q^s := pow_nonneg qp _
    dsimp [q] at *
    linarith
  have tail : ∑ j ∈ Ico J U, q^j ≤ q^J*6 := by
    rw [sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geo _) (pow_nonneg qp _)
  have realCard : (E.card : ℝ) ≤ ∑ j ∈ Ico J U, ((B j).card : ℝ) := by exact_mod_cast card
  have bound := realCard.trans (sum_le_sum estim)
  rw [← mul_sum] at bound
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  change (E.card : ℝ) / n < ε
  rw [div_lt_iff₀ (by positivity)]
  calc
    _ ≤ _ := bound.trans (mul_le_mul_of_nonneg_left tail (by positivity))
    _ ≤ 24*n*q^J := by nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (pow_nonneg qp J)]
    _ < _ := by nlinarith only [mul_lt_mul_of_pos_left hJ (by positivity : 0 < (n:ℝ))]

end AlternatingEarly

theorem OMA.solution : OMA.R_oeis_a386437_R1_H2_R1.H1 := by
  exact AlternatingEarly.density
