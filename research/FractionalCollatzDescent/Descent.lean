import Words

namespace FractionalWords
open OMA.S_arxiv_2006_11634 Finset

noncomputable def hits (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => hits x n + if digit x n then 1 else 0

noncomputable def weight (x : ℝ) (n : ℕ) : ℕ :=
  ∏ i ∈ range n, if digit x i then 3 else 2

theorem weight_pair (x : ℝ) (j n : ℕ) :
    weight (seed x (j+2^n)) n = weight (seed x j) n := by
  apply prod_congr rfl
  intro i hi
  rw [pair_digit x j n i (mem_range.mp hi).le,if_neg (mem_range.mp hi).ne]

theorem weight_succ (x : ℝ) (n : ℕ) :
    weight x (n+1) = weight x n * (if digit x n then 3 else 2) := prod_range_succ _ _

theorem total_weight (x : ℝ) (n : ℕ) :
    ∑ j ∈ range (2^n), weight (seed x j) n = 5^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [show 2^(n+1)=2^n+2^n by rw [pow_succ]; omega, sum_range_add,← sum_add_distrib]
    calc
      _ = ∑ j ∈ range (2^n), weight (seed x j) n * 5 := by
        apply sum_congr rfl; intro j _
        rw [add_comm (2^n) j,weight_succ,weight_succ,weight_pair,pair_digit x j n n le_rfl,if_pos rfl]
        cases digit (seed x j) n <;> simp <;> omega
      _ = _ := by rw [← sum_mul,ih,pow_succ]

theorem hits_le (x : ℝ) (n : ℕ) : hits x n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hits]; split <;> omega

theorem weight_formula (x : ℝ) (n : ℕ) :
    weight x n = 3^(hits x n)*2^(n-hits x n) := by
  induction n with
  | zero => simp [weight,hits]
  | succ n ih =>
    rw [weight_succ,ih,hits]
    cases digit x n <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero,
      Nat.add_sub_add_right,pow_succ]
    · rw [show n+1-hits x n = n-hits x n+1 by have := hits_le x n;omega,pow_succ];ring
    · ring

theorem high_weight (x : ℝ) (l : ℕ) (h : 3*l ≤ hits x (5*l)) :
    108^l ≤ weight x (5*l) := by
  let k := hits x (5*l)-3*l
  have eq : hits x (5*l)=3*l+k := by dsimp [k];omega
  have le : k ≤ 2*l := by have := hits_le x (5*l);omega
  have h2 : (2:ℕ)^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  calc
    108^l = 3^(3*l)*2^(2*l) := by rw [show 108=(3:ℕ)^3*2^2 by decide,mul_pow,←pow_mul,←pow_mul]
    _ = 3^(3*l)*2^k*2^(2*l-k) := by rw [mul_assoc,←pow_add,show k+(2*l-k)=2*l by omega]
    _ ≤ 3^(3*l)*3^k*2^(2*l-k) := by gcongr
    _ = weight x (5*l) := by rw [weight_formula,eq,pow_add,show 5*l-(3*l+k)=2*l-k by omega,mul_assoc]

/-- At most the fraction (3125/3456)^l of a block can use more than three
    upper branches per five steps on average. -/
theorem count_high (x : ℝ) (l : ℕ) :
    ((range (2^(5*l))).filter (fun j => 3*l ≤ hits (seed x j) (5*l))).card * 108^l ≤ 3125^l := by
  let S := (range (2^(5*l))).filter (fun j => 3*l ≤ hits (seed x j) (5*l))
  calc
    S.card * 108^l = ∑ _j ∈ S, 108^l := by simp
    _ ≤ ∑ j ∈ S, weight (seed x j) (5*l) := by
      exact sum_le_sum fun j hj => high_weight _ _ (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range (2^(5*l)), weight (seed x j) (5*l) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    _ = 3125^l := by rw [total_weight,pow_mul]; norm_num

theorem orbit_bound (x : ℝ) (n : ℕ) :
    2^n * |step^[n] x| ≤ 3^(hits x n)*|x|+3^n-2^n := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    let y := step^[n] x
    have H : (2:ℝ)^n*|y| ≤ 3^(hits x n)*|x|+3^n-2^n := ih
    rw [Function.iterate_succ_apply',hits]
    change 2^(n+1)*|step y| ≤ 3^(hits x n + (if upper y then 1 else 0))*|x|+3^(n+1)-2^(n+1)
    have pos : 0 ≤ (2:ℝ)^n := by positivity
    by_cases h : Int.fract y < 1/2
    · have h' : upper y=false := decide_eq_false (not_le.mpr h)
      have s : step y=y/2 := if_pos h
      rw [h',s]
      simp only [Bool.false_eq_true,if_false,Nat.add_zero,abs_div,(show |(2:ℝ)|=2 by norm_num),pow_succ]
      have r : (2:ℝ)^n ≤ 3^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    · have h' : upper y=true := decide_eq_true (le_of_not_gt h)
      have s : step y=(3*y+1)/2 := if_neg h
      rw [h',s]
      simp only [if_true,abs_div,(show |(2:ℝ)|=2 by norm_num),pow_succ]
      have add := abs_add_le (3*y) 1
      simp only [abs_mul,(show |(3:ℝ)|=3 by norm_num),abs_one] at add
      linarith [mul_le_mul_of_nonneg_left add pos]

theorem descends (x : ℝ) (l : ℕ) (hl : 0 < l) (large : 3^(5*l) ≤ |x|)
    (few : hits x (5*l) ≤ 3*l) : |step^[5*l] x|+1 ≤ |x| := by
  have hp : (3:ℕ)^(hits x (5*l))+1 ≤ 2^(5*l) := by
    have hb : (27:ℕ)^l < 32^l := Nat.pow_lt_pow_left (by decide) hl.ne'
    have hc : (3:ℕ)^(hits x (5*l)) ≤ 3^(3*l) := Nat.pow_le_pow_right (by decide) few
    norm_num [pow_mul] at hc ⊢
    omega
  have hr : (3:ℝ)^(hits x (5*l))+1 ≤ 2^(5*l) := by exact_mod_cast hp
  have hh := mul_le_mul_of_nonneg_right hr (abs_nonneg x)
  have hc := orbit_bound x (5*l)
  apply (le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(5*l)))
  linarith

/-- This bound counts positive and negative real starts uniformly. A block
    can begin at any real x provided all its points satisfy the size bound. -/
theorem count_without_descent (x : ℝ) (l : ℕ) (hl : 0<l)
    (large : ∀ j < 2^(5*l), (3:ℝ)^(5*l) ≤ |seed x j|) :
    ((range (2^(5*l))).filter (fun j => |seed x j| < |step^[5*l] (seed x j)|+1)).card *
      108^l ≤ 3125^l := by
  apply le_trans _ (count_high x l)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro j hj
  obtain ⟨mem,fail⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem,?_⟩
  by_contra! h
  exact fail.not_ge (descends _ _ hl (large _ (mem_range.mp mem)) h.le)

end FractionalWords
#print axioms FractionalWords.count_high
#print axioms FractionalWords.count_without_descent
