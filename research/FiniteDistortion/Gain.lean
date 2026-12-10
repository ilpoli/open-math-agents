import Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A uniform distortion constant for every finite simple shortcut path. -/

namespace FiniteDistortion
open Function Finset

theorem finite_tail {z J : ℕ} (simple : Set.InjOn (fun i => (shortcut^[i]) z) (Set.Iio J))
    (K : ℕ) (I : Finset ℕ) (time : ∀ i ∈ I, i<J) (floor : ∀ i ∈ I, 32^K≤(shortcut^[i]) z) :
    ∑ i ∈ I, 1/(3*((shortcut^[i]) z:ℚ)) ≤ budget K := by
  let f (i : ℕ) := (shortcut^[i]) z
  have tel (w : ℕ) (A : Finset ℕ) (inside : ∀ i ∈ A, i<J) (lo : ∀ i ∈ A, 32^K≤f i)
      (hi : ∀ i ∈ A, f i<32^(K+w)) :
      ∑ i ∈ A, 1/(3*(f i:ℚ)) ≤ budget K-budget (K+w) := by
    induction w generalizing A with
    | zero =>
      have empty : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun i h => (Nat.not_lt_of_ge (lo i h)) (by simpa using hi i h))
      simp [empty]
    | succ w ih =>
      let P (i : ℕ) := f i<32^(K+w)
      have left := ih (A.filter P) (fun _ h => inside _ (Finset.mem_filter.mp h).1)
        (fun _ h => lo _ (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
      have right := finite_shell z J (K+w) (A.filter (fun i => ¬P i))
        (fun _ h => inside _ (Finset.mem_filter.mp h).1) simple
        (fun _ h => Nat.le_of_not_gt (Finset.mem_filter.mp h).2)
        (fun _ h => hi _ (Finset.mem_filter.mp h).1)
      change (∑ i ∈ _, 1/(3*(f i:ℚ))) ≤ _ at right
      have parts := Finset.sum_filter_add_sum_filter_not A P (fun i => 1/(3*(f i:ℚ)))
      simp only [Nat.add_succ] at *
      linarith only [left,right,parts]
  let w := I.sup f+1
  have hi (i : ℕ) (hi : i∈I) : f i<32^(K+w) := by
    have := Finset.le_sup (f:=f) hi
    have h : f i < w := by dsimp [w]; omega
    exact (h.trans Nat.lt_two_pow_self).trans_le ((Nat.pow_le_pow_left (by decide : 2≤32) w).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w K)))
  have sum := tel w I time floor hi
  have pos : 0 ≤ budget (K+w) := by unfold budget chargeBudget; positivity
  linarith

private theorem path_pos {n : ℕ} (p : 0 < n) (k : ℕ) : 0 < (shortcut^[k]) n := by
  induction k with
  | zero => exact p
  | succ k ih => rw [iterate_succ_apply']
                 exact (show ∀ x : ℕ, 0<x → 0<shortcut x by
                   intro x hx; unfold shortcut; split <;> omega) _ ih

private theorem step_gain {x : ℕ} (p : 0 < x) :
    (2:ℝ)*(shortcut x:ℕ) ≤ 3^(if x%2=0 then 0 else 1 : ℕ) * (x:ℝ) * Real.exp (1/(3*(x:ℝ))) := by
  have pos : 0 < (x:ℝ) := by exact_mod_cast p
  have exp := Real.add_one_le_exp (1/(3*(x:ℝ)))
  by_cases e : x%2=0
  · have eq : 2*shortcut x=x := by simp [shortcut,e]; omega
    have eqR : (2:ℝ)*(shortcut x:ℕ)=x := by exact_mod_cast eq
    rw [eqR,if_pos e,pow_zero,one_mul]
    exact le_mul_of_one_le_right pos.le (by linarith [show (0:ℝ)≤1/(3*(x:ℝ)) by positivity])
  · have eq : 2*shortcut x=3*x+1 := by simp [shortcut,e]; omega
    have eqR : (2:ℝ)*(shortcut x:ℕ)=3*x+1 := by exact_mod_cast eq
    rw [eqR,if_neg e,pow_one]
    calc _ = 3*(x:ℝ)*(1/(3*(x:ℝ))+1) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left exp (by positivity)

private theorem local_product (n k : ℕ) (p : 0 < n) :
    (2:ℝ)^k * ((shortcut^[k]) n:ℕ) ≤
    3^(oddCount k n)*(n:ℝ)*Real.exp (∑ i ∈ range k, 1/(3*((shortcut^[i]) n:ℝ))) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    let x := (shortcut^[k]) n
    let a : ℕ := if x%2=0 then 0 else 1
    let S : ℝ := ∑ i ∈ range k, 1/(3*((shortcut^[i]) n:ℝ))
    have step := step_gain (path_pos p k)
    change (2:ℝ)*(shortcut x:ℕ) ≤ 3^a*x*Real.exp (1/(3*(x:ℝ))) at step
    change (2:ℝ)^k*x ≤ 3^(oddCount k n)*n*Real.exp S at ih
    rw [iterate_succ_apply',oddCount_add,Finset.sum_range_succ,Real.exp_add]
    change (2:ℝ)^(k+1)*(shortcut x:ℕ) ≤
      3^(oddCount k n + (a+0))*n*(Real.exp S*Real.exp (1/(3*(x:ℝ))))
    rw [Nat.add_zero,pow_add,pow_succ]
    calc _ = (2:ℝ)^k*(2*(shortcut x:ℕ)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left step (by positivity)
         _ = ((2:ℝ)^k*x)*(3^a*Real.exp (1/(3*(x:ℝ)))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
         _ = _ := by ring

/-- All finite simple paths have a uniform multiplicative distortion, regardless of
whether the source eventually diverges, cycles, or reaches one. -/
theorem finite_gain (n k : ℕ) (p : 0 < n)
    (simple : Set.InjOn (fun i => (shortcut^[i]) n) (Set.Iio k)) :
    2^k*((shortcut^[k]) n) ≤ 2^1220 * (3^(oddCount k n)*n) := by
  have small := finite_tail simple 0 (range k) (fun _ hi => mem_range.mp hi)
    (fun i _ => by simpa only [pow_zero] using (show 1 ≤ (shortcut^[i]) n by have := path_pos p i; omega))
  have bd : budget 0 ≤ 610 := by norm_num [budget,chargeBudget]
  have sum : (∑ i ∈ range k, 1/(3*((shortcut^[i]) n:ℝ))) ≤ 610 := by
    have H : ((∑ i ∈ range k, 1/(3*((shortcut^[i]) n:ℚ)) : ℚ) : ℝ) ≤ ((610:ℚ):ℝ) :=
      Rat.cast_le.mpr (small.trans bd)
    push_cast at H
    exact H
  have exp : Real.exp 610 ≤ (2:ℝ)^1220 := by
    rw [show (610:ℝ)=(610:ℕ)*1 by norm_num,Real.exp_nat_mul]
    calc _ ≤ (2^2:ℝ)^610 := by gcongr; linarith [Real.exp_one_lt_three]
         _ = _ := by rw [←pow_mul]
  have prod := local_product n k p
  have H := prod.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr sum).trans exp) (by positivity))
  rw [mul_comm _ ((2:ℝ)^1220)] at H
  exact_mod_cast H

#print axioms finite_tail
#print axioms finite_gain
end FiniteDistortion
