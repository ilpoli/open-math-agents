import Packing

/-! Terminal indices in a finite path need no assumption on the orbit after its endpoint. -/

namespace FiniteDistortion
open Function Finset

def budget (m : ℕ) : ℚ := chargeBudget m + 10*(1/2:ℚ)^m

private theorem terminal_bound (m : ℕ) :
    (5*((m:ℚ)+1))/(3*32^m) ≤ 5*(1/2:ℚ)^m := by
  have sm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have two : (2:ℚ)^m*(2:ℚ)^m ≤ 32^m := by
    rw [←mul_pow]
    gcongr; norm_num
  have h : (m:ℚ)+1 ≤ (2:ℚ)^m := by exact_mod_cast sm
  rw [div_pow,one_pow]
  field_simp
  nlinarith only [two,mul_le_mul_of_nonneg_right h (show (0:ℚ)≤2^m by positivity),
    show (0:ℚ)≤32^m by positivity]

theorem finite_shell (n J m : ℕ) (I : Finset ℕ)
    (time : ∀ i ∈ I, i<J) (simple : Set.InjOn (fun i => (shortcut^[i]) n) (Set.Iio J))
    (floor : ∀ i ∈ I, 32^m ≤ (shortcut^[i]) n)
    (cap : ∀ i ∈ I, (shortcut^[i]) n < 32^(m+1)) :
    ∑ i ∈ I, 1/(3*((shortcut^[i]) n:ℚ)) ≤ budget m - budget (m+1) := by
  classical
  let f (i : ℕ) := (shortcut^[i]) n
  let k := 5*(m+1)
  let P (i : ℕ) := i+k<J
  let A := I.filter P
  let B := I.filter (fun i => ¬P i)
  have im : Set.InjOn (shortcut^[k]) (A.image f : Finset ℕ) := by
    intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have cl (t : ℕ) : (shortcut^[k]) (f t) = f (t+k) := by
      dsimp [f]; rw [←iterate_add_apply,Nat.add_comm]
    rw [cl,cl] at eq
    have t := simple (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 eq
    congr 1; omega
  have e := shell_charge (S:=A.image f) (m:=m)
    (fun x hx => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact floor i (Finset.mem_filter.mp hi).1)
    (fun x hx => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact cap i (Finset.mem_filter.mp hi).1) im
  rw [Finset.sum_image (fun i hi j hj eq => simple (time _ (Finset.mem_filter.mp hi).1)
      (time _ (Finset.mem_filter.mp hj).1) eq)] at e
  have sub : B ⊆ Finset.Ico (J-k) J := by
    intro i hi
    obtain ⟨mem,late⟩ := Finset.mem_filter.mp hi
    change ¬i+k<J at late
    exact Finset.mem_Ico.mpr ⟨by omega,time _ mem⟩
  have cnt := Finset.card_le_card sub
  rw [Nat.card_Ico] at cnt
  have cnt' : B.card ≤ 5*(m+1) := by dsimp [k] at cnt; omega
  have l : ∑ i ∈ B, 1/(3*(f i:ℚ)) ≤ 5*(1/2:ℚ)^m := by
    calc _ ≤ ∑ _i ∈ B, 1/(3*(32:ℚ)^m) := by
                apply Finset.sum_le_sum
                intro i hi
                apply one_div_le_one_div_of_le (by positivity)
                gcongr
                exact_mod_cast floor i (Finset.mem_filter.mp hi).1
         _ = (B.card:ℚ)/(3*32^m) := by simp [div_eq_mul_inv]
         _ ≤ (5*((m:ℚ)+1))/(3*32^m) := by gcongr; exact_mod_cast cnt'
         _ ≤ _ := terminal_bound m
  have split := Finset.sum_filter_add_sum_filter_not I P (fun i => 1/(3*(f i:ℚ)))
  change (∑ i ∈ A, _) + (∑ i ∈ B, _) = _ at split
  change (∑ i ∈ I, 1/(3*(f i:ℚ))) ≤ _
  rw [←split]
  unfold budget
  rw [pow_succ (1/2:ℚ)]
  linarith only [e,l]

end FiniteDistortion
