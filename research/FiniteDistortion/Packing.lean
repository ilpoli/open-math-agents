import Mathlib

/-! Uniform reciprocal bounds on finite simple Collatz paths. The parity packing and shell estimate reuse ReciprocalTail and SlopeBound from the earlier Collatz research. -/

namespace FiniteDistortion
open Function

def shortcut (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + oddCount k (shortcut n)

theorem oddCount_add (p H m : ℕ) :
    oddCount (p+H) m = oddCount p m + oddCount H ((shortcut^[p]) m) := by
  induction p generalizing m with
  | zero => simp [oddCount]
  | succ p ih =>
    rw [Nat.succ_add, oddCount, ih, oddCount, iterate_succ_apply, Nat.add_assoc]

theorem oddCount_le_clock (k n : ℕ) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [oddCount]
    have := ih (shortcut n)
    split <;> omega

theorem shortcut_dyadic_shift_with_count (k n u : ℕ) :
    (shortcut^[k]) (n + 2 ^ k * u) = (shortcut^[k]) n + 3 ^ oddCount k n * u ∧
    oddCount k (n + 2 ^ k * u) = oddCount k n := by
  induction k generalizing n u with
  | zero => simp [oddCount]
  | succ k ih =>
    have hpad : (2 : ℕ) ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [pow_succ]; ring
    have hparity : (n + 2 ^ (k + 1) * u) % 2 = n % 2 := by rw [hpad]; omega
    simp only [iterate_succ_apply, oddCount, hparity]
    by_cases he : n % 2 = 0
    · have hstep : shortcut (n + 2 ^ (k + 1) * u) = shortcut n + 2 ^ k * u := by
        unfold shortcut
        rw [hparity]
        simp only [he, ite_true, hpad]
        omega
      simpa only [hstep, he, ite_true, zero_add] using ih (shortcut n) u
    · have hstep : shortcut (n + 2 ^ (k + 1) * u) = shortcut n + 2 ^ k * (3 * u) := by
        unfold shortcut
        rw [hparity]
        simp only [he, ite_false, hpad]
        rw [show (2 : ℕ) ^ k * (3 * u) = 3 * (2 ^ k * u) by ring]
        omega
      obtain ⟨hvalue, hcount⟩ := ih (shortcut n) (3 * u)
      simp only [hstep, he, ite_false, hcount]
      constructor
      · rw [hvalue, pow_add, pow_one]
        ring
      · trivial

theorem affine_remainder_upper (k n : ℕ) :
    2^k*((shortcut^[k]) n+1)≤3^(oddCount k n)*n+2^(k-oddCount k n)*3^(oddCount k n) := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    let a := oddCount k (shortcut n)
    let A := 3^a
    let E := 2^(k-a)
    let y := (shortcut^[k]) (shortcut n)
    have h := ih (shortcut n)
    change 2^k*(y+1)≤A*shortcut n+E*A at h
    have ak : a≤k := oddCount_le_clock ..
    rw [iterate_succ_apply,pow_succ]
    by_cases e : n%2=0
    · have c : oddCount (k+1) n=a := by simp [oddCount,e,a]
      have eq : 2*shortcut n=n := by simp [shortcut,e]; omega
      rw [c,show k+1-a=k-a+1 by omega,pow_succ]
      change 2^k*2*(y+1)≤A*n+E*2*A
      nlinarith only [h,congrArg (fun x ↦ A*x) eq]
    · have c : oddCount (k+1) n=a+1 := by simp [oddCount,e,a,Nat.add_comm]
      have eq : 2*shortcut n=3*n+1 := by simp [shortcut,e]; omega
      have atLeast : A≤E*A := Nat.le_mul_of_pos_left A (by dsimp [E]; positivity)
      rw [c,pow_succ,show k+1-(a+1)=k-a by omega]
      change 2^k*2*(y+1)≤A*3*n+E*(A*3)
      nlinarith only [h,atLeast,congrArg (fun x ↦ A*x) eq]

theorem odd_weight_sum (k : ℕ) :
    ∑ n ∈ Finset.range (2^k), 2^(oddCount k n) = 3^k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have pair (n : ℕ) : 2^oddCount (k+1) n + 2^oddCount (k+1) (2^k+n) =
        3*2^oddCount k n := by
      have shift := shortcut_dyadic_shift_with_count k n 1
      simp only [mul_one,Nat.add_comm n (2^k)] at shift
      have parity : 3^oddCount k n % 2 = 1 := by simp [Nat.pow_mod]
      rw [oddCount_add,oddCount_add,shift.1,shift.2]
      simp only [oddCount,Nat.add_zero]
      by_cases h : (shortcut^[k]) n%2=0
      · simp [h,show ((shortcut^[k]) n+3^oddCount k n)%2≠0 by omega,pow_succ]; omega
      · simp [h,show ((shortcut^[k]) n+3^oddCount k n)%2=0 by omega,pow_succ]; omega
    rw [pow_succ 2, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    simp only [pair]
    rw [← Finset.mul_sum,ih,pow_succ,Nat.mul_comm 3]

theorem reciprocal_packing {m : ℕ} {S : Finset ℕ}
    (size : ∀ n ∈ S, n<32^m) (inj : Set.InjOn (shortcut^[5*m]) S) :
    8^m*S.card ≤ 3*243^m := by
  let k := 5*m
  let low := S.filter (fun n ↦ oddCount k n < 3*m)
  let high := S.filter (fun n ↦ ¬ oddCount k n < 3*m)
  have width : 2^k=32^m := by dsimp [k]; rw [pow_mul]; norm_num
  have endpoint : Set.MapsTo (shortcut^[k]) low (Finset.range (2*27^m)) := by
    intro n hn
    obtain ⟨mem,weight⟩ := Finset.mem_filter.mp hn
    have small : n<2^k := width ▸ size n mem
    have growth := affine_remainder_upper k n
    have remainder := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le k (oddCount k n))
    have cap : 3^oddCount k n ≤ 27^m := by
      calc _ ≤ 3^(3*m) := Nat.pow_le_pow_right (by decide) weight.le
           _ = _ := by rw [pow_mul]; norm_num
    apply Finset.mem_range.mpr
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    have e := Nat.mul_le_mul_right (3^oddCount k n) remainder
    have b := Nat.mul_lt_mul_of_pos_left small (by positivity : 0<3^oddCount k n)
    have c := Nat.mul_le_mul_left (2^k) cap
    nlinarith only [growth,e,b,c,Nat.zero_le (2^k)]
  have lc : low.card ≤ 2*27^m := by
    simpa using Finset.card_le_card_of_injOn (shortcut^[k]) endpoint
      (inj.mono (Finset.filter_subset _ _))
  have hw : ∀ n ∈ high, 8^m ≤ 2^oddCount k n := by
    intro n hn
    have le : 3*m ≤ oddCount k n := Nat.le_of_not_gt (Finset.mem_filter.mp hn).2
    calc _ = 2^(3*m) := by rw [pow_mul]; norm_num
         _ ≤ _ := Nat.pow_le_pow_right (by decide) le
  have hc : 8^m*high.card ≤ 243^m := by
    calc _ = ∑ _n ∈ high, 8^m := by simp [Nat.mul_comm]
         _ ≤ ∑ n ∈ high, 2^oddCount k n := Finset.sum_le_sum hw
         _ ≤ ∑ n ∈ Finset.range (2^k), 2^oddCount k n := by
           apply Finset.sum_le_sum_of_subset
           intro n hn
           exact Finset.mem_range.mpr (width ▸ size n (Finset.mem_filter.mp hn).1)
         _ = _ := by rw [odd_weight_sum]; dsimp [k]; rw [pow_mul]; norm_num
  have cards : low.card+high.card=S.card := Finset.card_filter_add_card_filter_not ..
  have l := Nat.mul_le_mul_left (8^m) lc
  have p : 8^m*27^m ≤ 243^m := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  rw [← cards,Nat.mul_add]
  nlinarith only [l,p,hc]

def chargeBudget (K : ℕ) : ℚ := (7776/13)*(243/256:ℚ)^K

theorem shell_charge {S : Finset ℕ} {m : ℕ}
    (floor : ∀ x ∈ S, 32^m≤x) (cap : ∀ x ∈ S, x<32^(m+1))
    (inj : Set.InjOn (shortcut^[5*(m+1)]) S) :
    ∑ x ∈ S, 1/(3*(x:ℚ)) ≤ chargeBudget m-chargeBudget (m+1) := by
  have cnt := reciprocal_packing cap inj
  have q : (8:ℚ)^(m+1)*S.card ≤ 3*243^(m+1) := by exact_mod_cast cnt
  calc _ ≤ ∑ _x ∈ S, 1/(3*(32:ℚ)^m) := by
         apply Finset.sum_le_sum
         intro x hx
         apply one_div_le_one_div_of_le (by positivity)
         gcongr
         exact_mod_cast floor x hx
       _ = (S.card:ℚ)/(3*32^m) := by simp [div_eq_mul_inv]
       _ ≤ _ := by
         apply (div_le_iff₀ (by positivity)).mpr
         apply le_of_mul_le_mul_right (a := (8:ℚ)^(m+1)) _ (by positivity)
         calc _ ≤ 3*(243:ℚ)^(m+1) := by simpa [mul_comm] using q
              _ = _ := by
                unfold chargeBudget
                rw [pow_succ (243/256:ℚ),div_pow,pow_succ 8,pow_succ 243,
                  show (256:ℚ)^m=32^m*8^m by rw [← mul_pow]; norm_num]
                field_simp
                ring

end FiniteDistortion
