import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R3
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# Rotation tests for the least shortcut period

Two shortcut states below 2^b cannot take b identical branches unless
they coincide. In b steps each remains below 3^b, with bit length at
most 1 + floor(log_2(3^b)). H1 applies the resulting mismatch count to
every rotation of a primitive cycle, including shifts of small order.

The full-period discrepancy s controls the size of the two states at
offset j*h. The number of mismatches within the inspected interval
then controls its length. In particular one may test intervals shorter
than the period, starting at successive multiples of the shift.

H2 is an integer nondivisibility problem for the remaining binary words.
It uses only the first p bits of w. A is the usual affine offset of
Boehm and Sontacchi. The representative begins at a minimum. The
polynomial cutoff is applied at the least period, so repeating a
shorter cycle cannot change the cutoff.

Related work on rotation mismatches and shifts of small order
https://rstation.ai/problems/collatz/papers/218/v3
https://rstation.ai/problems/collatz/papers/250
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R3
open Function Finset CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3 (collatzStep_even collatzStep_odd)

def H1 : Prop :=
  let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
  ∀ m p : ℕ, 1 < m → 0 < p → T^[p] m = m → (∀ i, m ≤ collatzStep^[i] m) →
    (∀ h : ℕ, 0 < h → h < p → T^[h] m ≠ m) →
    let w := fun i : ℕ => T^[i] m % 2
    let u := ((range p).filter (fun i => w i = 1)).card
    3*m ≤ 2^79 * u^17 ∧
    ∀ h : ℕ, 0 < h → h < p →
      let R := fun a k : ℕ => ((range k).filter (fun i =>
        w ((a+i)%p) ≠ w ((a+i+h)%p))).card
      let s := R 0 p
      0 < s ∧ ∀ j L : ℕ, j < p → L ≤ p →
        L ≤ ∑ t ∈ range (R (j*h) L + 1),
          (fun b : ℕ => Nat.log 2 (3^b)+1)^[t] (Nat.log 2 m + 1 + 2*(j+1)*s)

def H2 : Prop :=
  ∀ (p : ℕ) (w : ℕ → ℕ), 0 < p → (∀ i < p, w i ≤ 1) → w 0 = 1 →
    let u := ((range p).filter (fun i => w i = 1)).card
    let A := (List.range p).foldl (fun (v i : ℕ) =>
      if w i = 1 then 3*v + 2^i else v) 0
    let D := 2^p - 3^u
    let m := A / D
    3^u < 2^p → 2 < m → 3*m ≤ 2^79 * u^17 →
    (∀ h : ℕ, 0 < h → h < p →
      let R := fun a k : ℕ => ((range k).filter (fun i =>
        w ((a+i)%p) ≠ w ((a+i+h)%p))).card
      let s := R 0 p
      0 < s ∧ ∀ j L : ℕ, j < p → L ≤ p →
        L ≤ ∑ t ∈ range (R (j*h) L + 1),
          (fun b : ℕ => Nat.log 2 (3^b)+1)^[t] (Nat.log 2 m + 1 + 2*(j+1)*s)) →
    ¬ D ∣ A

lemma extract (x k : ℕ) (last : collatzStep^[k] x % 2 = 1) :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    ∃ p : ℕ, (0 < k → 0 < p) ∧ T^[p] x = collatzStep^[k] x := by
  let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    cases k with
    | zero => exact ⟨0,id,rfl⟩
    | succ k =>
      rw [iterate_succ_apply] at last
      by_cases e : x%2=0
      · obtain ⟨p,_,ret⟩ := ih k (by omega) _ last
        refine ⟨p+1,fun _ => by omega,?_⟩
        have eq : T x = collatzStep x := by rw [collatzStep_even e]; simp [T,e]
        change T^[p+1] x = _
        rw [iterate_succ_apply,iterate_succ_apply collatzStep,eq,ret]
      · have d : x%2=1 := by omega
        have ev : collatzStep x % 2 = 0 := by rw [collatzStep_odd d]; omega
        cases k with
        | zero => exact (show False by change collatzStep x % 2 = 1 at last; omega).elim
        | succ k =>
          rw [iterate_succ_apply] at last
          obtain ⟨p,_,ret⟩ := ih k (by omega) _ last
          refine ⟨p+1,fun _ => by omega,?_⟩
          have eq : T x = collatzStep (collatzStep x) := by
            rw [collatzStep_even ev,collatzStep_odd d]; simp [T,e]
          change T^[p+1] x = _
          rw [iterate_succ_apply,iterate_succ_apply collatzStep,
            iterate_succ_apply collatzStep,eq,ret]

lemma affine (x k : ℕ) :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let w := fun i : ℕ => T^[i] x % 2
    let u := ((range k).filter (fun i => w i = 1)).card
    let A := (List.range k).foldl (fun (v i : ℕ) =>
      if w i = 1 then 3*v + 2^i else v) 0
    2^k*T^[k] x = 3^u*x + A := by
  let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
  let w := fun i : ℕ => T^[i] x % 2
  let u := fun k : ℕ => ((range k).filter (fun i => w i = 1)).card
  let A := fun k : ℕ => (List.range k).foldl (fun (v i : ℕ) =>
    if w i = 1 then 3*v + 2^i else v) 0
  change 2^k*T^[k] x = 3^(u k)*x + A k
  induction k with
  | zero => simp [u,A]
  | succ k ih =>
    have eu : u (k+1) = u k + if w k = 1 then 1 else 0 := by
      simp only [u,card_filter,sum_range_succ]
    have ea : A (k+1) = if w k = 1 then 3*A k+2^k else A k := by
      simp only [A,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [eu,ea,iterate_succ_apply',pow_succ,mul_assoc]
    by_cases h : w k = 1
    · have step : 2*T (T^[k] x) = 3*T^[k] x+1 := by
        change T^[k] x % 2 = 1 at h
        change 2*(if T^[k] x % 2=0 then T^[k] x/2 else (3*T^[k] x+1)/2) = _
        split <;> omega
      rw [step,if_pos h,if_pos h,pow_succ]
      nlinarith only [ih]
    · have step : 2*T (T^[k] x) = T^[k] x := by
        change T^[k] x % 2 ≠ 1 at h
        change 2*(if T^[k] x % 2=0 then T^[k] x/2 else (3*T^[k] x+1)/2) = _
        split <;> omega
      rw [step,if_neg h,if_neg h,Nat.add_zero,ih]

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3.H2 := by
  intro test exclude m k big pk close low _ _
  let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
  have odd : m%2=1 := by
    by_contra hn
    have := low 1
    rw [iterate_one,collatzStep_even (by omega : m%2=0)] at this
    omega
  obtain ⟨r,pr,ret⟩ := extract m k (by rw [close,odd])
  have ex : ∃ t : ℕ, 0<t ∧ T^[t] m=m := ⟨r,pr pk,ret.trans close⟩
  let p := Nat.find ex
  have cycle : 0 < p ∧ T^[p] m = m := Nat.find_spec ex
  have least (h : ℕ) (ph : 0 < h) (le : h < p) (e : T^[h] m=m) : False :=
    Nat.find_min ex le ⟨ph,e⟩
  obtain ⟨size,localTest⟩ := test m p big cycle.1 cycle.2 low least
  let w := fun i : ℕ => T^[i] m % 2
  let u := ((range p).filter (fun i => w i = 1)).card
  let A := (List.range p).foldl (fun (v i : ℕ) => if w i=1 then 3*v+2^i else v) 0
  have ar : 2^p*T^[p] m = 3^u*m+A := affine m p
  rw [cycle.2] at ar
  have small : 3^u < 2^p := by
    have le : 3^u ≤ 2^p := Nat.le_of_mul_le_mul_right (by omega : 3^u*m ≤ 2^p*m) (by omega)
    apply lt_of_le_of_ne le
    intro e
    have bad : 2 ∣ 3^u := e.symm ▸ dvd_pow_self 2 cycle.1.ne'
    exact (Odd.not_two_dvd_nat ((by decide : Odd (3:ℕ)).pow)) bad
  have eq : A = (2^p-3^u)*m := by rw [Nat.sub_mul]; omega
  have div : A/(2^p-3^u) = m := by rw [eq,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt small)]
  have check := exclude p w cycle.1 (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt (T^[i] m) (by decide : 0 < 2))) odd small
  change 2 < A/(2^p-3^u) → 3*(A/(2^p-3^u)) ≤ 2^79*u^17 → _ at check
  rw [div] at check
  exact check (by omega) size localTest ⟨m,eq⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R3
