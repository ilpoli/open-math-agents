import Octave
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

/-! A bounded ordinary-step consequence of escape from an octave of odd states. -/

open CollatzConjecture Function
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

namespace CollatzOctave

/-- Within 6d+4 ordinary steps an odd start above one descends or visits an odd
value at least twice its start. The integer d may be any one satisfying n ≤ 3^d. -/
theorem descent_or_double {n d : ℕ} (hn : 1<n) (ho : n%2=1) (hd : n ≤ 3^d) :
    ∃ t ≤ 3*(2*d+1)+1, collatzStep^[t] n < n ∨
      (2*n ≤ collatzStep^[t] n ∧ (collatzStep^[t] n)%2 = 1) := by
  classical
  by_contra! hstay
  choose e y eq odd using (fun m : ℕ => exists_two_pow_mul_odd (3*m+1) (by omega))
  let x (j : ℕ) := y^[j] n
  let clock (j : ℕ) := ∑ k ∈ Finset.range j, (e (x k)+1)
  have nx (j) : x (j+1) = y (x j) := iterate_succ_apply' ..
  have ox (j) : x j % 2 = 1 := by cases j with
    | zero => exact ho
    | succ k => rw [nx]; exact odd (x k)
  have pos (j) : 0 < e (x j) := by
    by_contra! hz
    have H := eq (x j)
    rw [show e (x j)=0 by omega,pow_zero,one_mul] at H
    have := ox j
    have := odd (x j)
    omega
  have time (j) : collatzStep^[clock j] n = x j := by
    induction j with
    | zero => simp [clock,x]
    | succ j ih =>
      have add : clock (j+1)=clock j+(e (x j)+1) := Finset.sum_range_succ _ _
      rw [add,Nat.add_comm,iterate_add_apply,ih,nx]
      exact collatz_syracuse_step (ox j) (eq (x j))
  have safe (j) (hj : j ≤ 2*d+1) : clock j ≤ 3*j ∧ InBand n (x j) := by
    induction j with
    | zero => simp [clock,x,InBand]; omega
    | succ j ih =>
      obtain ⟨hc,lo,hi⟩ := ih (by omega)
      have small : e (x j) ≤ 2 := by
        by_contra! he
        let w := 2^(e (x j)-3)*y (x j)
        have eq8 : 3*x j+1 = 2^3*w := by
          calc
            _ = 2^(e (x j))*y (x j) := eq _
            _ = _ := by unfold w; rw [←Nat.mul_assoc,←pow_add,show 3+(e (x j)-3)=e (x j) by omega]
        have at4 : collatzStep^[4+clock j] n = w := by
          rw [iterate_add_apply,time]
          exact collatz_syracuse_step (v:=3) (ox j) eq8
        have lb := (hstay (4+clock j) (by omega)).1
        rw [at4] at lb
        norm_num at eq8
        omega
      have inc : clock (j+1)=clock j+(e (x j)+1) := Finset.sum_range_succ _ _
      have bound : clock (j+1) ≤ 3*(j+1) := by omega
      have H := hstay (clock (j+1)) (by omega)
      rw [time] at H
      have od := ox (j+1)
      exact ⟨bound,H.1,by by_contra! hh; exact (H.2 hh) od⟩
  obtain ⟨j,hj,hout⟩ := octave_escape hn hd (x:=x) (e:=fun j => e (x j))
    (fun j _ => ⟨pos j, by rw [nx]; exact eq _⟩)
  obtain ⟨_,lo,hi⟩ := safe j hj
  omega

#print axioms descent_or_double
end CollatzOctave
