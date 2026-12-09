import LTSReverse.Shevelev

/-! The generating-function method for first descent was proposed by
@tsalderton-source on the A261690 desk on November 30, 2026. Working at
returns to 1 modulo 3 gives three branches with polynomial 1+t+t^2. -/
namespace Shevelev
open Finset Function

def digit (v : ℕ) := if v%3=0 then 2 else if v%3=1 then 0 else 1

def exponent : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, v => digit v+exponent d (R v)

theorem one_step (v : ℕ) : 3*R v ≤ 2^digit v*v := by
  unfold R digit
  split_ifs <;> norm_num <;> omega

theorem affine_bound (d v : ℕ) : 3^d*R^[d] v ≤ 2^exponent d v*v := by
  induction d generalizing v with
  | zero => simp [exponent]
  | succ d ih =>
    rw [iterate_succ_apply,exponent,pow_succ, Nat.pow_add]
    calc
      3^d*3*R^[d] (R v) = 3*(3^d*R^[d] (R v)) := by ring
      _ ≤ 3*(2^exponent d (R v)*R v) := Nat.mul_le_mul_left 3 (ih (R v))
      _ = 2^exponent d (R v)*(3*R v) := by ring
      _ ≤ 2^exponent d (R v)*(2^digit v*v) := Nat.mul_le_mul_left _ (one_step v)
      _ = 2^digit v*2^exponent d (R v)*v := by ring

private def total (n : ℕ) (g : ℕ → ℕ) := ∑ t ∈ range n, g t

private theorem split3 (n : ℕ) (g : ℕ → ℕ) :
    total (3*n) g = total n (fun t => g (3*t)) + total n (fun t => g (3*t+1)) +
      total n (fun t => g (3*t+2)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    dsimp [total] at *
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ,sum_range_succ]
    omega

private theorem moment (d a s t : ℕ) (hs : s%3≠0) :
    total (3^d) (fun j => t^exponent d (a+s*j)) = (1+t+t^2)^d := by
  induction d generalizing a s with
  | zero => simp [total,exponent]
  | succ d ih =>
    have branch (z : ℕ) :
        total (3^d) (fun j => t^exponent (d+1) (z+3*(s*j))) =
          t^digit z*(1+t+t^2)^d := by
      have residue (j : ℕ) : (z+3*(s*j))%3=z%3 := by omega
      have eg (j : ℕ) : digit (z+3*(s*j))=digit z := by simp only [digit,residue]
      have slope (j : ℕ) : R (z+3*(s*j))=R z+(2^digit z*s)*j := by
        unfold R digit
        simp only [residue]
        split_ifs <;> norm_num <;> (first | omega | (simp only [Nat.mul_assoc]; omega))
      simp only [exponent,eg,slope,pow_add,total,←Finset.mul_sum]
      congr 1
      apply ih
      unfold digit; split_ifs <;> norm_num <;> omega
    rw [pow_succ',split3]
    have s0 (j : ℕ) : a+s*(3*j)=a+3*(s*j) := by ring
    have s1 (j : ℕ) : a+s*(3*j+1)=(a+s)+3*(s*j) := by ring
    have s2 (j : ℕ) : a+s*(3*j+2)=(a+2*s)+3*(s*j) := by ring
    simp only [s0,s1,s2,branch]
    have h1 : (a+s)%3=(a%3+s%3)%3 := Nat.add_mod _ _ _
    have h2 : (a+2*s)%3=(a%3+2*(s%3))%3 :=
      (Nat.mod_modEq a 3).symm.add ((Nat.mod_modEq s 3).symm.mul_left 2)
    unfold digit
    rw [h1,h2]
    have h := Nat.mod_lt a (by decide : 0<3)
    have h' := Nat.mod_lt s (by decide : 0<3)
    interval_cases a%3 <;> interval_cases s%3 <;> norm_num at * <;> ring

theorem cylinder_moment (d a s t : ℕ) (hs : s%3≠0) :
    ∑ j ∈ range (3^d), t^exponent d (a+s*j) = (1+t+t^2)^d := moment d a s t hs

end Shevelev
