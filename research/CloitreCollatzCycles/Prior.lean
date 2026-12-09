import Mathlib
import OMAStatements.S_oeis_a078466

/- The signed coordinates and their energy are from @anywheredoor's A078466
   desk notes of December 1, 2026. A state (b,d) encodes the second member
   of an odd pair and its positive odd half-gap. -/
namespace A078466ShortReturns

structure Jump (q : ℤ) (u v : ℤ × ℤ) : Prop where
  gap : |u.1-u.2| = q*v.2
  second : v.1 = u.2+(2*q-4)*v.2

def Standard (u : ℤ × ℤ) : Prop := u.1=5*u.2

private def energy (u : ℤ × ℤ) : ℤ := u.2+|u.1-u.2|

theorem energy_high_formula {q : ℤ} {u v : ℤ × ℤ}
    (j : Jump q u v) (hq : 4 ≤ q) (hu : 0 ≤ u.2) (hv : 0 ≤ v.2) :
    energy v-energy u=(q-4)*v.2 := by
  have positive : 0 ≤ v.1-v.2 := by
    nlinarith [j.second,mul_nonneg (show 0 ≤ 2*q-5 by omega) hv]
  simp only [energy,j.gap,abs_of_nonneg positive]
  linarith [j.second]

end A078466ShortReturns
