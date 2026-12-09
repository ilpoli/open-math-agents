import Table
import Classification
import Height

namespace CloitreReturns
open A078466ShortReturns OMA.S_oeis_a078466

theorem five_returns {u v w x y} (a : Edge u v) (b : Edge v w)
    (c : Edge w x) (d : Edge x y) (e : Edge y u)
    (hu : 0 < u.1 ∧ 0 < u.2) (hv : 0 < v.1 ∧ 0 < v.2) (hw : 0 < w.1 ∧ 0 < w.2)
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) : Standard u :=
  five_returns_of_table finite_table a b c d e hu hv hw hx hy

/-- At a positive coprime odd pair, the standard ratio gives the original
    transition to (5,1), on the four-term cycle. -/
theorem raw_step {a b d : ℕ} (ha : a%2=1) (hb : b%2=1) (cop : a.Coprime b)
    (gap_eq : 2*d=max a b-min a b) (h : Standard (b,d)) : b=5 ∧ step a b=1 := by
  change (b:ℤ)=5*(d:ℤ) at h
  have bd : b=5*d := by exact_mod_cast h
  have dd : d ∣ a := by
    rcases le_total a b with side|side
    · rw [max_eq_right side,min_eq_left side] at gap_eq
      exact ⟨3,by omega⟩
    · rw [max_eq_left side,min_eq_right side] at gap_eq
      exact ⟨7,by omega⟩
  have one : d=1 := Nat.gcd_eq_one_iff.mp cop d dd ⟨5,by omega⟩
  have even : (a+b)%2 ≠ 1 := by omega
  simp [step,even,← gap_eq,one] 
  omega

end CloitreReturns
#print axioms CloitreReturns.five_returns
#print axioms CloitreReturns.raw_step
#print axioms CloitreReturns.frequency
