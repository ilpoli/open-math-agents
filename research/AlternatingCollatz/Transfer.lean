import Fixed
import Bound

namespace Alternation
open OMA.S_oeis_a264811 OMA.S_oeis_a265221

theorem finite_transfer (n : ℕ) (hn : 0 < n) (h : oddPart (5*oddPart n+1) ≤ 10000) :
    Repeats T n := (five_to_three n hn).mpr (A264811W.main _
      (halve_to_odd _ (by omega) false).choose_spec.2 h)

theorem oddPart_le_half {n : ℕ} (hn : 0 < n) (he : Even n) : 2*oddPart n ≤ n := by
  obtain ⟨a,ea,ou⟩ := odd_decomp n hn
  have ha : 1 ≤ a := by
    by_contra! h
    have e : a=0 := by omega
    rw [e,pow_zero,one_mul] at ea
    rw [ea] at he
    exact (Nat.not_even_iff_odd.mpr ou) he
  have hh : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  exact (Nat.mul_le_mul_right (oddPart n) hh).trans_eq ea.symm

theorem small_odd_part (n : ℕ) (hn : 0 < n) (h : oddPart n ≤ 3999) : Repeats T n := by
  apply finite_transfer n hn
  obtain ⟨_,_,⟨j,hj⟩⟩ := odd_decomp n hn
  have hEven : Even (5*oddPart n+1) := ⟨5*j+3,by omega⟩
  have := oddPart_le_half (by omega) hEven
  omega

theorem same_odd_part (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (e : oddPart n = oddPart m) :
    Repeats T n ↔ Repeats T m := by rw [five_to_three n hn,five_to_three m hm,e]

theorem finite_inverse_transfer (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ 10000)
    (e : oddPart n = oddPart (3*oddPart m+1)) : Repeats T n :=
  (same_odd_part n _ hn (by omega) e).mpr ((three_to_five m hm).mp (A264811W.main _ hm h))

theorem open_tail_equivalent : OMA.R_oeis_a264811_R1.H2 ↔ (type_of% @OMA.S_oeis_a265221.main) := by
  constructor
  · intro ht
    exact roots_equivalent.mpr (OMA.R_oeis_a264811_R1.main A264811W.main ht)
  · intro h n hn
    exact roots_equivalent.mp h n (by omega)

#print axioms finite_transfer
#print axioms small_odd_part
#print axioms finite_inverse_transfer
#print axioms open_tail_equivalent
end Alternation
