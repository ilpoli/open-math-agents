import Phase

namespace Alternation
open OMA.S_oeis_a265221

theorem odd_decomp (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, n = 2^a * oddPart n ∧ Odd (oddPart n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨a,ha,ho⟩ := ih (n/2) (by omega) (by omega)
      have ep : oddPart n = oddPart (n/2) := by rw [oddPart]; simp [he,Nat.ne_of_gt hn]
      exact ⟨a+1,by rw [ep,pow_succ]; nlinarith [show n = 2*(n/2) by omega],ep ▸ ho⟩
    · have ep : oddPart n = n := by rw [oddPart]; simp [he]
      exact ⟨0,by simp [ep],by rw [ep,Nat.odd_iff]; omega⟩

theorem fixed_iff (n : ℕ) :
    T n = n ↔ n = 22 ∨ n = 28 ∨ n = 40 := by
  constructor
  · intro hn
    by_cases hz : n = 0
    · subst n; exact False.elim ((by decide +kernel : T 0 ≠ 0) hn)
    let u := oddPart n
    let v := oddPart (5*u+1)
    obtain ⟨a,ea,ou⟩ := odd_decomp n (by omega)
    obtain ⟨b,eb,ov⟩ := odd_decomp (5*u+1) (by omega)
    change n = 2^a * u at ea
    change 5*u+1 = 2^b * v at eb
    change 3*v+1 = n at hn
    change Odd u at ou
    change Odd v at ov
    obtain ⟨i,hi⟩ := ou
    obtain ⟨j,hj⟩ := ov
    have hu : 1 ≤ u := by omega
    have ha : 1 ≤ a := by
      by_contra! h
      have : a = 0 := by omega
      simp only [this,pow_zero,one_mul] at ea
      omega
    have hb : 1 ≤ b := by
      by_contra! h
      have : b = 0 := by omega
      simp only [this,pow_zero,one_mul] at eb
      omega
    have bound : 2^(a+b)*u ≤ 24*u := by
      rw [pow_add]
      calc 2^a*2^b*u = 2^b*n := by rw [ea]; ring
           _ = 3*(5*u+1)+2^b := by rw [← hn,eb]; ring
           _ ≤ 24*u := by nlinarith [show 1 ≤ v by omega, Nat.mul_le_mul_left (2^b) (show 1 ≤ v by omega)]
    have expb : a+b < 5 := by
      by_contra! h
      have hp : (32 : ℕ) ≤ 2^(a+b) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      nlinarith [Nat.mul_le_mul_right u hp]
    have ha' : a ≤ 3 := by omega
    have hb' : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at ea eb expb <;> omega
  · rintro (rfl | rfl | rfl) <;> decide +kernel

#print axioms fixed_iff
end Alternation
