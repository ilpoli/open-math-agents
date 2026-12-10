import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

/-! Repeated return times in the polynomial cycle-minimum criterion. -/

namespace CycleRepetition
open CollatzConjecture Function
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

/-- At least one odd departure per return to an odd starting point. -/
theorem count_laps {n k : ℕ} (hk : 0 < k) (ret : collatzStep^[k] n=n)
    (odd : n%2=1) (r : ℕ) :
    r ≤ ((Finset.range (r*k)).filter (fun i => collatzStep^[i] n%2=1)).card := by
  have per : IsPeriodicPt collatzStep k n := ret
  conv_lhs => rw [← Finset.card_range r]
  apply Finset.card_le_card_of_injOn (fun i => i*k)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hi) hk),by rw [(per.const_mul i).eq,odd]⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right hk eq

private theorem no_minimum (hyp : H2) {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (ret : collatzStep^[k] n=n) (mn : ∀ i, n ≤ collatzStep^[i] n) : False := by
  have odd : n%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one n with ev|h
    · have h := mn 1
      rw [iterate_one,collatzStep_even ev] at h
      omega
    · exact h
  have per : IsPeriodicPt collatzStep k n := ret
  have lower := count_laps hk ret odd n
  apply hyp n (n*k) hn (Nat.mul_pos (by omega) hk) (per.const_mul n).eq mn
  let o := ((Finset.range (n*k)).filter (fun i => collatzStep^[i] n%2=1)).card
  change n ≤ 2^100*o^21
  calc
    n ≤ o := lower
    _ ≤ o^21 := Nat.le_self_pow (by decide : 21 ≠ 0) o
    _ ≤ 2^100*o^21 := Nat.le_mul_of_pos_left _ (by positivity)

/-- The polynomially restricted sibling is precisely the unrestricted cycle-exclusion problem. -/
theorem polynomial_iff_cycle_exclusion :
    H2 ↔ OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  constructor
  · intro hyp n k hn hk ret
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image (Finset.range k) (fun j => collatzStep^[j] n)
      (show (Finset.range k).Nonempty from ⟨0,Finset.mem_range.mpr hk⟩)
    let m := collatzStep^[i] n
    have low (j : ℕ) : m ≤ collatzStep^[j] n := by
      rw [iter_mod ret j]
      exact least _ (Finset.mem_range.mpr (Nat.mod_lt _ hk))
    have mr : collatzStep^[k] m=m := by
      dsimp [m]
      rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,ret]
    have mm (j : ℕ) : m ≤ collatzStep^[j] m := by
      change m ≤ collatzStep^[j] (collatzStep^[i] n)
      rw [←iterate_add_apply]
      exact low _
    have mp : 0 < m := iterate_pos hn i
    have one : m=1 := by
      by_contra h
      exact no_minimum hyp (by omega) hk mr mm
    have back : collatzStep^[k-i] m=n := by
      change collatzStep^[k-i] (collatzStep^[i] n)=n
      rw [←iterate_add_apply,Nat.sub_add_cancel (Finset.mem_range.mp hi).le,ret]
    rw [one] at back
    simpa only [back] using orbit_one (k-i)
  · intro hyp n k hn hk ret mn _
    rcases hyp n k (by omega) hk ret with h|h|h
    · omega
    · subst n; have h := mn 1; norm_num [collatzStep] at h
    · subst n; have h := mn 1; norm_num [collatzStep] at h

#print axioms count_laps
#print axioms polynomial_iff_cycle_exclusion
end CycleRepetition
