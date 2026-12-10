import Prefix
/-! Ordinary Collatz cycle minima, using the cycle count argument of @aaddbda. -/
namespace CycleLogBound
open CollatzConjecture Function OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3
theorem cycle_counts {m k : ℕ} (hmgt : 1 < m) (hk : 0 < k)
    (hmcyc : collatzStep^[k] m = m) (hmall : ∀ i, m ≤ collatzStep^[i] m) :
    2 ≤ oddSteps m k ∧ 3^(oddSteps m k) < 2^(evenSteps m k) := by
  have hmpos : 0 < m := by omega
  let o : ℕ → ℕ := fun t =>
    ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
  let e : ℕ → ℕ := fun t =>
    ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card
  have hcount : ∀ t, o t + e t = t := by
    intro t
    induction t with
    | zero => simp [o, e]
    | succ t ih =>
      rcases Nat.mod_two_eq_zero_or_one (collatzStep^[t] m) with hp | hp
      · have ho_succ : o (t + 1) = o t := by
          dsimp [o]
          rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
        have he_succ : e (t + 1) = e t + 1 := by
          dsimp [e]
          rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
            Finset.card_insert_of_notMem (by simp)]
        omega
      · have ho_succ : o (t + 1) = o t + 1 := by
          dsimp [o]
          rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
            Finset.card_insert_of_notMem (by simp)]
        have he_succ : e (t + 1) = e t := by
          dsimp [e]
          rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
        omega
  have hupper (t : ℕ) : 2^(e t)*m^(o t)*collatzStep^[t] m ≤ (3*m+1)^(o t)*m := upper_product m t (fun i _ => hmall i)
  have hlower : ∀ t, 3 ^ (o t) * m ≤ 2 ^ (e t) * collatzStep^[t] m := by
    intro t
    induction t with
    | zero => simp [o, e]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.mod_two_eq_zero_or_one (collatzStep^[t] m) with hp | hp
      · have ho_succ : o (t + 1) = o t := by
          dsimp [o]
          rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
        have he_succ : e (t + 1) = e t + 1 := by
          dsimp [e]
          rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
            Finset.card_insert_of_notMem (by simp)]
        have hstep : collatzStep (collatzStep^[t] m) = collatzStep^[t] m / 2 :=
          collatzStep_even hp
        have hdiv : 2 * (collatzStep^[t] m / 2) = collatzStep^[t] m := by omega
        rw [ho_succ, he_succ, hstep, pow_succ]
        calc
          3 ^ o t * m ≤ 2 ^ e t * collatzStep^[t] m := ih
          _ = 2 ^ e t * (2 * (collatzStep^[t] m / 2)) := by rw [hdiv]
          _ = 2 ^ e t * 2 * (collatzStep^[t] m / 2) := by ring
      · have ho_succ : o (t + 1) = o t + 1 := by
          dsimp [o]
          rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
            Finset.card_insert_of_notMem (by simp)]
        have he_succ : e (t + 1) = e t := by
          dsimp [e]
          rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
        have hstep : collatzStep (collatzStep^[t] m) = 3 * collatzStep^[t] m + 1 :=
          collatzStep_odd hp
        rw [ho_succ, he_succ, hstep, pow_succ]
        calc
          3 ^ o t * 3 * m = 3 * (3 ^ o t * m) := by ring
          _ ≤ 3 * (2 ^ e t * collatzStep^[t] m) := Nat.mul_le_mul_left _ ih
          _ = 2 ^ e t * (3 * collatzStep^[t] m) := by ring
          _ ≤ 2 ^ e t * (3 * collatzStep^[t] m + 1) := Nat.mul_le_mul_left _ (by omega)
  have ho := hcount k
  have ho0 : o k ≠ 0 := by
    intro hoz
    have hs := hupper k
    rw [hmcyc, hoz] at hs
    have hek : e k = k := by omega
    rw [hek] at hs
    simp at hs
    have hp2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega : k ≠ 0)
    nlinarith [hmpos]
  have ho1 : o k ≠ 1 := by
    intro hoeq
    have hlow := hlower k
    rw [hmcyc, hoeq] at hlow
    have hup := hupper k
    rw [hmcyc, hoeq] at hup
    have hB : 2 ^ (e k) * m ≤ 3 * m + 1 := by nlinarith [hup, hmpos]
    have : m ≤ 1 := by
      by_cases he0 : e k = 0
      · rw [he0] at hlow
        norm_num at hlow
        omega
      · by_cases he1 : e k = 1
        · rw [he1] at hlow
          norm_num at hlow
          omega
        · have he2 : 2 ≤ e k := by omega
          have hp2 : 4 ≤ 2 ^ (e k) := by
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (e k) := Nat.pow_le_pow_right (by omega) he2
          nlinarith [hB, hp2, hmpos]
    omega
  have ho2 : 2 ≤ o k := by omega
  have h3lt2 : 3 ^ (o k) < 2 ^ (e k) := by
    have hs := hlower k
    rw [hmcyc] at hs
    have hweak : 3 ^ (o k) ≤ 2 ^ (e k) := Nat.le_of_mul_le_mul_right hs hmpos
    by_contra hnot
    have hepos : 0 < e k := by
      by_contra hz
      have hez : e k = 0 := by omega
      rw [hez] at hweak
      have hpow : 1 < 3 ^ (o k) :=
        calc
          1 < 3 ^ 2 := by decide
          _ ≤ 3 ^ (o k) := Nat.pow_le_pow_right (by decide) ho2
      omega
    have hmod3 : 3 ^ (o k) % 2 = 1 := by simp [Nat.pow_mod]
    have hmod2 : 2 ^ (e k) % 2 = 0 := by simp [Nat.pow_mod, hepos.ne']
    have heq : 3 ^ (o k) = 2 ^ (e k) := by omega
    rw [heq] at hmod3
    omega

  exact ⟨ho2,h3lt2⟩

theorem cycle_minimum {m k : ℕ} (hmgt : 1 < m) (hk : 0 < k)
    (hmcyc : collatzStep^[k] m = m) (hmall : ∀ i, m ≤ collatzStep^[i] m) :
    3*m ≤ 2^79 * (oddSteps m k)^17 := by
  obtain ⟨ho,hc⟩ := cycle_counts hmgt hk hmcyc hmall
  exact prefix_minimum (by omega) (fun i _ => hmall i) ho hc
theorem cycle_sibling_iff : H2 ↔ OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  constructor
  · exact main registry_gap
  · intro noCycles n k hn hk cycle least
    intro _
    rcases noCycles n k (by omega) hk cycle with h | h | h
    · omega
    · subst n
      have hh := least 1
      change 2 ≤ 1 at hh
      omega
    · subst n
      have hh := least 2
      change 4 ≤ 1 at hh
      omega
#print axioms cycle_minimum
#print axioms cycle_sibling_iff
end CycleLogBound
