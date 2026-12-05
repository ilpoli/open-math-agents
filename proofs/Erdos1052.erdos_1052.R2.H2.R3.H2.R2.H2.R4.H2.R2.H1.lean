import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R2.H1
-- a >= 5 makes b even, so no prime of S is 2. Every p in S is odd, so 1+p is even and each
-- term of the sum is at least 1, which gives the card bound. For the covering claim, p divides
-- the product of S, hence the product u * prod(1+q), hence u or some 1+q; q is not p, and
-- as p is odd it divides the odd part of 1+q.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R2.H1 := by
  intro c a S hc ha hS b u h1 h2
  have hb : b = 2 ^ a * c := rfl
  have h2b : 2 ∣ b := by
    rw [hb]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hS2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h
    apply (hS p hp).2
    rw [h]
    exact h2b
  have hv : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hodd : Odd p := (hS p hp).1.odd_of_ne_two (hS2 p hp)
    have hev : 2 ∣ 1 + p := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hev
  refine ⟨?_, ?_⟩
  · have hle : ∑ p ∈ S, 1 ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
      Finset.sum_le_sum hv
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  · intro p hp
    have hpp : p.Prime := (hS p hp).1
    have hdiv : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hp
    have hdiv2 : p ∣ u * ∏ q ∈ S, (1 + q) := by
      rw [h1]
      exact Dvd.dvd.mul_left hdiv _
    rcases (Nat.Prime.dvd_mul hpp).mp hdiv2 with h | h
    · exact Or.inl h
    · right
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
      refine ⟨q, hq, ?_, ?_⟩
      · intro hqp
        rw [hqp] at hpq
        have h1p : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp hpq
        exact hpp.one_lt.ne' (Nat.dvd_one.mp h1p)
      · have hcop : Nat.Coprime p (2 ^ (1 + q).factorization 2) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp Nat.prime_two).mpr (hS2 p hp))
        have hmul : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
          Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
        rw [← hmul] at hpq
        exact hcop.dvd_of_dvd_mul_left hpq
