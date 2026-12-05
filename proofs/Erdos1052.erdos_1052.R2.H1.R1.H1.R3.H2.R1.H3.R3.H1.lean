import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R3
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R1.H3.R3.H1`

Modulo-three dichotomy for `1 + p ^ e`, both halves from `2 ^ e % 3`. Write the exponent: `Even e` makes
`2 ^ e = 4 ^ k`, so `2 ^ e % 3 = 1`; `Odd e` makes `2 ^ e = 4 ^ k * 2`, so `2 ^ e % 3 = 2`. Then
`p ^ e % 3 = (p % 3) ^ e % 3` (`Nat.pow_mod`) turns the hypothesis on `p % 3` into the residue of `p ^ e`,
and `omega` finishes `(1 + p ^ e) % 3`, which is `Nat.dvd_iff_mod_eq_zero` in both directions.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R3.H1 := by
  intro p e
  have he2 : Even e → 2 ^ e % 3 = 1 := by
    intro hev
    obtain ⟨k, hk⟩ := hev
    have h2k : e = 2 * k := by omega
    rw [h2k, Nat.pow_mul, Nat.pow_mod]
    simp
  have ho2 : Odd e → 2 ^ e % 3 = 2 := by
    intro hod
    obtain ⟨k, hk⟩ := hod
    have h2k : e = 2 * k + 1 := by omega
    rw [h2k, Nat.pow_add, Nat.pow_one, Nat.mul_mod, Nat.pow_mul, Nat.pow_mod]
    simp
  refine ⟨fun ⟨h2, hod⟩ => ?_, fun hh => ?_⟩
  . rw [Nat.dvd_iff_mod_eq_zero]
    have key : p ^ e % 3 = 2 := by
      rw [Nat.pow_mod, h2, ho2 hod]
    omega
  . intro hd
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hd
    rcases hh with h1 | ⟨h2, hev⟩
    . have key : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, h1]
        simp
      omega
    . have key : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, h2, he2 hev]
      omega
