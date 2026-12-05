import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2.R2.H1.lean of this repository (Apache 2.0), adapted to this identical step.
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2.H1 := by
  intro n hn
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmul : 2 ^ padicValNat 2 n * ordCompl[2] n = n := by
    rw [← hfac]
    exact Nat.ordProj_mul_ordCompl_eq_self n 2
  have hndvd : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hne
  have hodd : Odd (ordCompl[2] n) := Nat.odd_iff.mpr (by omega)
  exact ⟨hmul.symm, hodd⟩
