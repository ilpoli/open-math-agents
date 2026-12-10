import Shell
import ThinShell
import PostComplete

open FiniteDistortion

theorem FiniteDistortion.Complete.odd_convergent_shells :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1.H2 :=
  ShellCount.odd_shell_one FiniteDistortion.Complete.weighted_shell

theorem FiniteDistortion.Complete.collatz_iff_thin_shells :
    (∀ n : ℕ, 0 < n → ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
      (∀ d K : ℕ, 0 < d → ∃ k ≥ K, d * (ThinShell.exceptions k).card < 2 ^ k) :=
  ThinShell.thin_shell_iff FiniteDistortion.Complete.weighted_shell

#print axioms FiniteDistortion.Complete.odd_convergent_shells
#print axioms FiniteDistortion.Complete.collatz_iff_thin_shells
