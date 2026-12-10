import Mathlib

/-! Closed declaration copied from the registered reduction, with no change to its body. -/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1

def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ (M W c k1 : ℕ) (w0 : List ℕ),
      0 < M ∧ M % 2 = 1 ∧ 1 ≤ W ∧ 0 < c ∧ W ≤ k1 ∧
      w0.foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
        if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
        then ((3 * acc.1 + 1) / 2 ^ e, true)
        else (0, false)) (M, true) = (b, true) ∧
      ∀ j : ℕ, k1 ≤ j →
        ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
          (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
            (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
              if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
              then ((3 * acc.1 + 1) / 2 ^ e, true)
              else (0, false)) (m, true) = (M, true)) ∧
          (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1
