import ExactTarget

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4

def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ c0 k0 : ℕ, 0 < c0 ∧ 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
        (∀ m ∈ S, 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k ∧
          (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
            if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
            then ((3 * acc.1 + 1) / 2 ^ e, true)
            else (0, false)) (m, true) = (b, true)) ∧
        (1 : ℚ) ≤ (c0 : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1

def H1 : Prop :=
  ∀ (b M W c k1 : ℕ) (w0 : List ℕ),
    b % 6 = 5 → 0 < M → M % 2 = 1 → 1 ≤ W → 0 < c → W ≤ k1 →
    w0.foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
      if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
      then ((3 * acc.1 + 1) / 2 ^ e, true)
      else (0, false)) (M, true) = (b, true) →
    (∀ j : ℕ, k1 ≤ j →
      ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
        (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
          (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
            if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
            then ((3 * acc.1 + 1) / 2 ^ e, true)
            else (0, false)) (m, true) = (M, true)) ∧
        (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)) →
    ∃ c0 k0 : ℕ, 0 < c0 ∧ 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ (S' : Finset ℕ) (w' : ℕ → List ℕ),
        (∀ m ∈ S', 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k ∧
          (w' m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
            if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
            then ((3 * acc.1 + 1) / 2 ^ e, true)
            else (0, false)) (m, true) = (b, true)) ∧
        (1 : ℚ) ≤ (c0 : ℚ) * ∑ m ∈ S', ((3 ^ (w' m).length : ℕ) : ℚ) / ((2 ^ (w' m).sum : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H2 := by
  intro h1 h2 b hb5
  obtain ⟨M, W, c, k1, w0, hMpos, hModd, hW, hc, hk1, hw0, hwin⟩ := h2 b hb5
  exact h1 b M W c k1 w0 hb5 hMpos hModd hW hc hk1 hw0 hwin

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1
