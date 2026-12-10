import Mathlib

namespace CollatzConjecture

def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

end CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open CollatzConjecture Classical

lemma collatz_two_pow_mul (a : ℕ) : ∀ k : ℕ, collatzStep^[k] (2 ^ k * a) = a
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (k + 1) * a) := ⟨2 ^ k * a, by rw [pow_succ']; ring⟩
    have hstep : collatzStep (2 ^ (k + 1) * a) = 2 ^ k * a := by
      simp only [collatzStep, if_pos hev]
      rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by rw [pow_succ']; ring,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [hstep]
    exact collatz_two_pow_mul a k

lemma exists_two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ v m : ℕ, n = 2 ^ v * m ∧ m % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hmod : n % 2 = 0
    · obtain ⟨v, m, hEq, hm⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨v + 1, m, ?_, hm⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, n, by simp, by omega⟩

lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    rw [pow_succ']
    omega

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2
open CollatzConjecture Classical OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z

lemma collatz_syracuse_step {m v u : ℕ} (hm : m % 2 = 1) (heq : 3 * m + 1 = 2 ^ v * u) :
    collatzStep^[v + 1] m = u := by
  rw [Function.iterate_succ_apply]
  have hodd : ¬ Even m := by
    rw [Nat.even_iff]
    omega
  have hstep : collatzStep m = 3 * m + 1 := by simp [collatzStep, hodd]
  rw [hstep, heq]
  exact collatz_two_pow_mul u v

lemma card_tail_le (Y V : ℕ) :
    ((Finset.range Y).filter (fun m => 2 ^ V ∣ 3 * m + 1)).card ≤ 3 * Y / 2 ^ V + 1 := by
  let T := (Finset.range Y).filter (fun m => 2 ^ V ∣ 3 * m + 1)
  have hinj : Set.InjOn (fun m => (3 * m + 1) / 2 ^ V) (T : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    have hm1 : 2 ^ V * ((3 * m₁ + 1) / 2 ^ V) = 3 * m₁ + 1 := Nat.mul_div_cancel' h1
    have hm2 : 2 ^ V * ((3 * m₂ + 1) / 2 ^ V) = 3 * m₂ + 1 := Nat.mul_div_cancel' h2
    dsimp only at heq
    rw [heq] at hm1
    omega
  have hmaps : T.image (fun m => (3 * m + 1) / 2 ^ V) ⊆ Finset.range (3 * Y / 2 ^ V + 1) := by
    intro q hq
    obtain ⟨m, hmT, rfl⟩ := Finset.mem_image.mp hq
    have hmY : m < Y := Finset.mem_range.mp (Finset.mem_filter.mp hmT).1
    have hlt : 3 * m + 1 ≤ 3 * Y := by omega
    have hdiv : (3 * m + 1) / 2 ^ V ≤ 3 * Y / 2 ^ V := Nat.div_le_div_right hlt
    exact Finset.mem_range.mpr (by omega)
  calc T.card
      = (T.image (fun m => (3 * m + 1) / 2 ^ V)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (3 * Y / 2 ^ V + 1)).card := Finset.card_le_card hmaps
    _ = 3 * Y / 2 ^ V + 1 := Finset.card_range _

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2
