import OMAStatements.S_oeis_a240222
import Mathlib

open OMA.S_oeis_a240222

theorem OMA.S_oeis_a240222.run_udd (w : List Step) (m : ℕ) :
    run (Step.u :: Step.d :: Step.d :: w) m =
      if m % 4 = 1 then run w ((3 * m + 1) / 4) else none := by
  by_cases h2 : m % 2 = 1
  · have e1 : (3 * m + 1) % 2 = 0 := by omega
    by_cases h4 : m % 4 = 1
    · have e2 : (3 * m + 1) / 2 % 2 = 0 := by omega
      have e3 : (3 * m + 1) / 2 / 2 = (3 * m + 1) / 4 := by omega
      simp [run, step, h2, e1, e2, e3, h4]
    · have e2 : ¬ (3 * m + 1) / 2 % 2 = 0 := by omega
      simp [run, step, h2, e1, e2, h4]
  · have h4 : ¬ m % 4 = 1 := by omega
    simp [run, step, h2, h4]

theorem OMA.S_oeis_a240222.word_succ (n : ℕ) :
    word (n + 2) = Step.u :: Step.d :: Step.d :: word (n + 1) := by
  simp [word, List.replicate_succ]

theorem OMA.S_oeis_a240222.key : ∀ n m : ℕ,
    (Follows (n + 1) m ↔ ∃ k : ℕ, m = 1 + 2 ^ (2 * n + 1) * k) := by
  intro n
  induction n with
  | zero =>
    intro m
    have : run (word 1) m = if m % 2 = 1 then some ((3 * m + 1) / 2) else none := by
      by_cases h : m % 2 = 1
      · have e1 : (3 * m + 1) % 2 = 0 := by omega
        simp [word, run, step, h, e1]
      · simp [word, run, step, h]
    simp only [Follows, this]
    constructor
    · intro hs
      by_cases h : m % 2 = 1
      · exact ⟨m / 2, by omega⟩
      · simp [h] at hs
    · rintro ⟨k, rfl⟩
      have : (1 + 2 ^ (2 * 0 + 1) * k) % 2 = 1 := by omega
      simp [this]
  | succ n ih =>
    intro m
    have hw : word (n + 1 + 1) = Step.u :: Step.d :: Step.d :: word (n + 1) := word_succ n
    have hp : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]; ring
    have hc : Nat.Coprime 3 (2 ^ (2 * n + 1)) := Nat.Coprime.pow_right _ (by norm_num)
    have ih' := ih
    simp only [Follows] at ih' ⊢
    rw [hw, run_udd, hp]
    generalize 2 ^ (2 * n + 1) = P at hc ih' ⊢
    by_cases h4 : m % 4 = 1
    · simp only [h4, if_true]
      obtain ⟨j, hj⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
      have e : (3 * m + 1) / 4 = 3 * j + 1 := by omega
      rw [e, ih' (3 * j + 1), hj]
      constructor
      · rintro ⟨k, hk⟩
        have h3 : 3 ∣ P * k := ⟨j, by linarith⟩
        obtain ⟨k', rfl⟩ := hc.dvd_of_dvd_mul_left h3
        refine ⟨k', ?_⟩
        have : j = P * k' := by nlinarith
        rw [this]; ring
      · rintro ⟨k, hk⟩
        refine ⟨3 * k, ?_⟩
        have : j = P * k := by nlinarith
        rw [this]; ring
    · simp only [h4, if_false, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨k, rfl⟩
      apply h4
      rw [show 1 + 4 * P * k = 1 + 4 * (P * k) by ring]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a240222.main := by
  intro n hn m
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [key n m]
  simp only [M]
  have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [this]
