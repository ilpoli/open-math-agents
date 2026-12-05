import OMAReductions.R_mse_5038841_R1
import Mathlib

/-! The finite range `0 < n < 1000`: the Collatz map only makes allowed moves (halve an even number,
or `m ↦ 3 m + 1` for odd `m`), and the kernel checks that it reaches `1` within 300 steps. -/

namespace ReachCore

/-- `reach f P k n`: some iterate `f^[t] n` with `t ≤ k` satisfies `P`. -/
def reach (f : ℕ → ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | k + 1, n => P n || reach f P k (f n)

theorem reach_sound (f : ℕ → ℕ) (P : ℕ → Bool) :
    ∀ k n, reach f P k n = true → ∃ t, P (f^[t] n) = true := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih (f n) h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

end ReachCore

namespace Mse5038841H1

def col (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

theorem move_col (x : ℕ) : OMA.S_mse_5038841.Move x (col x) := by
  unfold OMA.S_mse_5038841.Move col
  by_cases h : x % 2 = 0
  · left; exact ⟨Nat.even_iff.mpr h, by simp [h]⟩
  · right; right; exact ⟨Nat.odd_iff.mpr (by omega), by simp [h]⟩

theorem path (n : ℕ) : ∀ t, Relation.ReflTransGen OMA.S_mse_5038841.Move n (col^[t] n) := by
  intro t
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (move_col _)

def allok : Bool :=
  (List.range 1000).all fun n => n == 0 || ReachCore.reach col (fun x => x == 1) 300 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allok_true : allok = true := by decide +kernel

end Mse5038841H1

theorem OMA.solution : OMA.R_mse_5038841_R1.H1 := by
  intro n hn1 hn
  have h := Mse5038841H1.allok_true
  simp only [Mse5038841H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h n hn with h0 | h1
  · omega
  · obtain ⟨t, ht⟩ := ReachCore.reach_sound _ _ _ _ h1
    have e : Mse5038841H1.col^[t] n = 1 := by simpa using ht
    rw [← e]
    exact Mse5038841H1.path n t
