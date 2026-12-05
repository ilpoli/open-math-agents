import OMAStatements.S_arxiv_2109_08217
import Mathlib

open OMA.S_arxiv_2109_08217

theorem OMA.kstep {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : c * a = b ^ 2 + 1) : K b c = K a b := by
  unfold K
  field_simp
  linear_combination (c - a) * h

theorem OMA.klin {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : c * a = b ^ 2 + 1) : c - K a b * b + a = 0 := by
  unfold K
  field_simp
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx h
  have step : ∀ n : ℤ, K (x (n + 1)) (x (n + 1 + 1)) = K (x n) (x (n + 1)) := by
    intro n
    have hn := h n
    rw [show n + 2 = n + 1 + 1 by ring] at hn
    exact OMA.kstep _ _ _ (hx n) (hx (n + 1)) (hx (n + 1 + 1)) hn
  have inv : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 1) (x 2) := by
    intro n
    refine Int.inductionOn' n 1 ?_ ?_ ?_
    · norm_num
    · intro k _ ih
      rw [step k, ih]
    · intro k _ ih
      rw [← ih, ← step (k - 1)]
      simp
  refine ⟨inv, fun n => ?_⟩
  rw [← inv n]
  exact OMA.klin _ _ _ (hx n) (hx (n + 1)) (h n)
