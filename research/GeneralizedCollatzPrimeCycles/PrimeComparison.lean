import PrimeCycles

namespace PrimeCycles
open OMA.S_oeis_a058047 (gc)
open OMA.S_oeis_a058048 (generalizedCollatzStep)


/-- Before either process reaches 1 the two registered conventions coincide. -/
theorem same_orbit {p n : ℕ} (a : ∀ t, 1 < (G p)^[t] n) (k : ℕ) :
    (gc p)^[k] n = (G p)^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [gc, G, generalizedCollatzStep, show ¬ (G p)^[k] n ≤ 1 by have := a k; omega]

theorem incompatible_at {p : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → ∃ k, (gc p)^[k] n = 1) :
    ¬ ∃ n : ℕ, 1 < n ∧ ∀ k, 1 < (G p)^[k] n := by
  rintro ⟨n,hn,a⟩
  obtain ⟨k,hk⟩ := h n hn
  rw [same_orbit a] at hk
  have := a k
  omega

theorem incompatible :
    ¬ ((type_of% @OMA.S_oeis_a058047.main) ∧ (type_of% @OMA.S_oeis_a058048.main)) := by
  rintro ⟨h₁,h₂⟩
  exact incompatible_at (h₁ 5 (by decide)) (h₂ 5 (by decide) (by decide))

#print axioms incompatible
#print axioms no_two_blocks
end PrimeCycles
