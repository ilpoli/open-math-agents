import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R3
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# A one-third threshold for pairs on the ordinary Collatz clock

Let P count ordered pairs of positive starts below X whose states
coincide at date t. Let B count starts still outside {1,2,4} then.
H1 bounds 12 P + X B by 4 X^2 + o(X^2), uniformly for t >= X.
Its proof uses balanced meetings of neighbours to compare the
distributions at carefully chosen dates. A positive state has no
return within two steps. Outside the trivial cycle it has no return
within three. The two bounds on the mass of a single state give the
deficit term X B.

H2 asks whether, for every sufficiently large cutoff, one can make
the fraction of coincident pairs at least one third up to o(1).
It specifies neither a common value nor an orbit to hit. Equality
of two states persists, so requiring t >= X costs nothing. If all
starts reach 1, the three possible final phases give this lower bound
by Cauchy-Schwarz, with at most a boundary loss from excluding zero.

For background on synchronization see Omar Javier Said Duran,
https://doi.org/10.5281/zenodo.23003500 and the work on blocks at
https://rstation.ai/problems/collatz/papers/287
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R3

open CollatzConjecture Function Finset
open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ M, ∀ X ≥ M, ∀ t ≥ X,
    12*d * (∑ x ∈ Ico 1 X, #((Ico 1 X).filter fun y =>
      collatzStep^[t] y = collatzStep^[t] x)) +
      d*X * #((Ico 1 X).filter fun x =>
        collatzStep^[t] x ≠ 1 ∧ collatzStep^[t] x ≠ 2 ∧ collatzStep^[t] x ≠ 4) ≤
        (4*d+18)*X*X

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ M, ∀ X ≥ M, ∃ t ≥ X,
    d*X*X ≤ 3*d * (∑ x ∈ Ico 1 X, #((Ico 1 X).filter fun y =>
      collatzStep^[t] y = collatzStep^[t] x)) + X*X

lemma misses_trivial {x t : ℕ} (h : ¬∃ j : ℕ, collatzStep^[j] x = 1) :
    collatzStep^[t] x ≠ 1 ∧ collatzStep^[t] x ≠ 2 ∧ collatzStep^[t] x ≠ 4 := by
  refine ⟨fun e => h ⟨t,e⟩,fun e => h ⟨t+1,?_⟩,fun e => h ⟨t+2,?_⟩⟩
  · rw [iterate_succ_apply',e]
    rfl
  · rw [iterate_succ_apply',iterate_succ_apply',e]
    rfl

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1.H2 := by
  intro upper lower d pd
  obtain ⟨M,u⟩ := upper (88*d) (by positivity)
  obtain ⟨N,l⟩ := lower (88*d) (by positivity)
  refine ⟨M+N+1,?_⟩
  intro X large
  obtain ⟨t,ht,lo⟩ := l X (by omega)
  have hi := u X (by omega) t ht
  let A := (range X).filter fun x =>
    50000 ≤ x ∧ x%2 = 1 ∧ ¬∃ j : ℕ, collatzStep^[j] x = 1
  let B := (Ico 1 X).filter fun x =>
    collatzStep^[t] x ≠ 1 ∧ collatzStep^[t] x ≠ 2 ∧ collatzStep^[t] x ≠ 4
  have sub : A ⊆ B := by
    intro x hx
    obtain ⟨ix,p,_,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp ix⟩,misses_trivial h⟩
  have c : 4*d * #B ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 22*X by omega)
    unfold B
    linarith only [hi,lo]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans c

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R3
