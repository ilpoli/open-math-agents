import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R3
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# An additive criterion for the exceptional set after a strict descent

H1 measures the obstruction to one-sided preservation of any invariant
predicate by a positive fraction of shifts. The key is that distances
between shifted copies change slowly with the displacement. Well-separated
levels give disjoint translates of the entire set of shifts. Dilation by
two and three controls the boundary error in passing from one-sided to
two-sided disagreement.

H2 asks for a positive fraction of successful shifts such that adding
each one to a successful start only rarely loses success. The shifts may
vary with the cutoff and the allowed error. This remains open. Positive
density of successful starts alone does not give the sum condition.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R3
open CollatzConjecture Finset Function
open scoped Classical

/-- Rigidity estimate uniform in the label and the family of shifts. -/
def H1 : Prop :=
  ∀ C E : ℕ, 0 < E → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ b : ℕ → Prop, ((∀ n, b (2*n) ↔ b n) ∧ (∀ n, b (2*n+1) ↔ b (3*n+2))) →
    ∀ D : Finset ℕ, D ⊆ range X → X ≤ C * D.card →
    (∀ d ∈ D, E * ((range (2*X)).filter (fun x => b x ∧ ¬b (x+d))).card ≤ X) →
    E * ((range X).filter b).card * ((range X).filter (fun x => ¬b x)).card <
      24*C*X^2

/-- Many successful shifts with few losses on addition. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ E : ℕ, 0 < E → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    X ≤ C * ((range X).filter (fun d => (∃ i : ℕ, collatzStep^[i] d = 1) ∧
      E * ((range (2*X)).filter (fun x => (∃ j : ℕ, collatzStep^[j] x = 1) ∧
        ¬ ∃ k : ℕ, collatzStep^[k] (x+d) = 1)).card ≤ X)).card

lemma forward (n : ℕ) :
    (∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1) := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | zero =>
      change n = 1 at h
      subst n
      exact ⟨2,by decide⟩
    | succ t => exact ⟨t,by rwa [iterate_succ_apply] at h⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1,by rw [iterate_succ_apply,h]⟩

lemma stable (b : ℕ → Prop) (e : b = fun n => ∃ t : ℕ, collatzStep^[t] n = 1) :
    (∀ n, b (2*n) ↔ b n) ∧ (∀ n, b (2*n+1) ↔ b (3*n+2)) := by
  have inv (n : ℕ) : b n ↔ b (collatzStep n) := by rw [e]; exact forward n
  constructor
  · intro n
    have eq : collatzStep (2*n) = n := by simp [collatzStep]
    rw [inv (2*n),eq]
  · intro n
    have eq : collatzStep (collatzStep (2*n+1)) = 3*n+2 := by
      unfold collatzStep
      simp only [Nat.even_iff]
      split_ifs <;> omega
    rw [inv (2*n+1),inv (collatzStep (2*n+1)),eq]

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2.H2 := by
  intro h₁ h₂ d pd
  obtain ⟨C,pC,hC⟩ := h₂
  let E := 24*C*C*d
  have pE : 0 < E := by unfold E; positivity
  obtain ⟨M,hM⟩ := hC E pE
  obtain ⟨K,hK⟩ := h₁ C E pE
  refine ⟨max M K,?_⟩
  intro X hx
  let b := fun n => ∃ t : ℕ, collatzStep^[t] n = 1
  let D := (range X).filter (fun a => b a ∧
    E * ((range (2*X)).filter (fun x => b x ∧ ¬b (x+a))).card ≤ X)
  have many : X ≤ C * D.card := hM X (by omega)
  have sz : X ≤ C * ((range X).filter b).card := by
    apply many.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨lt,h,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨lt,h⟩
  have bound := hK X (by omega) b (stable b rfl) D (filter_subset _ _) many
    (fun _ ha => (mem_filter.mp ha).2.2)
  change d * ((range X).filter (fun n =>
    (∃ i : ℕ, collatzStep^[i] n < n) ∧ ¬ b n)).card < X
  have le : ((range X).filter (fun n =>
      (∃ i : ℕ, collatzStep^[i] n < n) ∧ ¬ b n)).card ≤
      ((range X).filter (fun n => ¬ b n)).card := by
    apply card_le_card
    intro n hn
    obtain ⟨lt,_,no⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨lt,no⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left d le)
  by_contra! h
  apply (not_le_of_gt bound)
  calc
    24*C*X^2 = 24*C*X*X := by ring
    _ ≤ 24*C*(C*((range X).filter b).card) *
        (d*((range X).filter (fun n => ¬ b n)).card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ sz) h
    _ = _ := by unfold E; ring

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R3
