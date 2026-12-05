import OMAStatements.S_arxiv_1904_04628
import Mathlib

open OMA.S_arxiv_1904_04628

lemma oma1904_tree {S G : Type*} [Group G] (eval : FreeGroup S →* G) (P : G → Prop)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hne : ∀ a, P a → a ≠ 1)
    (htot : ∀ g : G, g ≠ 1 → P g ∨ P g⁻¹)
    {path : List (FreeGroup S)} (ht : NonorderingSubtree eval path) :
    ¬ ∀ u ∈ path, P (eval u) := by
  induction ht with
  | leaf word hnon hon hrel =>
    intro hall
    have hprod : ∀ l : List (FreeGroup S), l ≠ [] → (∀ u ∈ l, P (eval u)) →
        P (eval l.prod) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons u l ih =>
        intro _ hl
        rcases eq_or_ne l [] with rfl | hl'
        · simpa using hl u (by simp)
        · rw [List.prod_cons, map_mul]
          exact hmul _ _ (hl u (by simp)) (ih hl' fun v hv => hl v (by simp [hv]))
    exact hne _ (hprod word hnon fun u hu => hall u (hon u hu)) hrel
  | branch w hw _ _ ihl ihr =>
    intro hall
    rcases htot (eval w) hw with h | h
    · exact ihl fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact h
        · exact hall u hu
    · exact ihr fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu
        · rw [map_inv]; exact h
        · exact hall u hu

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval ⟨w, hw, ht⟩ ⟨ord, hord⟩
  letI := ord
  have inv_pos : ∀ g : G, g < 1 → 1 < g⁻¹ := fun g hg => by
    have := hord g⁻¹ hg
    simpa using this
  have inv_neg : ∀ g : G, 1 < g → g⁻¹ < 1 := fun g hg => by
    have := hord g⁻¹ hg
    simpa using this
  rcases lt_or_gt_of_ne hw with h | h
  · refine oma1904_tree eval (fun g => g < 1) ?_ ?_ ?_ ht ?_
    · intro a b ha hb
      calc a * b < a * 1 := hord a hb
        _ = a := mul_one a
        _ < 1 := ha
    · intro a ha
      exact ne_of_lt ha
    · intro g hg
      rcases lt_or_gt_of_ne hg with h' | h'
      · exact Or.inl h'
      · exact Or.inr (inv_neg g h')
    · intro u hu
      rw [List.mem_singleton] at hu
      subst hu
      exact h
  · refine oma1904_tree eval (fun g => 1 < g) ?_ ?_ ?_ ht ?_
    · intro a b ha hb
      calc (1 : G) < a := ha
        _ = a * 1 := (mul_one a).symm
        _ < a * b := hord a hb
    · intro a ha
      exact ne_of_gt ha
    · intro g hg
      rcases lt_or_gt_of_ne hg with h' | h'
      · exact Or.inr (inv_pos g h')
      · exact Or.inl h'
    · intro u hu
      rw [List.mem_singleton] at hu
      subst hu
      exact h
