import OMAStatements.S_mo_277276
import Mathlib

open OMA.S_mo_277276 Finset

namespace OMA.P_mo_277276

theorem hood_move {l r : ℕ} (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)) (v u : Fin l)
    (hv : v ∈ S) :
    hood N ((insert u S).erase v) = (hood N S \ exclusive N S v) ∪ added N v u := by
  ext y
  simp only [hood, exclusive, added, mem_union, mem_sdiff, mem_biUnion, mem_erase, mem_insert,
    mem_filter]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, notMem_empty, or_false]
    constructor
    · rintro ⟨w, ⟨hwv, hw⟩, hy⟩
      rcases hw with rfl | hw
      · exact absurd rfl hwv
      · exact ⟨⟨w, hw, hy⟩, fun h => h.2 w hw hwv hy⟩
    · rintro ⟨⟨w, hw, hy⟩, hn⟩
      by_cases hwu : w = u
      · subst hwu
        push Not at hn
        obtain ⟨w', hw', hw'v, hy'⟩ := hn hy
        exact ⟨w', ⟨hw'v, Or.inr hw'⟩, hy'⟩
      · exact ⟨w, ⟨hwu, Or.inr hw⟩, hy⟩
  · simp only [if_neg huv]
    constructor
    · rintro ⟨w, ⟨hwv, hw⟩, hy⟩
      rcases hw with rfl | hw
      · exact Or.inr hy
      · exact Or.inl ⟨⟨w, hw, hy⟩, fun h => h.2 w hw hwv hy⟩
    · rintro (⟨⟨w, hw, hy⟩, hn⟩ | hy)
      · by_cases hwv : w = v
        · subst hwv
          push Not at hn
          obtain ⟨w', hw', hw'v, hy'⟩ := hn hy
          exact ⟨w', ⟨hw'v, Or.inr hw'⟩, hy'⟩
        · exact ⟨w, ⟨hwv, Or.inr hw⟩, hy⟩
      · exact ⟨u, ⟨huv, Or.inl rfl⟩, hy⟩

theorem card_move {l r : ℕ} (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)) (v u : Fin l)
    (hv : v ∈ S) :
    (hood N ((insert u S).erase v)).card + (exclusive N S v \ added N v u).card =
      (hood N S).card + (added N v u \ hood N S).card := by
  rw [hood_move N S v u hv]
  set H := hood N S
  set E := exclusive N S v
  set A := added N v u
  have hEH : E ⊆ H := fun y hy => by
    simp only [E, exclusive, mem_filter] at hy
    exact mem_biUnion.mpr ⟨v, hv, hy.1⟩
  have h1 := card_union_add_card_inter (H \ E) A
  have h2 : (H \ E) ∩ A = (A ∩ H) \ (A ∩ E) := by
    ext y; simp only [mem_inter, mem_sdiff]; tauto
  have h3 : (A ∩ E) ⊆ (A ∩ H) := inter_subset_inter_left hEH
  have h4 := card_sdiff_add_card_eq_card h3
  have h5 := card_sdiff_add_card_inter A H
  have h6 := card_sdiff_add_card_inter E A
  have h7 := card_sdiff_add_card_eq_card hEH
  have h8 : E ∩ A = A ∩ E := inter_comm _ _
  rw [h2] at h1
  rw [h8] at h6
  omega

theorem part1 : ∀ (l r : ℕ) (N : Fin l → Finset (Fin r)) (S U : Finset (Fin l)),
    (moves N S U).card = ∑ v ∈ S, ((boundary N S ∩ U).filter fun u =>
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card).card := by
  intro l r N S U
  rw [moves, card_filter, sum_product]
  refine sum_congr rfl fun v hv => ?_
  rw [card_filter]
  refine sum_congr rfl fun u _ => ?_
  have := card_move N S v u hv
  by_cases h : (hood N ((insert u S).erase v)).card = (hood N S).card
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem part2 : ∀ (l r dl dr : ℕ) (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)),
    regular N dl dr → S.card * dl ≤ (hood N S).card * dr := by
  intro l r dl dr N S ⟨hl, hr⟩
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := hood N S)
    (r := fun v y => y ∈ N v)
  have e1 : ∀ v ∈ S, (bipartiteAbove (fun v y => y ∈ N v) (hood N S) v).card = dl := by
    intro v hv
    rw [← hl v]
    congr 1
    ext y
    simp only [bipartiteAbove, mem_filter, hood, mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨v, hv, h⟩, h⟩⟩
  have e2 : ∀ y ∈ hood N S, (bipartiteBelow (fun v y => y ∈ N v) S y).card ≤ dr := by
    intro y _
    rw [← hr y]
    apply card_le_card
    intro v hv
    simp only [bipartiteBelow, mem_filter] at hv
    simp only [mem_filter, mem_univ, true_and]
    exact hv.2
  rw [sum_congr rfl e1, sum_const, smul_eq_mul] at key
  calc S.card * dl = ∑ y ∈ hood N S, (bipartiteBelow (fun v y => y ∈ N v) S y).card := key
    _ ≤ ∑ y ∈ hood N S, dr := sum_le_sum e2
    _ = (hood N S).card * dr := by rw [sum_const, smul_eq_mul]

/-- The ten edges of `K₅` as the left vertices. -/
def N0 : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

end OMA.P_mo_277276

open OMA.P_mo_277276 in
theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  refine ⟨part1, part2, N0, {0, 1, 2}, {0, 1, 5}, {0, 1, 4}, ?_⟩
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
