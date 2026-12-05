import OMAReductions.R_oeis_a362855_R1

-- Step oeis-a362855.R1.H1: hypothesis H1 of reduction oeis-a362855.R1
-- Credit: @go6602

namespace OMA.P_oeis_a362855_R1_H1

open OMA.S_oeis_a362855

private lemma kOf_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma next_not_mem (L : List ℕ) : next L ∉ L := by
  set k := kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
  have hk_pos : 0 < k := kOf_pos _ _
  let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ L ∧ k ∣ m}
  have hne : S.Nonempty := by
    refine ⟨k * (L.sum + 1), ?_, ?_, dvd_mul_right k _⟩
    · positivity
    · intro hmem
      have hle : k * (L.sum + 1) ≤ L.sum := List.le_sum_of_mem hmem
      have hge : L.sum + 1 ≤ k * (L.sum + 1) := by
        calc L.sum + 1 = 1 * (L.sum + 1) := (Nat.one_mul _).symm
          _ ≤ k * (L.sum + 1) := Nat.mul_le_mul_right _ hk_pos
      omega
  have hspec : next L ∈ S := Nat.sInf_mem hne
  exact hspec.2.1

private lemma tab_length (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp [tab, ih]

private lemma tab_nodup (N : ℕ) : (tab N).Nodup := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [tab, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    intro heq
    exact next_not_mem (tab N) (heq ▸ hx)

private lemma tab_getElem_of_le {M N i : ℕ} (hMN : M ≤ N) (hi : i < (tab M).length) :
    (tab N)[i]'(by rw [tab_length] at hi ⊢; omega) = (tab M)[i]'hi := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hik : i < (tab k).length := by
      rw [tab_length] at hi ⊢
      omega
    have htab : tab (k + 1) = tab k ++ [next (tab k)] := rfl
    simp only [htab]
    rw [List.getElem_append_left hik]
    exact ih

private lemma a_eq_tab_getElem {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    a i = (tab N)[i - 1]'(by rw [tab_length]; omega) := by
  unfold a
  have hlt : i - 1 < (tab i).length := by
    rw [tab_length]
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  exact (tab_getElem_of_le hiN hlt).symm

end OMA.P_oeis_a362855_R1_H1

theorem OMA.solution : OMA.R_oeis_a362855_R1.H1 := by
  open OMA.P_oeis_a362855_R1_H1 in
  intro i j hi hj heq
  let N := max i j
  rw [a_eq_tab_getElem hi (le_max_left i j), a_eq_tab_getElem hj (le_max_right i j)] at heq
  have hsub := ((tab_nodup N).getElem_inj_iff).mp heq
  omega
