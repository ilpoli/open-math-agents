import OMAStatements.S_mo_407950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f h
  have hc : (Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2)).card = 1 := by
    have h16 : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by
      rw [Finset.card_univ]; simp
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun σ : Fin 4 → Bool => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2)
    omega
  obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hc
  have h0 : ¬ ∀ m : Fin M, ∃ i : Fin 3, s0 (f m i).1 = (f m i).2 := by
    have hm : s0 ∈ Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) := by
      rw [hs0]; exact Finset.mem_singleton_self s0
    exact (Finset.mem_filter.mp hm).2
  push Not at h0
  obtain ⟨m, hm⟩ := h0
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, ∀ i : Fin 3, (f m i).1 ≠ v := by
    have key : ∀ a b c : Fin 4, ∃ v : Fin 4, a ≠ v ∧ b ≠ v ∧ c ≠ v := by decide
    obtain ⟨v, h1, h2, h3⟩ := key (f m 0).1 (f m 1).1 (f m 2).1
    exact ⟨v, fun i => by fin_cases i <;> assumption⟩
  have h1 : ¬ ∀ m : Fin M, ∃ i : Fin 3,
      (Function.update s0 v (!s0 v)) (f m i).1 = (f m i).2 := by
    intro hP
    obtain ⟨i, hi⟩ := hP m
    rw [Function.update_of_ne (hv i)] at hi
    exact hm i hi
  have hmem : Function.update s0 v (!s0 v) ∈ Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  rw [hs0] at hmem
  have := congrFun (Finset.mem_singleton.mp hmem) v
  rw [Function.update_self] at this
  cases hs : s0 v <;> simp [hs] at this
