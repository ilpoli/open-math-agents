import OMAStatements.S_mo_223262

-- Problem: separability of X ^ I does not force I to be countable (MathOverflow 223262)
-- Upstream: formal-conjectures statements/mo-223262.lean (declaration OMA.S_mo_223262.main)
-- Credit: @yhay81
-- Counterexample: X = Bool, I = ℕ → Bool (uncountable by Cantor's diagonal argument). The functions
-- I → Bool that depend only on the first n coordinates, for some n, form a countable dense set:
-- finitely many distinct points of I are already separated by finitely many coordinates.

namespace OMA.P223262

/-- The functions `(ℕ → Bool) → Bool` depending only on the first `n` coordinates. -/
def D : Set ((ℕ → Bool) → Bool) :=
  ⋃ n : ℕ, Set.range fun g : (Fin n → Bool) → Bool => fun x => g fun k => x k

theorem D_countable : D.Countable :=
  Set.countable_iUnion fun _ => Set.countable_range _

theorem D_dense : Dense D := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨f, hf⟩
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU f hf
  -- a coordinate separating each pair of distinct points of I
  have hsep : ∀ p : (ℕ → Bool) × (ℕ → Bool), ∃ k, p.1 ≠ p.2 → p.1 k ≠ p.2 k := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
      exact ⟨k, fun _ => hk⟩
  choose kf hkf using hsep
  let n := (I ×ˢ I).sup kf + 1
  have hn : ∀ a ∈ I, ∀ b ∈ I, (∀ j : Fin n, a j = b j) → a = b := by
    intro a ha b hb hab
    by_contra hne
    have hk := hkf (a, b) hne
    have hle : kf (a, b) ≤ (I ×ˢ I).sup kf := Finset.le_sup (Finset.mem_product.2 ⟨ha, hb⟩)
    exact hk (hab ⟨kf (a, b), by omega⟩)
  let g : (Fin n → Bool) → Bool := fun y =>
    if h : ∃ a ∈ I, ∀ j : Fin n, y j = a j then f (Classical.choose h) else false
  refine ⟨fun x => g fun k => x k, hIU ?_, Set.mem_iUnion.2 ⟨n, g, rfl⟩⟩
  intro a ha
  have hex : ∃ c ∈ I, ∀ j : Fin n, a j = c j := ⟨a, ha, fun _ => rfl⟩
  have hspec := Classical.choose_spec hex
  have hc : Classical.choose hex = a := (hn a ha _ hspec.1 hspec.2).symm
  have : (fun x : ℕ → Bool => g fun k => x k) a = f a := by
    simp only [g, dif_pos hex, hc]
  rw [this]
  exact (hu a ha).2

theorem not_countable : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨F, hF⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hF fun n => !(F n n)
  have := congrFun hm m
  cases h : F m m <;> simp [h] at this

end OMA.P223262

open OMA.P223262 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  intro h
  have hsep : TopologicalSpace.SeparableSpace ((ℕ → Bool) → Bool) :=
    ⟨⟨D, D_countable, D_dense⟩⟩
  exact not_countable ((h (ℕ → Bool) Bool inferInstance ⟨true, false, by decide⟩).1 hsep)
