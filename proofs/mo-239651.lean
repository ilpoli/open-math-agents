import OMAStatements.S_mo_239651

namespace CubicLatticeWitness

private abbrev Lattice := Multiplicative (ℤ × ℤ)

private def east : Lattice := Multiplicative.ofAdd (1, 0)
private def north : Lattice := Multiplicative.ofAdd (0, 1)

-- With these generators the three unoriented directions are (1,0), (0,1), and (-1,1).
private def vertices : Finset Lattice :=
  ([(0, 3), (0, 4), (0, 5), (0, 6),
    (1, 2), (1, 3), (1, 5), (1, 6),
    (2, 1), (2, 6),
    (3, 0), (3, 1), (3, 5), (3, 6),
    (4, 0), (4, 5),
    (5, 0), (5, 1), (5, 3), (5, 4),
    (6, 0), (6, 1), (6, 2), (6, 3)] : List (ℤ × ℤ)).map
      Multiplicative.ofAdd |>.toFinset

private def adjacent (a b : Lattice) : Prop :=
  b ≠ a ∧
    ((a * b⁻¹ = east ∨ a * b⁻¹ = north ∨ a * b⁻¹ = east⁻¹ * north) ∨
     (b * a⁻¹ = east ∨ b * a⁻¹ = north ∨ b * a⁻¹ = east⁻¹ * north))

private instance (a b : Lattice) : Decidable (adjacent a b) := by
  unfold adjacent
  infer_instance

private theorem degree_three :
    ∀ a ∈ vertices, (vertices.filter (adjacent a)).card = 3 := by
  decide

private theorem generators_span : Subgroup.closure ({east, north} : Set Lattice) = ⊤ := by
  apply top_unique
  intro g _
  have he : east ∈ Subgroup.closure ({east, north} : Set Lattice) :=
    Subgroup.subset_closure (by simp)
  have hn : north ∈ Subgroup.closure ({east, north} : Set Lattice) :=
    Subgroup.subset_closure (by simp)
  have hg : east ^ g.toAdd.1 * north ^ g.toAdd.2 = g := by
    apply Multiplicative.toAdd.injective
    change (g.toAdd.1 * 1 + g.toAdd.2 * 0, g.toAdd.1 * 0 + g.toAdd.2 * 1) = g.toAdd
    ext <;> simp
  rw [← hg]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ he _) (Subgroup.zpow_mem _ hn _)

-- The witness is noncyclic, as requested in the original MathOverflow question.
theorem noncyclic : ¬ IsCyclic Lattice := by
  intro h
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  have he : east ∈ Subgroup.zpowers g := by rw [hg]; trivial
  have hn : north ∈ Subgroup.zpowers g := by rw [hg]; trivial
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp he
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hi₁ := congrArg (fun a : Lattice => a.toAdd.1) hi
  have hi₂ := congrArg (fun a : Lattice => a.toAdd.2) hi
  have hj₂ := congrArg (fun a : Lattice => a.toAdd.2) hj
  change i * g.toAdd.1 = 1 at hi₁
  change i * g.toAdd.2 = 0 at hi₂
  change j * g.toAdd.2 = 1 at hj₂
  rcases mul_eq_zero.mp hi₂ with hi₀ | hg₀
  · simp [hi₀] at hi₁
  · simp [hg₀] at hj₂

theorem lattice_witness :
    (∀ g : Lattice, g ≠ 1 → orderOf g = 0) ∧
    Subgroup.closure ({east, north} : Set Lattice) = ⊤ ∧
    ∃ S : Finset Lattice, S.Nonempty ∧ ∀ a ∈ S,
      {b : Lattice | b ∈ S ∧ b ≠ a ∧
        (a * b⁻¹ ∈ ({east, north, east⁻¹ * north} : Set Lattice) ∨
         b * a⁻¹ ∈ ({east, north, east⁻¹ * north} : Set Lattice))}.ncard = 3 := by
  refine ⟨fun g hg => orderOf_eq_zero (not_isOfFinOrder_of_isMulTorsionFree hg),
    generators_span, vertices, ⟨Multiplicative.ofAdd (0, 3), by decide⟩, ?_⟩
  intro a ha
  have hset :
      {b : Lattice | b ∈ vertices ∧ b ≠ a ∧
        (a * b⁻¹ ∈ ({east, north, east⁻¹ * north} : Set Lattice) ∨
         b * a⁻¹ ∈ ({east, north, east⁻¹ * north} : Set Lattice))} =
        (vertices.filter (adjacent a) : Set Lattice) := by
    ext b
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, adjacent,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hset, Set.ncard_coe_finset]
  exact degree_three a ha

theorem full_witness :
    ∃ (G : Type) (_ : Group G) (x y : G), ¬ IsCyclic G ∧
      (∀ g : G, g ≠ 1 → orderOf g = 0) ∧ Subgroup.closure {x, y} = ⊤ ∧
      ∃ S : Finset G, S.Nonempty ∧ ∀ a ∈ S,
        {b : G | b ∈ S ∧ b ≠ a ∧
          (a * b⁻¹ ∈ ({x, y, x⁻¹ * y} : Set G) ∨ b * a⁻¹ ∈ ({x, y, x⁻¹ * y} : Set G))}.ncard = 3 :=
  ⟨Lattice, inferInstance, east, north, noncyclic, lattice_witness⟩

end CubicLatticeWitness

theorem OMA.proof : type_of% @OMA.S_mo_239651.main := by
  obtain ⟨G, instanceG, x, y, _, h⟩ := CubicLatticeWitness.full_witness
  exact ⟨G, instanceG, x, y, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_239651.main := OMA.proof
