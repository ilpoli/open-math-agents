import OMAStatements.S_mo_498362

open OMA.S_mo_498362 Cardinal

namespace OMA.Mo498362Proof

/-- Countable groups embed in `S_ω` (Cayley). -/
theorem countable_embed (G : Type) [Group G] [Countable G] :
    ∃ f : G →* Equiv.Perm ℕ, Function.Injective f := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G
  let φ : G ≃ Set.range e := Equiv.ofInjective e he
  let ext : Equiv.Perm G →* Equiv.Perm ℕ := Equiv.Perm.extendDomainHom φ
  refine ⟨ext.comp (MulAction.toPermHom G G), ?_⟩
  refine (Equiv.Perm.extendDomainHom_injective φ).comp ?_
  intro g h hgh
  have := congrArg (fun σ : Equiv.Perm G => σ 1) hgh
  simpa using this

/-- Finitely supported functions `I → S₃`. -/
def finSupp (I : Type) : Subgroup (I → Equiv.Perm (Fin 3)) where
  carrier := {f | (Function.mulSupport f).Finite}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => (ha.union hb).subset (Function.mulSupport_mul a b)
  inv_mem' := fun {a} ha => by simpa [Set.mem_setOf_eq] using ha

theorem finSupp_card_le (I : Type) [Infinite I] : #(finSupp I) ≤ #I := by
  classical
  let F : finSupp I → Finset (I × Equiv.Perm (Fin 3)) := fun f =>
    (Set.Finite.toFinset f.2).image fun i => (i, f.1 i)
  have hF : Function.Injective F := by
    have key : ∀ f g : finSupp I, F f = F g → ∀ i, f.1 i ≠ 1 → g.1 i = f.1 i := by
      intro f g h i hi
      have hmem : (i, f.1 i) ∈ F f := by
        simp only [F, Finset.mem_image]
        exact ⟨i, (Set.Finite.mem_toFinset _).2 hi, rfl⟩
      rw [h] at hmem
      simp only [F, Finset.mem_image, Set.Finite.mem_toFinset, Function.mem_mulSupport,
        Prod.mk.injEq] at hmem
      obtain ⟨j, _, rfl, hj⟩ := hmem
      exact hj
    intro f g h
    apply Subtype.ext
    funext i
    by_cases hf : f.1 i = 1
    · by_cases hg : g.1 i = 1
      · rw [hf, hg]
      · exact key g f h.symm i hg
    · exact (key f g h i hf).symm
  calc #(finSupp I) ≤ #(Finset (I × Equiv.Perm (Fin 3))) := mk_le_of_injective hF
    _ = #(I × Equiv.Perm (Fin 3)) := mk_finset_of_infinite _
    _ = #I := by
      rw [mk_prod, lift_id, lift_id]
      exact mul_eq_left (aleph0_le_mk I) (by
        rw [mk_fintype]; exact (natCast_lt_aleph0 (n := _)).le.trans (aleph0_le_mk I)) (by
        rw [mk_fintype]; simp)

/-- `S₃^(I)` with `I` uncountable does not embed in `S_ω`. -/
theorem no_embed (I : Type) (hI : ℵ₀ < #I) (f : finSupp I →* Equiv.Perm ℕ)
    (hf : Function.Injective f) : False := by
  classical
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hab : a * b ≠ b * a := by decide
  let x : I → finSupp I := fun i =>
    ⟨Pi.mulSingle i a, (Set.finite_singleton i).subset (Pi.mulSupport_mulSingle_subset)⟩
  let y : I → finSupp I := fun i =>
    ⟨Pi.mulSingle i b, (Set.finite_singleton i).subset (Pi.mulSupport_mulSingle_subset)⟩
  have hnc : ∀ i, f (x i) * f (y i) ≠ f (y i) * f (x i) := by
    intro i h
    rw [← map_mul, ← map_mul] at h
    have h2 := congrArg Subtype.val (hf h)
    simp only [x, y, Subgroup.coe_mul, ← Pi.mulSingle_mul] at h2
    exact hab (Pi.mulSingle_injective i h2)
  have hcomm : ∀ i j, i ≠ j → f (x i) * f (y j) = f (y j) * f (x i) := by
    intro i j hij
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [x, y, Subgroup.coe_mul]
    exact (Pi.mulSingle_commute (f := fun _ : I => Equiv.Perm (Fin 3)) hij a b).eq
  have hn : ∀ i, ∃ n, (f (x i) * f (y i)) n ≠ (f (y i) * f (x i)) n := by
    intro i
    by_contra h
    push Not at h
    exact hnc i (Equiv.ext h)
  choose n hn using hn
  let data : I → ℕ × ℕ × ℕ × ℕ := fun i =>
    (n i, f (x i) (n i), f (y i) (n i), f (y i) (f (x i) (n i)))
  have hnot : ¬ Function.Injective data := by
    intro hinj
    have := mk_le_of_injective hinj
    simp only [mk_prod, mk_nat, lift_aleph0, aleph0_mul_aleph0] at this
    exact absurd this (not_le.2 hI)
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, j, hd, hij⟩ := hnot
  simp only [data, Prod.mk.injEq] at hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  apply hn i
  have hc := congrArg (fun σ : Equiv.Perm ℕ => σ (n i)) (hcomm i j hij)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc ⊢
  have e3 : f (y i) (n i) = f (y j) (n i) := by rw [h3, ← h1]
  calc f (x i) (f (y i) (n i)) = f (x i) (f (y j) (n i)) := by rw [e3]
    _ = f (y j) (f (x i) (n i)) := hc
    _ = f (y j) (f (x j) (n j)) := by rw [h2]
    _ = f (y i) (f (x i) (n i)) := h4.symm

end OMA.Mo498362Proof

open OMA.Mo498362Proof

theorem OMA.solution : type_of% @OMA.S_mo_498362.main := by
  constructor
  · intro hS
    by_contra hCH
    have hlt : (ℵ₁ : Cardinal.{0}) < 𝔠 := lt_of_le_of_ne aleph_one_le_continuum hCH
    let I : Type := (ℵ₁ : Cardinal.{0}).out
    have hI : #I = ℵ₁ := mk_out _
    haveI : Infinite I := by
      rw [← aleph0_le_mk_iff, hI]; exact aleph0_lt_aleph_one.le
    have hcard : #(finSupp I) < 𝔠 := (finSupp_card_le I).trans_lt (hI ▸ hlt)
    obtain ⟨f, hf⟩ := hS (finSupp I) hcard
    exact no_embed I (hI ▸ aleph0_lt_aleph_one) f hf
  · intro hCH G _ hG
    rw [← hCH, lt_aleph_one_iff, mk_le_aleph0_iff] at hG
    exact countable_embed G
