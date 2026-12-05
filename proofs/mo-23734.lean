import OMAStatements.S_mo_23734
import Mathlib

theorem OMA.memE_23734 {X : Type} [TopologicalSpace X] (h : X ≃ₜ X) (E : Set (X × X)) (a b : X) :
    (h a, h b) ∈ (h.prodCongr h) '' E ↔ (a, b) ∈ E := by
  constructor
  · rintro ⟨⟨p, q⟩, hpq, he⟩
    change (h p, h q) = (h a, h b) at he
    rw [Prod.mk.injEq] at he
    rw [h.injective he.1, h.injective he.2] at hpq
    exact hpq
  · intro hab
    exact ⟨(a, b), hab, rfl⟩

theorem OMA.iter_23734 {X : Type} [TopologicalSpace X] (h A A' : X ≃ₜ X)
    (hs : ∀ x, h (A x) = A' (h x)) (n : ℕ) (x : X) :
    (A' : X → X)^[n] (h x) = h ((A : X → X)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hs, ih]

theorem OMA.plaque_23734 {X : Type} [TopologicalSpace X] (h A A' : X ≃ₜ X)
    (hs : ∀ x, h (A x) = A' (h x)) (E : Set (X × X)) (R : Set X) (x : X) :
    OMA.S_mo_23734.plaque A' ((h.prodCongr h) '' E) (h '' R) (h x) =
      h '' OMA.S_mo_23734.plaque A E R x := by
  ext z
  obtain ⟨y, rfl⟩ := h.surjective z
  simp only [OMA.S_mo_23734.plaque, Set.mem_setOf_eq, h.injective.mem_set_image,
    OMA.iter_23734 h A A' hs, OMA.memE_23734]

theorem OMA.symm_23734 {X : Type} [TopologicalSpace X] (h T T' : X ≃ₜ X)
    (hs : ∀ x, h (T x) = T' (h x)) : ∀ x, h (T.symm x) = T'.symm (h x) := by
  intro x
  apply T'.injective
  rw [← hs, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem OMA.solution : type_of% @OMA.S_mo_23734.main := by
  intro X _ T T' h hsc k E R hL hM
  have hs : ∀ x, h (T x) = T' (h x) := fun x => hsc x
  have hs' := OMA.symm_23734 h T T' hs
  have hu : h '' (Set.univ : Set X) = Set.univ := Set.image_univ_of_surjective h.surjective
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := hM
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (h.prodCongr h).isOpenMap E hL1
  · intro x
    obtain ⟨x0, rfl⟩ := h.surjective x
    exact (OMA.memE_23734 h E x0 x0).2 (hL2 x0)
  · intro x y hxy
    obtain ⟨x0, rfl⟩ := h.surjective x
    obtain ⟨y0, rfl⟩ := h.surjective y
    rw [OMA.memE_23734] at hxy ⊢
    exact hL3 _ _ hxy
  · intro x y h1 h2
    obtain ⟨x0, rfl⟩ := h.surjective x
    rw [← hu, OMA.plaque_23734 h T T' hs] at h1
    rw [← hu, OMA.plaque_23734 h T.symm T'.symm hs'] at h2
    obtain ⟨y0, hy0, rfl⟩ := h1
    rw [h.injective.mem_set_image] at h2
    rw [hL4 x0 y0 hy0 h2]
  · intro x
    obtain ⟨x0, rfl⟩ := h.surjective x
    obtain ⟨i, hi⟩ := hM1 x0
    exact ⟨i, Set.mem_image_of_mem h hi⟩
  · intro i
    refine ⟨(hM2 i).1.image h, ?_⟩
    simp only
    rw [← h.image_interior, ← h.image_closure, (hM2 i).2]
  · intro i j hij
    simp only
    rw [← h.image_interior, ← h.image_interior]
    exact (Set.disjoint_image_iff h.injective).2 (hM3 i j hij)
  · intro i x hx y hy
    obtain ⟨x0, hx0, rfl⟩ := hx
    obtain ⟨y0, hy0, rfl⟩ := hy
    obtain ⟨hE, z0, hz0, hzu⟩ := hM4 i x0 hx0 y0 hy0
    refine ⟨(OMA.memE_23734 h E x0 y0).2 hE, h z0, ?_, ?_⟩
    · simp only
      rw [OMA.plaque_23734 h T T' hs, OMA.plaque_23734 h T.symm T'.symm hs']
      exact ⟨Set.mem_image_of_mem h hz0.1, Set.mem_image_of_mem h hz0.2⟩
    · intro z hz
      simp only at hz
      rw [OMA.plaque_23734 h T T' hs, OMA.plaque_23734 h T.symm T'.symm hs'] at hz
      obtain ⟨z1, hz1, rfl⟩ := hz.1
      have hz2 := hz.2
      rw [h.injective.mem_set_image] at hz2
      rw [hzu z1 ⟨hz1, hz2⟩]
  · intro i j x hx hTx
    simp only at hx hTx ⊢
    obtain ⟨x0, rfl⟩ := h.surjective x
    rw [← h.image_interior, h.injective.mem_set_image] at hx
    rw [← hs, ← h.image_interior, h.injective.mem_set_image] at hTx
    obtain ⟨hA, hB⟩ := hM5 i j x0 hx hTx
    constructor
    · intro y hy
      rw [OMA.plaque_23734 h T T' hs] at hy
      obtain ⟨y0, hy0, rfl⟩ := hy
      rw [← hs, ← hs, OMA.plaque_23734 h T T' hs]
      exact Set.mem_image_of_mem h (hA y0 hy0)
    · intro y hy
      rw [← hs, OMA.plaque_23734 h T.symm T'.symm hs'] at hy
      obtain ⟨y0, hy0, rfl⟩ := hy
      rw [← hs', OMA.plaque_23734 h T.symm T'.symm hs']
      exact Set.mem_image_of_mem h (hB y0 hy0)
  · intro δ hδ hd i
    refine Metric.hausdorffDist_le_of_mem_dist hδ (fun x hx => ⟨h x, Set.mem_image_of_mem h hx, hd x⟩) ?_
    rintro _ ⟨x0, hx0, rfl⟩
    exact ⟨x0, hx0, by rw [dist_comm]; exact hd x0⟩
