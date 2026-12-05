import OMAStatements.S_mo_510062
import Mathlib

open MvPolynomial OMA.S_mo_510062

lemma mo510062_unit {K : Type*} [Field K] (v : Valuation K Value) (x : v.valuationSubring)
    (hx : IsUnit x) : v (x : K) = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : v ((u : v.valuationSubring) : K) ≤ 1 := (u : v.valuationSubring).2
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : K) ≤ 1 :=
    ((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring).2
  have hprod : v ((u : v.valuationSubring) : K) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : K) = 1 := by
    rw [← map_mul]
    have : ((u : v.valuationSubring) : K) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : K) = 1 := by
      change (((u * u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : K) = 1
      rw [mul_inv_cancel]; rfl
    rw [this, map_one]
  by_contra hne
  have hlt := lt_of_le_of_ne h1 hne
  have h3 : v ((u : v.valuationSubring) : K) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : K) ≤
      v ((u : v.valuationSubring) : K) * 1 := by gcongr
  rw [hprod, mul_one] at h3
  exact absurd (lt_of_le_of_lt h3 hlt) (lt_irrefl _)

theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by
  intro K _ n v s hs1 _ _ W _ I
  set S := initialForms v s W I with hS
  have hzero : (0 : MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) ∈ S :=
    Or.inl rfl
  have hunit : ∀ F : MvPolynomial (Fin n) v.valuationSubring,
      map (IsLocalRing.residue _) F ≠ 0 → ∃ m, v ((coeff m F : v.valuationSubring) : K) = 1 := by
    intro F hF
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hF
    rw [MvPolynomial.coeff_map] at hm
    exact ⟨m, mo510062_unit v _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hm)⟩
  have hrC : ∀ c : K, rescale W (C c) = C c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  let Winv : Fin n → Kˣ := fun i => (W i)⁻¹
  have hinv : ∀ g, rescale W (rescale Winv g) = g := by
    intro g
    have : (rescale W).comp (rescale Winv) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, rescale, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
        Winv, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
    exact congrArg (fun φ => φ g) this
  have hadd : ∀ p q, p ∈ S → q ∈ S → p + q ∈ S := by
    rintro p q (rfl | ⟨f1, hf1, c1, F1, hc1, hF1, hu1, rfl⟩)
      (rfl | ⟨f2, hf2, c2, F2, hc2, hF2, hu2, rfl⟩)
    · rw [add_zero]; exact hzero
    · rw [zero_add]; exact Or.inr ⟨f2, hf2, c2, F2, hc2, hF2, hu2, rfl⟩
    · rw [add_zero]; exact Or.inr ⟨f1, hf1, c1, F1, hc1, hF1, hu1, rfl⟩
    · by_cases h : map (IsLocalRing.residue _) F1 + map (IsLocalRing.residue _) F2 = 0
      · exact Or.inl h
      · right
        refine ⟨C c1 * f1 + C c2 * f2, I.add_mem (I.mul_mem_left _ hf1) (I.mul_mem_left _ hf2),
          1, F1 + F2, by rw [map_one, hs1], ?_, hunit _ (by rwa [map_add]), by rw [map_add]⟩
        rw [map_add, hF1, hF2, map_add, map_mul, map_mul, hrC, hrC, C_1, one_mul]
  have hsmul : ∀ q p, p ∈ S → q * p ∈ S := by
    rintro q p (rfl | ⟨f, hf, c, F, hc, hF, -, rfl⟩)
    · rw [mul_zero]; exact hzero
    obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective q
    by_cases h : map (IsLocalRing.residue _) Q * map (IsLocalRing.residue _) F = 0
    · exact Or.inl h
    · right
      refine ⟨rescale Winv (map v.valuationSubring.subtype Q) * f, I.mul_mem_left _ hf, c, Q * F,
        hc, ?_, hunit _ (by rwa [map_mul]), by rw [map_mul]⟩
      rw [map_mul, hF, map_mul (rescale W), hinv]
      ring
  let J : Ideal (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) :=
    { carrier := S
      add_mem' := fun {p q} hp hq => hadd p q hp hq
      zero_mem' := hzero
      smul_mem' := fun q p hp => hsmul q p hp }
  have hJ : Ideal.span S = J := by
    apply le_antisymm
    · exact Ideal.span_le.mpr (fun x hx => hx)
    · exact fun x hx => Ideal.subset_span hx
  rw [hJ]
  rfl
