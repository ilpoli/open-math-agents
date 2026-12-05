import OMAStatements.S_mo_117296

-- Problem: primes dividing values of the p-th cyclotomic polynomial
-- Upstream: statements/mo-117296.lean (declaration OMA.S_mo_117296.main)
-- Work in ZMod l. If x is not 1 and the geometric sum vanishes then x^p = 1, so x
-- has order p, which divides l - 1. If x = 1 the sum is p, so l = p. Conversely
-- n = 1 handles l = p, and an element of order p among the units of ZMod l,
-- which exists by Cauchy when p divides l - 1, makes the geometric sum vanish.

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  have core : ∀ p ℓ : ℕ, p.Prime → ℓ.Prime →
      ((∃ n : ℤ, (ℓ : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i) ↔ (ℓ = p ∨ ℓ ≡ 1 [MOD p])) := by
    intro p ℓ hp hℓ
    haveI := Fact.mk hℓ
    haveI := Fact.mk hp
    constructor
    · rintro ⟨n, hn⟩
      have hs : ∑ i ∈ Finset.range p, (n : ZMod ℓ) ^ i = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hn
        push_cast at h
        exact h
      by_cases hx1 : (n : ZMod ℓ) = 1
      · left
        rw [hx1] at hs
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
        exact (Nat.prime_dvd_prime_iff_eq hℓ hp).mp ((ZMod.natCast_eq_zero_iff p ℓ).mp hs)
      · right
        have hxp : (n : ZMod ℓ) ^ p = 1 := by
          have h := mul_geom_sum (n : ZMod ℓ) p
          rw [hs, mul_zero] at h
          exact (sub_eq_zero.mp h.symm)
        have hx0 : (n : ZMod ℓ) ≠ 0 := by
          intro h0
          rw [h0, zero_pow hp.ne_zero] at hxp
          exact zero_ne_one hxp
        have hord : orderOf (n : ZMod ℓ) = p := by
          rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hxp) with h | h
          · exact absurd (orderOf_eq_one_iff.mp h) hx1
          · exact h
        have hd : p ∣ ℓ - 1 := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
        exact ((Nat.modEq_iff_dvd' hℓ.one_lt.le).mpr hd).symm
    · rintro (rfl | h)
      · refine ⟨1, ?_⟩
        simp
      · have hd : p ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_lt.le).mp h.symm
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := (ZMod ℓ)ˣ) p
          (by rw [ZMod.card_units ℓ]; exact hd)
        have hxp : ((g : ZMod ℓ)) ^ p = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
        have hx1 : (g : ZMod ℓ) ≠ 1 := by
          intro h1
          have hg1 : g = 1 := Units.ext h1
          rw [hg1, orderOf_one] at hg
          exact hp.one_lt.ne hg
        have hs : ∑ i ∈ Finset.range p, (g : ZMod ℓ) ^ i = 0 := by
          have h2 := mul_geom_sum (g : ZMod ℓ) p
          rw [hxp, sub_self] at h2
          exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hx1)
        refine ⟨((g : ZMod ℓ).val : ℤ), ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hs
  intro p ℓ hp hℓ
  exact core p ℓ hp hℓ
