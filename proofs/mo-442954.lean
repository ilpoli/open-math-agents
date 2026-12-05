import OMAStatements.S_mo_442954
import Mathlib

namespace OMA.P_mo_442954

open OMA.S_mo_442954
open scoped BigOperators nonZeroDivisors

variable {K : Type*} [Field K] {n m : ℕ}

private def Clears (g : Fin m → Fractions K n) (s : Series K n) : Prop :=
  ∀ j, ∃ a : Series K n, includeSeries a = includeSeries s * g j

private theorem clears_expansion {g : Fin m → Fractions K n} {s : Series K n}
    (hs : Clears g s) {f : Fractions K n} (hf : HasPolynomialExpansion g f) :
    ∃ a : Series K n, includeSeries a = includeSeries s * f := by
  classical
  obtain ⟨p, rfl⟩ := hf
  choose a ha using hs
  refine ⟨∑ j, (p j).toMvPowerSeries * a j, ?_⟩
  simp only [map_sum, map_mul, ha, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem generator_expansion (g : Fin m → Fractions K n) (j : Fin m) :
    HasPolynomialExpansion g (g j) := by
  classical
  refine ⟨fun k => if k = j then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem clears_pderiv {g : Fin m → Fractions K n}
    (stable : ∀ (i : Fin n) (a b : Series K n), b ≠ 0 →
      HasPolynomialExpansion g (includeSeries a / includeSeries b) →
      HasPolynomialExpansion g (fractionDerivative i a b))
    (i : Fin n) {s : Series K n} (hs : Clears g s) :
    Clears g (MvPowerSeries.pderiv K i s) := by
  intro j
  by_cases hz : s = 0
  · subst s
    exact ⟨0, by simp⟩
  obtain ⟨a, ha⟩ := hs j
  have hnonzero : includeSeries s ≠ 0 := by
    change algebraMap (Series K n) (Fractions K n) s ≠ 0
    exact fun he => hz (IsFractionRing.injective (Series K n) (Fractions K n) (by simpa using he))
  have hquot : includeSeries a / includeSeries s = g j :=
    (div_eq_iff hnonzero).2 (ha.trans (mul_comm _ _))
  have hd := stable i a s hz (hquot.symm ▸ generator_expansion g j)
  obtain ⟨b, hb⟩ := clears_expansion hs hd
  have hmul : includeSeries s * fractionDerivative i a s =
      includeSeries (MvPowerSeries.pderiv K i a) -
        includeSeries (MvPowerSeries.pderiv K i s) * g j := by
    unfold fractionDerivative
    rw [← hquot]
    field_simp [hnonzero] <;> ring
  refine ⟨MvPowerSeries.pderiv K i a - b, ?_⟩
  rw [map_sub, hb, hmul]
  ring

private theorem clears_unit [CharZero K] {g : Fin m → Fractions K n}
    (closed : ∀ (i : Fin n) (s : Series K n), Clears g s →
      Clears g (MvPowerSeries.pderiv K i s))
    (d : Fin n →₀ ℕ) (s : Series K n) (hs : Clears g s)
    (hd : MvPowerSeries.coeff d s ≠ 0) :
    ∃ u : Series K n, IsUnit u ∧ Clears g u := by
  classical
  induction d using Finsupp.induction generalizing s with
  | zero =>
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hd
    exact ⟨s, MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd), hs⟩
  | single_add i r d _ _ ih =>
    have aux (k : ℕ) (s : Series K n) (hs : Clears g s)
        (hc : MvPowerSeries.coeff (d + Finsupp.single i k) s ≠ 0) :
        ∃ u : Series K n, IsUnit u ∧ Clears g u := by
      induction k generalizing s with
      | zero =>
        exact ih s hs (by simpa using hc)
      | succ k ihk =>
        apply ihk (MvPowerSeries.pderiv K i s) (closed i s hs)
        rw [MvPowerSeries.coeff_pderiv]
        refine mul_ne_zero ?_ ?_
        · simpa only [Nat.succ_eq_add_one, Finsupp.single_add, add_assoc] using hc
        · exact_mod_cast Nat.succ_ne_zero ((d + Finsupp.single i k) i)
    exact aux r s hs (by simpa only [add_comm] using hd)

private theorem has_unit_denominator [CharZero K] {g : Fin m → Fractions K n}
    (closed : ∀ (i : Fin n) (s : Series K n), Clears g s →
      Clears g (MvPowerSeries.pderiv K i s)) :
    ∃ u : Series K n, IsUnit u ∧ Clears g u := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (Series K n)⁰ g
  have hsz : (s : Series K n) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  obtain ⟨d, hd⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero _).mp hsz
  apply clears_unit closed d (s : Series K n) _ hd
  intro j
  obtain ⟨a, ha⟩ := hs j
  exact ⟨a, by simpa [Algebra.smul_def, includeSeries] using ha⟩

end OMA.P_mo_442954

open OMA.S_mo_442954 OMA.P_mo_442954 in
theorem OMA.solution : type_of% @OMA.S_mo_442954.main := by
  intro K _ _ n f hf
  obtain ⟨m, g, hg, stable⟩ := hf
  obtain ⟨s, ⟨u, hu⟩, hs⟩ := has_unit_denominator (fun i _ hs => clears_pderiv stable i hs)
  obtain ⟨a, ha⟩ := clears_expansion hs hg
  refine ⟨(↑(u⁻¹ : (Series K n)ˣ) : Series K n) * a, ?_⟩
  rw [map_mul, ha, ← hu, ← mul_assoc, ← map_mul]
  simp
