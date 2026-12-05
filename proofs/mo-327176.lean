import OMAStatements.S_mo_327176
import Mathlib

-- Problem: weak approximation with S-integers (MathOverflow 327176)
-- If β is integral at every finite place other than (t) and -β lies in the maximal ideal at (t),
-- then β is integral at every finite place, so β is a polynomial p with t ∣ p. At infinity,
-- 1 - p has valuation exp(deg) ≥ 1 unless 1 - p = 0; so p = 1, contradicting t ∣ p.

open IsDedekindDomain HeightOneSpectrum in
open OMA.S_mo_327176 in
theorem OMA.solution : type_of% @OMA.S_mo_327176.main := by
  intro k _ _ _ ⟨β, h1, h2, h3⟩
  rw [zero_sub, Valuation.map_neg] at h2
  have hle : ∀ v : HeightOneSpectrum (Polynomial k), v.valuation (RatFunc k) β ≤ 1 := by
    intro v
    by_cases hv : v = Polynomial.idealX k
    · subst hv
      exact h2.le
    · exact h1 v hv
  obtain ⟨p, rfl⟩ := mem_integers_of_valuation_le_one (R := Polynomial k) (RatFunc k) β hle
  rw [valuation_lt_one_iff_mem, Polynomial.idealX_span, Ideal.mem_span_singleton] at h2
  have hp : 1 - p = 0 := by
    by_contra hne
    have e : (1 : RatFunc k) - algebraMap (Polynomial k) (RatFunc k) p =
        algebraMap (Polynomial k) (RatFunc k) (1 - p) := by
      rw [map_sub, map_one]
    rw [e, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial (F := k) hne,
      ← WithZero.exp_zero, WithZero.exp_lt_exp] at h3
    omega
  have hp1 : p = 1 := by
    have := sub_eq_zero.1 hp
    exact this.symm
  rw [hp1, Polynomial.X_dvd_iff] at h2
  simp at h2
