import OMAStatements.S_mo_240144
import Mathlib

namespace OMA.P240144
open OMA.S_mo_240144 Polynomial

lemma sq_closed {A : Type} [CommRing A] [Algebra K A] (δ : Derivation K A A) (a : A) :
    δ (a * a) = 0 := by
  rw [Derivation.leibniz, ← two_smul K (a • δ a)]
  have h2 : (2 : K) = 0 := rfl
  rw [h2, zero_smul]

lemma no_sq (c : K) : (X * X : K[X]) ≠ C c := by
  intro h
  have := congrArg (fun q : K[X] => q.coeff 2) h
  simp [← sq, coeff_X_pow, coeff_C] at this

theorem sol : type_of% @OMA.S_mo_240144.main := by
  constructor
  · rintro ⟨A, _, _, δ, φ, hφ, -, hcomm, hcoh⟩
    obtain ⟨a, ha⟩ := hφ (TrivSqZeroExt.inl X)
    obtain ⟨c, b, hab⟩ := hcoh _ (sq_closed δ a)
    have h := congrArg φ hab
    rw [map_mul, map_add, AlgHom.commutes, hcomm, ha] at h
    have h2 := congrArg TrivSqZeroExt.fst h
    simp [strictDifferential] at h2
    first
      | exact no_sq c (h2.trans rfl)
      | exact no_sq c (by simpa [TrivSqZeroExt.algebraMap_eq_inl', Polynomial.algebraMap_eq] using h2)
      | exact no_sq c (by simpa [TrivSqZeroExt.algebraMap_eq_inl, Polynomial.algebraMap_eq] using h2)
  · rintro ⟨A, _, _, δ, φ, hφ, -, hcomm, hcoh⟩
    obtain ⟨a, ha⟩ := hφ (MvPolynomial.X false)
    obtain ⟨c, b, hab⟩ := hcoh _ (sq_closed δ a)
    have h := congrArg φ hab
    rw [map_mul, map_add, AlgHom.commutes, hcomm, ha] at h
    have h2 := congrArg (MvPolynomial.aeval (fun i : Bool => if i then (0 : K[X]) else X)) h
    simp [gradedDifferential] at h2
    exact no_sq c (by simpa using h2)

end OMA.P240144

theorem OMA.solution : type_of% @OMA.S_mo_240144.main := OMA.P240144.sol
