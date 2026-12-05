import OMAStatements.S_mo_506274
import Mathlib

/-!
Proof. In `A = k[X]/(Pⁿ)` with `P` irreducible (hence prime) and `n ≥ 1`, the nilradical is
`(P)/(Pⁿ)`, so `A / nil(A) ≅ k[X]/(P)`. A ring isomorphism maps the nilradical onto the
nilradical, hence induces an isomorphism of the quotients by the nilradicals.
-/

namespace OMA.P506274

open Polynomial

lemma nil_eq {k : Type} [Field k] (P : k[X]) (hP : Irreducible P) (n : ℕ) (hn : 0 < n) :
    nilradical (k[X] ⧸ Ideal.span {P ^ n}) =
      (Ideal.span {P}).map (Ideal.Quotient.mk (Ideal.span {P ^ n})) := by
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mem_nilradical, Ideal.mem_quotient_iff_mem_sup]
  have hle : Ideal.span {P ^ n} ≤ Ideal.span {P} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self P hn.ne'
  rw [sup_eq_left.2 hle, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨m, hm⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm
    exact hP.prime.dvd_of_dvd_pow ((dvd_pow_self P hn.ne').trans hm)
  · intro h
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd h n

noncomputable def resEquiv {k : Type} [Field k] (P : k[X]) (hP : Irreducible P) (n : ℕ) (hn : 0 < n) :
    (k[X] ⧸ Ideal.span {P ^ n}) ⧸ nilradical (k[X] ⧸ Ideal.span {P ^ n}) ≃+*
      k[X] ⧸ Ideal.span {P} :=
  (Ideal.quotEquivOfEq (nil_eq P hP n hn)).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (by
      rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_self P hn.ne'))

lemma nil_map {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    nilradical B = (nilradical A).map e := by
  ext y
  rw [← Ideal.comap_symm, Ideal.mem_comap, mem_nilradical, mem_nilradical]
  constructor
  · intro h
    exact h.map e.symm
  · intro h
    simpa using h.map e

end OMA.P506274

open OMA.P506274 in
theorem OMA.solution : type_of% @OMA.S_mo_506274.main := by
  intro k _ P₁ P₂ n h1 h2 hn ⟨e⟩
  have hn0 : 0 < n := by omega
  exact ⟨((resEquiv P₁ h1 n hn0).symm.trans
    (Ideal.quotientEquiv _ _ e (nil_map e))).trans (resEquiv P₂ h2 n hn0)⟩
