import OMAStatements.S_mo_504074
import Mathlib

/-!
# Three square-zero elements with nonzero product

In (Z/729)[X] modulo X^4 + 81 and 9 X^2, take 3 X, X^2 - 9,
and X^2 + 9. To detect their product, the linear functional
[X] - 81 [X^5] annihilates both relations and all their multiples.

The construction is the p = 3 case of Example 3.5 in Hochster, Jeffries, KC and
Singh, On an ideal membership problem (https://arxiv.org/abs/2610.10200).
Their third element is 6 X. The factor 2 is a unit modulo 729.

Question: https://mathoverflow.net/questions/504074
Lean formalization: @ilpoli
-/

open OMA.S_mo_504074
noncomputable section
open Polynomial
open scoped Polynomial

private abbrev R := ZMod 729
private abbrev P := MvPolynomial (Fin 1) R
private abbrev X₀ : P := MvPolynomial.X 0
private abbrev J : Ideal P := Ideal.span {X₀^4+81, 9*X₀^2}

/-- Extract the coefficient of X, with a correction from X^5 after using X^4 = -81. -/
private def test (h : R[X]) : R := h.coeff 1 - 81 * h.coeff 5

private lemma vanish (a b : R[X]) : test (a * (X ^ 4 + 81) + b * (9 * X ^ 2)) = 0 := by
  simp [test, mul_add, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  ring_nf
  simp [show (6561 : R) = 0 by decide, show (729 : R) = 0 by decide]

private lemma survives : (3*X₀)*((X₀^2-9)*(X₀^2+9)) ∉ J := by
  intro h
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp h
  let e : P →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have ex : e X₀ = X := MvPolynomial.eval₂Hom_X' _ _ _
  have eqn := congrArg e he
  simp only [map_add, map_sub, map_pow, map_ofNat, map_mul, ex] at eqn
  have ht := vanish (e a) (e b)
  rw [eqn] at ht
  have ep : (3*X : R[X])*((X^2-9)*(X^2+9)) = X^5 * 3 - X*243 := by ring
  rw [ep] at ht
  norm_num [test, Polynomial.coeff_X_pow, Polynomial.coeff_X] at ht
  exact (by decide : (486 : R) ≠ 0) ht

private def rel (i : Fin 2) : MvPolynomial (Fin 1) ℤ :=
  if i = 0 then (MvPolynomial.X 0)^4 + 81 else 9 * (MvPolynomial.X 0)^2

private lemma relIdeal :
    Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom R) (rel i))) = J := by
  congr 1
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [rel, X₀]
  · intro hu
    rcases hu with hu | hu
    · exact ⟨0, by simpa [rel, X₀] using hu.symm⟩
    · have h : u = 9*X₀^2 := hu
      exact ⟨1, by simpa [rel, X₀] using h.symm⟩

private lemma triple {A : Type*} [CommRing A] (a b c : A)
    (ha : a^2=0) (hb : b^2=0) (hc : c^2=0) (hp : a*(b*c) ≠ 0) :
    ∃ S : Finset A, (∀ g ∈ S, g^2=0) ∧ S.prod id ≠ 0 ∧ S.card = 3 := by
  classical
  have ab : a ≠ b := by rintro rfl; apply hp; rw [← mul_assoc, ← sq, ha, zero_mul]
  have bc : b ≠ c := by rintro rfl; apply hp; rw [← sq, hb, mul_zero]
  have ac : a ≠ c := by rintro rfl; apply hp; rw [mul_left_comm, ← sq, ha, mul_zero]
  exact ⟨{a,b,c}, by simp [ha,hb,hc], by simpa [ab,bc,ac] using hp, by simp [ab,bc,ac]⟩

theorem OMA.solution : type_of% @OMA.S_mo_504074.main := by
  refine ⟨729,1,2,2,rel,?_⟩
  unfold PolyQuot
  rw [relIdeal]
  let q := Ideal.Quotient.mk J
  let t := q X₀
  have h₁ : t^4 + 81 = 0 := by
    have hm : X₀^4+81 ∈ J := Ideal.subset_span (by simp)
    simpa only [t, q, map_pow, map_mul, map_add, map_sub, map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have h₂ : 9*t^2 = 0 := by
    have hm : 9*X₀^2 ∈ J := Ideal.subset_span (by simp)
    simpa only [t, q, map_pow, map_mul, map_add, map_sub, map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have ha : (3*t)^2 = 0 := by linear_combination h₂
  have hb : (t^2-9)^2 = 0 := by linear_combination h₁ - 2*h₂
  have hc : (t^2+9)^2 = 0 := by linear_combination h₁ + 2*h₂
  have hp : (3*t)*((t^2-9)*(t^2+9)) ≠ 0 := by
    simpa only [t, q, map_pow, map_mul, map_add, map_sub, map_ofNat] using (mt Ideal.Quotient.eq_zero_iff_mem.mp survives)
  obtain ⟨S,hs,hp',hcard⟩ := triple _ _ _ ha hb hc hp
  exact ⟨S, by decide, by decide, by decide, by decide, hs, hp', by rw [hcard]; decide⟩

end
