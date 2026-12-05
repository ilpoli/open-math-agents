import OMAStatements.S_mo_177195

namespace OMA.P_mo_177195

open NumberField TensorProduct

/-- The Gaussian rationals `ℚ(i)` as a concrete two-coordinate structure over `ℚ`. -/
private structure Qi where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace Qi

lemma ext {x y : Qi} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨hre, him⟩

def zero : Qi := ⟨0, 0⟩
def one : Qi := ⟨1, 0⟩
def add (x y : Qi) : Qi := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Qi) : Qi := ⟨-x.re, -x.im⟩
def sub (x y : Qi) : Qi := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : Qi) : Qi := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def normSq (x : Qi) : ℚ := x.re ^ 2 + x.im ^ 2
def inv (x : Qi) : Qi := ⟨x.re / normSq x, -x.im / normSq x⟩

instance : Zero Qi := ⟨zero⟩
instance : One Qi := ⟨one⟩
instance : Add Qi := ⟨add⟩
instance : Neg Qi := ⟨neg⟩
instance : Sub Qi := ⟨sub⟩
instance : Mul Qi := ⟨mul⟩
instance : Inv Qi := ⟨inv⟩

@[simp] lemma zero_re : (0 : Qi).re = 0 := rfl
@[simp] lemma zero_im : (0 : Qi).im = 0 := rfl
@[simp] lemma one_re : (1 : Qi).re = 1 := rfl
@[simp] lemma one_im : (1 : Qi).im = 0 := rfl
@[simp] lemma add_re (x y : Qi) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Qi) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Qi) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Qi) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Qi) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Qi) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : Qi) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : Qi) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma inv_re (x : Qi) : x⁻¹.re = x.re / normSq x := rfl
@[simp] lemma inv_im (x : Qi) : x⁻¹.im = -x.im / normSq x := rfl

lemma normSq_eq_zero_iff (x : Qi) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre : 0 ≤ x.re ^ 2 := sq_nonneg x.re
    have him : 0 ≤ x.im ^ 2 := sq_nonneg x.im
    have h1 : x.re ^ 2 = 0 := by unfold normSq at h; linarith
    have h2 : x.im ^ 2 = 0 := by unfold normSq at h; linarith
    exact ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
  · rintro rfl
    simp [normSq]

noncomputable instance : Field Qi where
  add := (· + ·)
  add_assoc a b c := by apply ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one := 1
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := by apply ext <;> rfl
  natCast_succ n := by apply ext <;> simp [add_re, add_im]
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply ext
    · change (Int.negSucc n : ℚ) = -((n + 1 : ℕ) : ℚ)
      simp [Int.cast_negSucc]
    · change (0 : ℚ) = -0
      simp
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congr_arg Qi.re h
    simp at this⟩
  inv := Inv.inv
  mul_inv_cancel x hx := by
    have hn : x.re ^ 2 + x.im ^ 2 ≠ 0 := mt (normSq_eq_zero_iff x).mp hx
    apply ext
    · change x.re * (x.re / (x.re ^ 2 + x.im ^ 2)) -
        x.im * (-x.im / (x.re ^ 2 + x.im ^ 2)) = 1
      field_simp [hn]
      ring
    · change x.re * (-x.im / (x.re ^ 2 + x.im ^ 2)) +
        x.im * (x.re / (x.re ^ 2 + x.im ^ 2)) = 0
      field_simp [hn]
      ring
  inv_zero := by apply ext <;> simp [normSq]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  ratCast q := ⟨q, 0⟩
  ratCast_def q := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hd2 : (q.den : ℚ) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
    apply ext
    · change q = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 + 0 ^ 2)) -
        0 * (-0 / ((q.den : ℚ) ^ 2 + 0 ^ 2))
      conv_lhs => rw [← Rat.num_div_den q]
      field_simp [hd, hd2]
      ring
    · change (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) ^ 2 + 0 ^ 2)) +
        0 * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 + 0 ^ 2))
      ring

@[simp] lemma natCast_re (n : ℕ) : (n : Qi).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Qi).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Qi).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Qi).im = 0 := rfl
@[simp] lemma ratCast_re (q : ℚ) : (q : Qi).re = q := rfl
@[simp] lemma ratCast_im (q : ℚ) : (q : Qi).im = 0 := rfl
@[simp] lemma two_re : (2 : Qi).re = 2 := by
  rw [← one_add_one_eq_two, add_re, one_re]
  norm_num
@[simp] lemma two_im : (2 : Qi).im = 0 := by
  rw [← one_add_one_eq_two, add_im, one_im]
  norm_num

instance : CharZero Qi := ⟨fun a b h => by
  have hre : ((a : Qi).re) = ((b : Qi).re) := congr_arg Qi.re h
  simp only [natCast_re] at hre
  exact_mod_cast hre⟩

@[simp] lemma algebraMap_re (q : ℚ) : (algebraMap ℚ Qi q).re = q := rfl
@[simp] lemma algebraMap_im (q : ℚ) : (algebraMap ℚ Qi q).im = 0 := rfl

lemma algebraMap_injective : Function.Injective (algebraMap ℚ Qi) := by
  intro a b h
  exact congr_arg Qi.re h

noncomputable def equivProd : Qi ≃ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl
  map_smul' q x := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    ext
    · simp
    · simp

instance : NumberField Qi where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.equiv equivProd.symm

end Qi

private lemma rat_isInt_of_sq_isInt (q : ℚ) (h : ∃ m : ℤ, (m : ℚ) = q ^ 2) :
    ∃ n : ℤ, (n : ℚ) = q := by
  rcases h with ⟨m, hm⟩
  have hden : q.den = 1 := by
    have hq : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have := congr_arg (fun z : ℚ => z * (q.den : ℚ) ^ 2) hm.symm
      rw [← Rat.num_div_den q] at this
      field_simp [hd] at this
      linarith
    have hz : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by exact_mod_cast hq
    have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨m * q.den, by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_pow] using this
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
    exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa [mul_one] using hdvd_nat))
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden]
  simp

private lemma re_isInt_of_isIntegral (x : Qi) (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, (n : ℚ) = x.re := by
  by_cases him : x.im = 0
  · have hxeq : x = algebraMap ℚ Qi x.re := Qi.ext rfl him
    rw [hxeq] at hx
    have hxrat : IsIntegral ℤ x.re :=
      (isIntegral_algebraMap_iff Qi.algebraMap_injective).mp hx
    exact IsIntegrallyClosed.isIntegral_iff.mp hxrat
  · set q : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C (2 * x.re) * Polynomial.X + Polynomial.C (Qi.normSq x)
    have hdeg1 : (Polynomial.C (2 * x.re) * Polynomial.X).degree <
        (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      calc (Polynomial.C (2 * x.re) * Polynomial.X).degree
          ≤ (Polynomial.C (2 * x.re)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by simp
    have hdeg_sub : (Polynomial.X ^ 2 - Polynomial.C (2 * x.re) * Polynomial.X).degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
      simp
    have hdeg0 : (Polynomial.C (Qi.normSq x) : Polynomial ℚ).degree <
        (Polynomial.X ^ 2 - Polynomial.C (2 * x.re) * Polynomial.X).degree := by
      rw [hdeg_sub]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hq_monic : q.Monic :=
      ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg0
    have hq_deg : q.natDegree = 2 := by
      dsimp only [q]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg0, sub_eq_add_neg,
        Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hdeg1),
        Polynomial.natDegree_X_pow]
    have hq_eval : Polynomial.aeval x q = 0 := by
      dsimp only [q]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      apply Qi.ext <;> simp [Qi.normSq, pow_two] <;> ring
    have hq_no_root : ∀ t : ℚ, q.eval t ≠ 0 := by
      intro t ht
      dsimp only [q] at ht
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Qi.normSq] at ht
      have hsq : (t - x.re) ^ 2 + x.im ^ 2 = 0 := by linarith
      have him2 : x.im ^ 2 = 0 := by
        have h1 : 0 ≤ (t - x.re) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ x.im ^ 2 := sq_nonneg _
        linarith
      exact him (sq_eq_zero_iff.mp him2)
    have hq_irred : Irreducible q := by
      rw [irreducible_iff]
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hq_monic.ne_zero hab
        have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hq_monic.ne_zero hab
        have hsum : a.natDegree + b.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hq_deg]
        by_cases ha : a.natDegree = 0
        · left
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree ha0 ▸ by simp [ha])
        · by_cases hb : b.natDegree = 0
          · right
            exact Polynomial.isUnit_iff_degree_eq_zero.mpr
              (Polynomial.degree_eq_natDegree hb0 ▸ by simp [hb])
          · exfalso
            have ha1 : a.natDegree = 1 := by omega
            have hroot : ∃ t : ℚ, a.eval t = 0 := by
              refine ⟨-a.coeff 0 / a.coeff 1, ?_⟩
              have hlc : a.coeff 1 ≠ 0 := by
                rw [← ha1]
                exact Polynomial.leadingCoeff_ne_zero.mpr ha0
              have haeq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
              have hval := congr_arg (Polynomial.eval (-a.coeff 0 / a.coeff 1)) haeq
              rw [hval]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X]
              field_simp [hlc]
              ring
            rcases hroot with ⟨t, ht⟩
            have hqt : q.eval t = 0 := by rw [hab, Polynomial.eval_mul, ht, zero_mul]
            exact hq_no_root t hqt
    have hmin : minpoly ℚ x = q :=
      (minpoly.eq_of_irreducible_of_monic hq_irred hq_eval hq_monic).symm
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
    rw [hmin] at hmap
    have hcoeff1 := congr_arg (fun p : Polynomial ℚ => p.coeff 1) hmap
    have hcoeff0 := congr_arg (fun p : Polynomial ℚ => p.coeff 0) hmap
    simp only [Polynomial.coeff_map, eq_intCast] at hcoeff1 hcoeff0
    have hq1 : q.coeff 1 = -(2 * x.re) := by
      dsimp only [q]
      simp [Polynomial.coeff_X_pow]
    have hq0 : q.coeff 0 = Qi.normSq x := by
      dsimp only [q]
      simp [Polynomial.coeff_X_pow]
    rw [hq1] at hcoeff1
    rw [hq0] at hcoeff0
    set u : ℤ := -((minpoly ℤ x).coeff 1)
    set w : ℤ := (minpoly ℤ x).coeff 0
    have hu : (u : ℚ) = 2 * x.re := by
      dsimp only [u]
      push_cast
      linarith
    have hw : (w : ℚ) = x.re ^ 2 + x.im ^ 2 := hcoeff0.symm
    have hv_sq : ∃ m : ℤ, (m : ℚ) = (2 * x.im) ^ 2 := by
      refine ⟨4 * w - u ^ 2, ?_⟩
      push_cast
      rw [hw, hu]
      ring
    rcases rat_isInt_of_sq_isInt (2 * x.im) hv_sq with ⟨v, hv⟩
    have huv : u ^ 2 + v ^ 2 = 4 * w := by
      have hq_eq : ((u ^ 2 + v ^ 2 : ℤ) : ℚ) = ((4 * w : ℤ) : ℚ) := by
        push_cast
        rw [hu, hv, hw]
        ring
      exact_mod_cast hq_eq
    have hu_even : Even u := by
      rcases Int.even_or_odd u with he | ⟨k, hk⟩
      · exact he
      · exfalso
        rcases Int.even_or_odd v with ⟨l, hl⟩ | ⟨l, hl⟩
        · have : 4 * (k ^ 2 + k + l ^ 2) + 1 = 4 * w := by
            rw [hk, hl] at huv; linarith
          omega
        · have : 4 * (k ^ 2 + k + l ^ 2 + l) + 2 = 4 * w := by
            rw [hk, hl] at huv; linarith
          omega
    rcases hu_even with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2n : (2 : ℚ) * (n : ℚ) = (u : ℚ) := by
      have : (2 : ℤ) * n = u := by linarith
      exact_mod_cast this
    linarith

private lemma re_isInt_of_mem_empty_integer
    (x : (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 Qi))).integer Qi) :
    ∃ n : ℤ, (n : ℚ) = x.val.re := by
  have hxmem : x.val ∈ (algebraMap (𝓞 Qi) Qi).range :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one Qi x.val
      (fun v => x.property v (Set.notMem_empty v))
  rcases hxmem with ⟨r, hr⟩
  have hint : IsIntegral ℤ x.val := by
    rw [← hr]
    exact r.property
  exact re_isInt_of_isIntegral x.val hint

private lemma two_not_isUnit_A :
    ¬ IsUnit (2 : (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 Qi))).integer Qi) := by
  intro hu
  rcases hu.exists_right_inv with ⟨u, hu2⟩
  rcases re_isInt_of_mem_empty_integer u with ⟨n, hn⟩
  have hval : (2 : Qi) * u.val = 1 := by
    have h1 := congr_arg Subtype.val hu2
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, ← one_add_one_eq_two, Subalgebra.coe_add,
      Subalgebra.coe_one, one_add_one_eq_two] at h1
    exact h1
  have hre : 2 * u.val.re = 1 := by
    have := congr_arg Qi.re hval
    simpa using this
  have h2n : ((2 * n : ℤ) : ℚ) = (1 : ℤ) := by
    push_cast
    linarith
  have hz : (2 : ℤ) * n = 1 := by exact_mod_cast h2n
  omega

private def iQi : Qi := ⟨0, 1⟩

private lemma iQi_sq : iQi ^ 2 = -1 := by
  apply Qi.ext <;> simp [iQi, pow_two]

private lemma iQi_isIntegral : IsIntegral ℤ iQi := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
  · simp [Polynomial.eval₂_add, Polynomial.eval₂_one, iQi_sq]

private noncomputable def iA :
    (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 Qi))).integer Qi :=
  ⟨iQi, fun v _ => by
    have hmem : iQi = algebraMap (𝓞 Qi) Qi ⟨iQi, iQi_isIntegral⟩ := rfl
    rw [hmem]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ⟨iQi, iQi_isIntegral⟩⟩

private lemma iA_sq : iA ^ 2 = -1 := by
  apply Subtype.ext
  rw [Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one]
  exact iQi_sq

private lemma not_ringEquiv_pi_of_nilpotent {A B : Type} [CommRing A] [Field B] [Algebra A B]
    (a : A) (h2B : (2 : B) = 0) (ha_sq : a ^ 2 = -1)
    (reInt : A →ₗ[ℤ] ℤ) (hre : reInt (1 + a) = 1) :
    ∀ m : ℕ, IsEmpty (A ⊗[ℤ] B ≃+* (Fin m → B)) := by
  let Φ : A →ₗ[ℤ] B →ₗ[ℤ] B :=
    { toFun := fun x =>
        { toFun := fun y => reInt x • y
          map_add' := fun y₁ y₂ => smul_add _ _ _
          map_smul' := fun c y => by
            simp only [RingHom.id_apply]
            rw [smul_comm] }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext
        intro y
        change reInt (x₁ + x₂) • y = reInt x₁ • y + reInt x₂ • y
        rw [map_add, add_smul]
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro y
        change reInt (c • x) • y = c • (reInt x • y)
        rw [map_smul, smul_eq_mul, mul_smul] }
  set z : A ⊗[ℤ] B := (1 + a) ⊗ₜ[ℤ] (1 : B)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hval := congr_arg (TensorProduct.lift Φ) hz0
    rw [map_zero] at hval
    change reInt (1 + a) • (1 : B) = 0 at hval
    rw [hre, one_zsmul] at hval
    exact one_ne_zero hval
  have hz_sq : z ^ 2 = 0 := by
    dsimp only [z]
    rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hsqA : (1 + a) * (1 + a) = (2 : ℤ) • a := by
      have h1 : (1 + a) * (1 + a) = 1 + 2 * a + a ^ 2 := by ring
      rw [h1, ha_sq]
      simp [two_mul]
    rw [hsqA, TensorProduct.smul_tmul, two_zsmul, ← two_mul, mul_one, h2B, TensorProduct.tmul_zero]
  intro m
  refine ⟨fun e => ?_⟩
  have hez_sq : (e z) ^ 2 = 0 := by
    rw [← map_pow, hz_sq, map_zero]
  have hez0 : e z = 0 := by
    funext j
    have hj : (e z j) ^ 2 = 0 := congr_fun hez_sq j
    exact eq_zero_of_pow_eq_zero hj
  exact hz_ne (e.injective (by rw [hez0, map_zero]))

theorem main_disproof : ¬ (type_of% @OMA.S_mo_177195.main) := by
  intro hmain
  set S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 Qi)) := ∅
  let A := S.integer Qi
  have hspan_ne_top : Ideal.span ({(2 : A)} : Set A) ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    exact two_not_isUnit_A htop
  rcases Ideal.exists_le_maximal (Ideal.span ({(2 : A)} : Set A)) hspan_ne_top with
    ⟨𝔭, h𝔭_max, h2_le⟩
  have : 𝔭.IsMaximal := h𝔭_max
  have h2_mem : (2 : A) ∈ 𝔭 := h2_le (Ideal.subset_span (Set.mem_singleton _))
  let B := A ⧸ 𝔭
  let : Field B := Ideal.Quotient.field 𝔭
  have h2B : (2 : B) = 0 := by
    change Ideal.Quotient.mk 𝔭 (2 : A) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2_mem
  let reIntFun : A → ℤ := fun x => Classical.choose (re_isInt_of_mem_empty_integer x)
  have hreInt : ∀ x : A, ((reIntFun x : ℤ) : ℚ) = x.val.re :=
    fun x => Classical.choose_spec (re_isInt_of_mem_empty_integer x)
  let reInt : A →ₗ[ℤ] ℤ :=
    { toFun := reIntFun
      map_add' := fun x y => by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hreInt, hreInt, hreInt, Subalgebra.coe_add, Qi.add_re]
      map_smul' := fun c x => by
        apply Int.cast_injective (α := ℚ)
        simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul, hreInt]
        have hcoe : ((c • x : A) : Qi) = (c : Qi) * x.val := by
          rw [zsmul_eq_mul, Subalgebra.coe_mul]
          rfl
        rw [hcoe, Qi.mul_re, Qi.intCast_re, Qi.intCast_im, zero_mul, sub_zero] }
  have hre_one_add_iA : reInt (1 + iA) = 1 := by
    apply Int.cast_injective (α := ℚ)
    change ((reIntFun (1 + iA) : ℤ) : ℚ) = 1
    rw [hreInt, Subalgebra.coe_add, Subalgebra.coe_one, Qi.add_re, Qi.one_re]
    change (1 : ℚ) + iQi.re = 1
    simp [iQi]
  rcases hmain Qi S Set.finite_empty B with ⟨m, _, ⟨e⟩⟩
  exact (not_ringEquiv_pi_of_nilpotent iA h2B iA_sq reInt hre_one_add_iA m).false e

end OMA.P_mo_177195

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177195.main) :=
  OMA.P_mo_177195.main_disproof
