import OMAStatements.S_mo_253019

/-!
Introduce an indeterminate u and write the root equations as x_i^r = 1 - b_i u.
At u = 1/b_i, the next right-hand side has a simple zero, and all previously
adjoined roots can be evaluated as power series with nonzero constant term.
Eisenstein proves that each adjunction preserves primality. The last equation
uses the center u = 0. Substituting u = 1 - x_n^r then recovers the given ideal.
-/

noncomputable section

open scoped Polynomial PowerSeries
open Polynomial

namespace PrimeRadicals

private abbrev Series := PowerSeries ℂ
private abbrev Base := Polynomial ℂ

private theorem binomial_pow (b : ℂ) (n : ℕ) :
    (PowerSeries.binomialSeries ℂ b) ^ n = PowerSeries.binomialSeries ℂ ((n : ℂ) * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, PowerSeries.binomialSeries_add]

private theorem series_root {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    ∃ U : Series, U ^ n = PowerSeries.C c + PowerSeries.C a * PowerSeries.X ∧
      PowerSeries.constantCoeff U ≠ 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have hd0 : d ≠ 0 := by
    intro hd0
    apply hc
    rw [← hd, hd0, zero_pow hn.ne']
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let B := PowerSeries.binomialSeries ℂ ((n : ℂ)⁻¹)
  let S := PowerSeries.rescale (a / c)
  refine ⟨PowerSeries.C d * S B, ?_, ?_⟩
  · have hb : B ^ n = 1 + PowerSeries.X := by
      rw [show B ^ n = PowerSeries.binomialSeries ℂ (1 : ℂ) by
        simp [B, binomial_pow, hnC]]
      simpa using PowerSeries.binomialSeries_nat (R := ℂ) (A := ℂ) 1
    rw [mul_pow, ← map_pow, ← map_pow, hd, hb]
    simp only [S, map_add, map_one, PowerSeries.rescale_X, mul_add, mul_one, ← mul_assoc,
      ← map_mul]
    rw [show c * (a / c) = a by field_simp]
  · have hs : PowerSeries.constantCoeff (S B) = 1 := by
      simp [S, B, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simpa [hs] using hd0

private theorem linear_eisenstein {n : ℕ} (hn : 0 < n) {g : Series}
    (hg0 : PowerSeries.constantCoeff g = 0) (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    Irreducible (X ^ n - C g : Polynomial Series) := by
  let P : Ideal Series := RingHom.ker (PowerSeries.constantCoeff : Series →+* ℂ)
  have hp : P = Ideal.span {(PowerSeries.X : Series)} := by
    ext f
    change PowerSeries.constantCoeff f = 0 ↔ f ∈ Ideal.span {(PowerSeries.X : Series)}
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hm : (X ^ n - C g : Polynomial Series).Monic := monic_X_pow_sub_C _ hn.ne'
  have hd : (X ^ n - C g : Polynomial Series).degree = n := degree_X_pow_sub_C hn g
  apply irreducible_of_eisenstein_criterion (P := P) (RingHom.ker_isPrime _) _ _ _ _ hm.isPrimitive
  · simp [P, hm.leadingCoeff]
  · intro j hj
    rw [hd, Nat.cast_lt] at hj
    change PowerSeries.constantCoeff ((X ^ n - C g).coeff j) = 0
    by_cases hj0 : j = 0 <;> simp [coeff_X_pow, coeff_C, hj.ne, hg0, hj0, hn.ne]
  · simpa [hd] using hn
  · rw [hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro h
    have h1 := h 1 (by decide : 1 < 2)
    have hne : 0 ≠ n := hn.ne
    simp [coeff_X_pow, coeff_C, hne, hg1] at h1

private theorem prime_of_monic_field_map {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) {p : A[X]} (hp : p.Monic)
    (hirr : Irreducible (p.map f)) : Prime p := by
  have hprime := hirr.prime
  have hdvd (q : A[X]) (h : p.map f ∣ q.map f) : p ∣ q := by
    apply (modByMonic_eq_zero_iff_dvd hp).mp
    apply Polynomial.map_injective f hf
    rw [map_modByMonic f hp, Polynomial.map_zero,
      (modByMonic_eq_zero_iff_dvd (hp.map f)).mpr h]
  refine ⟨hp.ne_zero, fun h => hprime.not_isUnit (h.map (mapRingHom f)), ?_⟩
  intro a b hab
  have h : p.map f ∣ a.map f * b.map f := by simpa using map_dvd (mapRingHom f) hab
  exact (hprime.dvd_or_dvd h).imp (hdvd a) (hdvd b)

private def centerEval (a : ℂ) : Base →+* Series :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.compRingHom (C a + X))

private theorem centerEval_injective (a : ℂ) : Function.Injective (centerEval a) := by
  intro p q h
  have h' : p.comp (C a + X) = q.comp (C a + X) := Polynomial.coe_injective ℂ h
  have hcomp : (C a + X : Base).comp (X - C a) = X := by simp [add_comp, sub_eq_add_neg, add_comm, add_left_comm]
  have he := congrArg (fun s : Base => s.comp (X - C a)) h'
  change (p.comp (C a + X)).comp (X - C a) = (q.comp (C a + X)).comp (X - C a) at he
  simpa only [comp_assoc, hcomp, comp_X] using he

private def radicand (b : ℂ) : Base := 1 - C b * X

private theorem centerEval_radicand (a b : ℂ) :
    centerEval a (radicand b) = PowerSeries.C (1 - b * a) + PowerSeries.C (-b) * PowerSeries.X := by
  change (↑((1 - C b * X : Base).comp (C a + X)) : Series) = _
  simp only [sub_comp, mul_comp, one_comp, C_comp, X_comp, coe_sub, coe_mul, coe_add,
    coe_one, coe_C, coe_X, map_sub, map_mul, map_one, map_neg]
  ring

private abbrev Poly (ι : Type*) := MvPolynomial ι Base

private def radicalIdeal {ι : Type*} (r : ℕ) (b : ι → ℂ) : Ideal (Poly ι) :=
  Ideal.span (Set.range fun i => MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i)))

private theorem radical_integral {ι : Type*} {r : ℕ} (hr : 0 < r) (b : ι → ℂ) :
    Algebra.IsIntegral Base (Poly ι ⧸ radicalIdeal r b) := by
  let J := radicalIdeal r b
  let m := Ideal.Quotient.mk J
  have hpow (i : ι) : (m (MvPolynomial.X i)) ^ r = algebraMap Base (Poly ι ⧸ J) (radicand (b i)) := by
    rw [← map_pow]
    change m (MvPolynomial.X i ^ r) = m (MvPolynomial.C (radicand (b i)))
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hvar (i : ι) : IsIntegral Base (m (MvPolynomial.X i)) :=
    IsIntegral.of_pow hr (hpow i ▸ isIntegral_algebraMap)
  have he (p : Poly ι) : IsIntegral Base (m p) := by
    induction p using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact @IsIntegral.add Base (Poly ι ⧸ J) _ _ _ _ _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact @IsIntegral.mul Base (Poly ι ⧸ J) _ _ _ _ _ hp (hvar i)
  constructor
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact he p

private theorem local_embedding {ι : Type*} {r : ℕ} (hr : 0 < r) (b : ι → ℂ)
    (hJ : (radicalIdeal r b).IsPrime) (a : ℂ) (ha : ∀ i, 1 - b i * a ≠ 0) :
    ∃ (g : (Poly ι ⧸ radicalIdeal r b) →+* Series), Function.Injective g ∧
      g.comp (algebraMap Base _) = centerEval a ∧
      ∀ i, PowerSeries.constantCoeff (g (Ideal.Quotient.mk (radicalIdeal r b) (MvPolynomial.X i))) ≠ 0 := by
  let J := radicalIdeal r b
  have : J.IsPrime := hJ
  have : Algebra.IsIntegral Base (Poly ι ⧸ J) := radical_integral hr b
  choose U hU hU0 using fun i => series_root hr (ha i) (-b i)
  let F : Poly ι →+* Series := MvPolynomial.eval₂Hom (centerEval a) U
  have hF : J ≤ RingHom.ker F := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simpa [F, RingHom.mem_ker, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      centerEval_radicand, sub_eq_zero] using hU i
  let g : (Poly ι ⧸ J) →+* Series := Ideal.Quotient.lift J F (fun _ hx => hF hx)
  have hbase : g.comp (algebraMap Base _) = centerEval a := by
    apply RingHom.ext
    intro p
    change F (MvPolynomial.C p) = centerEval a p
    exact MvPolynomial.eval₂Hom_C _ _ _
  -- The kernel lies over zero in the base ring, and the extension is integral.
  have hzero : (RingHom.ker g).comap (algebraMap Base _) = ⊥ := by
    rw [RingHom.comap_ker g (algebraMap Base _), hbase, ← RingHom.injective_iff_ker_eq_bot]
    exact centerEval_injective a
  have hker : RingHom.ker g = ⊥ :=
    Ideal.eq_bot_of_comap_eq_bot (R := Base) (S := Poly ι ⧸ J) hzero
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot _).mpr hker
  refine ⟨g, hg, hbase, fun i => ?_⟩
  change PowerSeries.constantCoeff (F (MvPolynomial.X i)) ≠ 0
  simpa [F, MvPolynomial.eval₂Hom_X'] using hU0 i

private theorem coeff_mul_variable (g : Series) :
    PowerSeries.coeff 1 (g * PowerSeries.X) = PowerSeries.constantCoeff g := by
  simpa only [zero_add, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    PowerSeries.coeff_mul_X_pow g 1 0

private theorem prime_step {R : Type*} [CommRing R] (I : Ideal R) (hI : I.IsPrime)
    {d : ℕ} (hd : 0 < d) (v : R)
    (ψ : (R ⧸ I) →+* Series) (hinj : Function.Injective ψ)
    (h0 : PowerSeries.constantCoeff (ψ (Ideal.Quotient.mk I v)) = 0)
    (h1 : PowerSeries.coeff 1 (ψ (Ideal.Quotient.mk I v)) ≠ 0) :
    (I.map (Polynomial.C : R →+* R[X]) ⊔ Ideal.span {X ^ d - C v}).IsPrime := by
  have : I.IsPrime := hI
  let m := Ideal.Quotient.mk I
  let f := Polynomial.mapRingHom m
  let K := FractionRing Series
  let e := (algebraMap Series K).comp ψ
  have hE : Function.Injective e := (IsFractionRing.injective Series K).comp hinj
  have hmon : (X ^ d - C (ψ (m v)) : Polynomial Series).Monic := monic_X_pow_sub_C _ hd.ne'
  have hirr : Irreducible ((X ^ d - C (ψ (m v)) : Polynomial Series).map (algebraMap Series K)) :=
    (hmon.irreducible_iff_irreducible_map_fraction_map).mp (linear_eisenstein hd h0 h1)
  have hpr : Prime (X ^ d - C (m v) : Polynomial (R ⧸ I)) := by
    apply prime_of_monic_field_map e hE (monic_X_pow_sub_C _ hd.ne')
    simpa [e, Polynomial.map_sub] using hirr
  have hs : (Ideal.span {(X ^ d - C (m v) : Polynomial (R ⧸ I))}).IsPrime :=
    (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have hs' := hs.comap f
  have hf : Function.Surjective f :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hmap : (Ideal.span {X ^ d - C v} : Ideal R[X]).map f =
      Ideal.span {X ^ d - C (m v)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [f]
  rw [← hmap, Ideal.comap_map_of_surjective' _ hf, sup_comm] at hs'
  simpa [f, Polynomial.ker_mapRingHom, m, Ideal.mk_ker] using hs'

private theorem finSucc_coeff {n : ℕ} (a : Base) :
    MvPolynomial.finSuccEquiv Base n (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
  rfl

private theorem finSucc_rename {n : ℕ} :
    (MvPolynomial.finSuccEquiv Base n).toRingHom.comp (MvPolynomial.rename (R := Base) Fin.succ).toRingHom =
      (C : Poly (Fin n) →+* (Poly (Fin n))[X]) := by
  let e := MvPolynomial.finSuccEquiv Base n
  apply MvPolynomial.ringHom_ext
  · intro a
    change e (MvPolynomial.rename Fin.succ (MvPolynomial.C a)) = C (MvPolynomial.C a)
    rw [MvPolynomial.rename_C, finSucc_coeff]
  · intro i
    change e (MvPolynomial.rename Fin.succ (MvPolynomial.X i)) = C (MvPolynomial.X i)
    rw [MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]

private theorem enlarged_ideal_map {n : ℕ} (s : Set (Poly (Fin n))) (p : Poly (Fin (n + 1))) :
    (Ideal.span (insert p (MvPolynomial.rename (R := Base) Fin.succ '' s))).map
      (MvPolynomial.finSuccEquiv Base n).toRingHom =
      (Ideal.span s).map C ⊔ Ideal.span {MvPolynomial.finSuccEquiv Base n p} := by
  let e := MvPolynomial.finSuccEquiv Base n
  rw [Ideal.map_span, Ideal.map_span, ← Ideal.span_union, ← Set.singleton_union, Set.image_union, Set.image_singleton, Set.image_image, Set.singleton_union]
  change Ideal.span (insert (e p) ((e.toRingHom.comp (MvPolynomial.rename Fin.succ).toRingHom) '' s)) = _
  rw [finSucc_rename, Set.union_comm, Set.singleton_union]

private theorem radical_succ_eq {n r : ℕ} (b : Fin (n + 1) → ℂ) :
    radicalIdeal r b = Ideal.span (insert
      (MvPolynomial.X 0 ^ r - MvPolynomial.C (radicand (b 0)))
      (MvPolynomial.rename (R := Base) Fin.succ ''
        (Set.range fun i : Fin n => MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i.succ))))) := by
  unfold radicalIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Set.mem_insert _ _
    · apply Set.mem_insert_of_mem
      refine ⟨_, Set.mem_range_self j, ?_⟩
      simp
  · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact Set.mem_range_self 0
    · simp only [map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_C]
      exact Set.mem_range_self i.succ

private theorem radical_prime {n r : ℕ} (hr : 0 < r) (b : Fin n → ℂ)
    (hb : ∀ i, b i ≠ 0) (hbij : Function.Injective b) :
    (radicalIdeal r b).IsPrime := by
  induction n with
  | zero =>
    have h : radicalIdeal r b = ⊥ := by simp [radicalIdeal]
    rw [h]
    exact Ideal.isPrime_bot
  | succ n ih =>
    let b' : Fin n → ℂ := fun i => b i.succ
    have hJ := ih b' (fun i => hb i.succ) (fun _ _ h => Fin.succ_injective _ (hbij h))
    have ha (i : Fin n) : 1 - b' i * (b 0)⁻¹ ≠ 0 := by
      intro h
      have hh := congrArg (fun c : ℂ => c * b 0) (sub_eq_zero.mp h)
      have hh' : b 0 = b i.succ := by simpa [mul_assoc, hb 0, b'] using hh
      exact Fin.succ_ne_zero i (hbij hh'.symm)
    obtain ⟨ψ, hinj, hbase, _⟩ := local_embedding hr b' hJ (b 0)⁻¹ ha
    let v : Poly (Fin n) := MvPolynomial.C (radicand (b 0))
    have hv : ψ (Ideal.Quotient.mk (radicalIdeal r b') v) =
        PowerSeries.C (-b 0) * PowerSeries.X := by
      change (ψ.comp (algebraMap Base _)) (radicand (b 0)) = _
      rw [hbase, centerEval_radicand]
      simp [hb 0]
    have h := prime_step _ hJ hr v ψ hinj (by rw [hv]; simp)
      (by rw [hv, coeff_mul_variable]; simpa using hb 0)
    rw [radical_succ_eq]
    let e := (MvPolynomial.finSuccEquiv Base n).toRingEquiv
    have hm : (Ideal.span (insert
        (MvPolynomial.X 0 ^ r - MvPolynomial.C (radicand (b 0)))
        (MvPolynomial.rename (R := Base) Fin.succ ''
          (Set.range fun i : Fin n => MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i.succ)))))).map
          e.toRingHom |>.IsPrime := by
      rw [enlarged_ideal_map]
      simpa only [map_sub, map_pow, MvPolynomial.finSuccEquiv_X_zero, finSucc_coeff, radicalIdeal, b', v] using h
    have hp := hm.comap e.toRingHom
    rw [Ideal.comap_map_of_surjective' e.toRingHom e.surjective,
      (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq] at hp
    exact hp

private def positiveVariable (n i : ℕ) : Poly (Fin n) :=
  if h : 0 < i ∧ i ≤ n then MvPolynomial.X ⟨i - 1, by omega⟩ else 0

private def product (n k : ℕ) : Poly (Fin n) :=
  ∏ i ∈ Finset.Icc 1 k, positiveVariable n i

private def scaledVariable (c : ℂ) : Base := C c * X

private def lastRhs (n k : ℕ) (c : ℂ) : Poly (Fin n) :=
  MvPolynomial.C (scaledVariable c) * product n k

private def lastRelation (n r k : ℕ) (c : ℂ) : Poly (Fin (n + 1)) :=
  MvPolynomial.X 0 ^ (r + k) - MvPolynomial.rename Fin.succ (lastRhs n k c)

private def fullIdeal {n : ℕ} (r k : ℕ) (c : ℂ) (b : Fin n → ℂ) : Ideal (Poly (Fin (n+1))) :=
  Ideal.span (insert (lastRelation n r k c)
    (MvPolynomial.rename (R := Base) Fin.succ ''
      (Set.range fun i => MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i)))))

private theorem full_prime {n r k : ℕ} (hr : 0 < r) (hk : k ≤ n) {c : ℂ} (hc : c ≠ 0)
    (b : Fin n → ℂ) (hb : ∀ i, b i ≠ 0) (hbij : Function.Injective b) :
    (fullIdeal r k c b).IsPrime := by
  let J := radicalIdeal r b
  let v := lastRhs n k c
  have hJ : J.IsPrime := radical_prime hr b hb hbij
  obtain ⟨ψ, hinj, hbase, hvar⟩ := local_embedding hr b hJ 0 (fun _ => by simp)
  let m := Ideal.Quotient.mk J
  let g := PowerSeries.C c * ψ (m (product n k))
  have hscale : centerEval 0 (scaledVariable c) = PowerSeries.C c * PowerSeries.X := by
    change (↑((C c * X : Base).comp (C (0 : ℂ) + X)) : Series) = _
    simp
  have hv : ψ (m v) = g * PowerSeries.X := by
    have hC : ψ (m (MvPolynomial.C (scaledVariable c))) =
        PowerSeries.C c * PowerSeries.X := by
      change (ψ.comp (algebraMap Base _)) (scaledVariable c) = _
      rw [hbase, hscale]
    simp only [v, lastRhs, map_mul, hC, g]
    ring
  have hg : PowerSeries.constantCoeff g ≠ 0 := by
    simp only [g, product, map_mul, PowerSeries.constantCoeff_C, map_prod]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hi'' : 0 < i ∧ i ≤ n := by omega
    simpa [positiveVariable, hi''] using hvar ⟨i - 1, by omega⟩
  have h := prime_step J hJ (by omega : 0 < r + k) v ψ hinj
    (by change PowerSeries.constantCoeff (ψ (m v)) = 0; rw [hv]; simp)
    (by change PowerSeries.coeff 1 (ψ (m v)) ≠ 0; rw [hv, coeff_mul_variable]; exact hg)
  let E := MvPolynomial.finSuccEquiv Base n
  have hrename : E (MvPolynomial.rename Fin.succ v) = C v := by
    exact DFunLike.congr_fun (finSucc_rename (n := n)) v
  have hrel : E (lastRelation n r k c) = X ^ (r + k) - C v := by
    simp only [lastRelation, map_sub, map_pow, E, MvPolynomial.finSuccEquiv_X_zero]
    rw [hrename]
  have hm : ((fullIdeal r k c b).map E.toRingHom).IsPrime := by
    rw [fullIdeal, enlarged_ideal_map]
    change (J.map C ⊔ Ideal.span {E (lastRelation n r k c)}).IsPrime
    rw [hrel]
    exact h
  have hp := hm.comap E.toRingHom
  rw [Ideal.comap_map_of_surjective' E.toRingHom E.surjective,
    (RingHom.injective_iff_ker_eq_bot E.toRingHom).mp E.injective, sup_bot_eq] at hp
  exact hp

private abbrev Target (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

private def substituteBase (n r : ℕ) : Base →+* Target n :=
  Polynomial.eval₂RingHom MvPolynomial.C (1 - MvPolynomial.X (Fin.last n) ^ r)

private def substitute (n r : ℕ) : Poly (Fin (n+1)) →+* Target n :=
  MvPolynomial.eval₂Hom (substituteBase n r) MvPolynomial.X

private theorem substitute_C {n r : ℕ} (a : Base) :
    substitute n r (MvPolynomial.C a) = substituteBase n r a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem substitute_X {n r : ℕ} (i : Fin (n+1)) :
    substitute n r (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem substituteBase_C {n r : ℕ} (a : ℂ) :
    substituteBase n r (C a) = MvPolynomial.C a := by
  simp [substituteBase]

private theorem substituteBase_X {n r : ℕ} :
    substituteBase n r X = 1 - MvPolynomial.X (Fin.last n) ^ r := by
  simp [substituteBase]

private theorem substituted_prime {n r k : ℕ} {c : ℂ} {b : Fin n → ℂ} (i : Fin n)
    (hi : i.succ = Fin.last n) (hb : b i = 1)
    (hL : (fullIdeal r k c b).IsPrime) :
    ((fullIdeal r k c b).map (substitute n r)).IsPrime := by
  let L := fullIdeal r k c b
  let π := Ideal.Quotient.mk L
  let σ := substitute n r
  let j := MvPolynomial.map (C : ℂ →+* Base) (σ := Fin (n+1))
  have hσj : σ.comp j = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change σ (j (MvPolynomial.C a)) = MvPolynomial.C a
      simp [σ, j, substitute_C, substituteBase_C]
    · intro i
      change σ (j (MvPolynomial.X i)) = MvPolynomial.X i
      simp [σ, j, substitute_X]
  have hsurj : Function.Surjective σ := fun p => ⟨j p, DFunLike.congr_fun hσj p⟩
  have hgen : MvPolynomial.rename (R := Base) Fin.succ
      (MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i))) ∈ L :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (Set.mem_range_self i)))
  have hgen' : π (MvPolynomial.X (Fin.last n)) ^ r - (1 - π (MvPolynomial.C X)) = 0 := by
    have hp := Ideal.Quotient.eq_zero_iff_mem.mpr hgen
    simpa only [map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_C, hi, hb,
      radicand, map_one, one_mul] using hp
  have hx : π (MvPolynomial.C X) = 1 - π (MvPolynomial.X (Fin.last n)) ^ r := by
    linear_combination hgen'
  -- The last radical equation makes substitution the identity in the quotient.
  have hπ : (π.comp j).comp σ = π := by
    apply MvPolynomial.ringHom_ext
    · have hcoeff : (π.comp j).comp (substituteBase n r) = π.comp MvPolynomial.C := by
        apply Polynomial.ringHom_ext
        · intro a
          change π (j (substituteBase n r (C a))) = π (MvPolynomial.C (C a))
          simp [substituteBase_C, j]
        · change π (j (substituteBase n r X)) = π (MvPolynomial.C X)
          rw [substituteBase_X, hx]
          simp [j]
      intro a
      change π (j (σ (MvPolynomial.C a))) = π (MvPolynomial.C a)
      rw [show σ (MvPolynomial.C a) = substituteBase n r a from substitute_C a]
      exact DFunLike.congr_fun hcoeff a
    · intro i
      change π (j (σ (MvPolynomial.X i))) = π (MvPolynomial.X i)
      simp [σ, j, substitute_X]
  have hker : RingHom.ker σ ≤ L := by
    intro p hp
    have hh := DFunLike.congr_fun hπ p
    have hp' : σ p = 0 := RingHom.mem_ker.mp hp
    change π (j (σ p)) = π p at hh
    rw [hp', map_zero, map_zero] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm
  have : L.IsPrime := hL
  exact Ideal.map_isPrime_of_surjective hsurj hker

private theorem canonical : type_of% @OMA.S_mo_253019.main := by
  intro ℓ r k z hℓ hr _hk0 hk hnonzero hdistinct
  classical
  let b : Fin ℓ → ℂ := fun i => z (i.val + 1) / z ℓ
  let c : ℂ := (z ℓ)⁻¹
  have hz : z ℓ ≠ 0 := hnonzero ℓ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hib (i : Fin ℓ) : i.val + 1 ∈ Finset.Icc 1 ℓ :=
    Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  have hb (i : Fin ℓ) : b i ≠ 0 := div_ne_zero (hnonzero _ (hib i)) hz
  have hbij : Function.Injective b := by
    intro i j h
    apply Fin.ext
    by_contra hij
    apply hdistinct _ (hib i) _ (hib j) (by omega)
    exact (div_left_inj' hz).mp h
  let σ := substitute ℓ r
  let L := fullIdeal r k c b
  let iLast : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hiLast : iLast.succ = Fin.last ℓ := by
    apply Fin.ext
    change ℓ - 1 + 1 = ℓ
    omega
  have hbLast : b iLast = 1 := by
    change z (ℓ - 1 + 1) / z ℓ = 1
    rw [show ℓ - 1 + 1 = ℓ by omega, div_self hz]
  have hprime : (L.map σ).IsPrime :=
    substituted_prime iLast hiLast hbLast (full_prime (by omega) (by omega) (inv_ne_zero hz) b hb hbij)
  let scalar : Target ℓ := MvPolynomial.C (z ℓ)
  let u : Target ℓ := 1 - MvPolynomial.X (Fin.last ℓ) ^ r
  have hun : (MvPolynomial.C c : Target ℓ) * scalar = 1 := by
    rw [show scalar = MvPolynomial.C (z ℓ) from rfl, ← map_mul, show c * z ℓ = 1 by simp [c, hz], map_one]
  have hscalar (J : Ideal (Target ℓ)) (f : Target ℓ) : scalar * f ∈ J ↔ f ∈ J := by
    constructor
    · intro hf
      have hh := J.mul_mem_left (MvPolynomial.C c) hf
      rwa [← mul_assoc, hun, one_mul] at hh
    · exact J.mul_mem_left scalar
  have hvar (i : ℕ) (hi : i ≤ ℓ) :
      OMA.S_mo_253019.xv ℓ i = MvPolynomial.X ⟨i, by omega⟩ := by
    simp [OMA.S_mo_253019.xv, show i < ℓ + 1 by omega]
  have hlast : OMA.S_mo_253019.xv ℓ ℓ = MvPolynomial.X (Fin.last ℓ) := hvar ℓ le_rfl
  have hzero : OMA.S_mo_253019.xv ℓ 0 = MvPolynomial.X 0 := hvar 0 (Nat.zero_le _)
  have hsucc (i : Fin ℓ) :
      OMA.S_mo_253019.xv ℓ (i.val + 1) = MvPolynomial.X i.succ :=
    hvar _ (by have := i.isLt; omega)
  let rootRel (i : Fin ℓ) : Poly (Fin (ℓ + 1)) :=
    MvPolynomial.rename Fin.succ (MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i)))
  have hroot (i : Fin ℓ) :
      scalar * σ (rootRel i) = OMA.S_mo_253019.q ℓ r z (i.val + 1) := by
    have hzscale : scalar * (MvPolynomial.C (b i) : Target ℓ) =
        MvPolynomial.C (z (i.val + 1)) := by
      rw [show scalar = MvPolynomial.C (z ℓ) from rfl, ← map_mul, show z ℓ * b i = z (i.val + 1) by
        dsimp [b]; field_simp]
    have hσ : σ (rootRel i) = MvPolynomial.X i.succ ^ r - (1 - MvPolynomial.C (b i) * u) := by
      simp only [rootRel, map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_C,
        σ, substitute_X, substitute_C, radicand, map_one, map_mul, substituteBase_C,
        substituteBase_X, u]
    rw [hσ]
    calc
      _ = scalar * MvPolynomial.X i.succ ^ r - scalar +
          (scalar * MvPolynomial.C (b i)) * u := by ring
      _ = _ := by
        rw [hzscale]
        simp only [OMA.S_mo_253019.q, hsucc, hlast, u, scalar, map_sub]
        ring
  have hrootLast : σ (rootRel iLast) = 0 := by
    simp only [rootRel, map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_C,
      σ, substitute_X, substitute_C, hiLast, hbLast, radicand, map_one, one_mul,
      substituteBase_X, sub_sub_cancel, sub_self]
  have hprod :
      σ (MvPolynomial.rename Fin.succ (product ℓ k)) =
        ∏ i ∈ Finset.Icc 1 k, OMA.S_mo_253019.xv ℓ i := by
    simp only [product, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    have hip : 0 < i ∧ i ≤ ℓ := by omega
    rw [positiveVariable, dif_pos hip, MvPolynomial.rename_X]
    rw [show σ (MvPolynomial.X _) = MvPolynomial.X _ from substitute_X _, hvar i hip.2]
    congr 1
    apply Fin.ext
    change i - 1 + 1 = i
    omega
  have hfinal :
      scalar * σ (lastRelation ℓ r k c) = OMA.S_mo_253019.p ℓ r k z := by
    have hσ : σ (lastRelation ℓ r k c) =
        MvPolynomial.X 0 ^ (r + k) - (MvPolynomial.C c * u) *
          σ (MvPolynomial.rename Fin.succ (product ℓ k)) := by
      simp only [lastRelation, lastRhs, map_sub, map_pow, map_mul, MvPolynomial.rename_C,
        σ, substitute_X, substitute_C, scaledVariable, substituteBase_C, substituteBase_X, u]
    have hun' : scalar * (MvPolynomial.C c : Target ℓ) = 1 := by rw [mul_comm, hun]
    rw [hσ, hprod]
    simp only [OMA.S_mo_253019.p, hzero, hlast, mul_sub]
    rw [← mul_assoc scalar (MvPolynomial.C c * u), ← mul_assoc scalar (MvPolynomial.C c),
      hun', one_mul, mul_comm u]
    simp only [scalar, u, mul_sub]
  have hset : σ '' (insert (lastRelation ℓ r k c)
      (MvPolynomial.rename (R := Base) Fin.succ ''
        (Set.range fun i : Fin ℓ => MvPolynomial.X i ^ r - MvPolynomial.C (radicand (b i))))) =
      insert (σ (lastRelation ℓ r k c)) (Set.range fun i : Fin ℓ => σ (rootRel i)) := by
    rw [← Set.singleton_union, Set.image_union, Set.image_singleton, Set.singleton_union,
      Set.image_image, ← Set.range_comp']
  have heq : L.map σ = OMA.S_mo_253019.I ℓ r k z := by
    change (fullIdeal r k c b).map σ = _
    rw [fullIdeal, Ideal.map_span, hset, OMA.S_mo_253019.I]
    apply le_antisymm <;> apply Ideal.span_le.mpr
    · rintro a (rfl | ⟨i, rfl⟩)
      · apply (hscalar _ _).mp
        rw [hfinal]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · by_cases hi : i.val + 1 = ℓ
        · have hieq : i = iLast := Fin.ext (by change i.val = ℓ - 1; omega)
          change σ (rootRel i) ∈ _
          rw [hieq, hrootLast]
          exact Ideal.zero_mem _
        · apply (hscalar _ _).mp
          rw [hroot]
          apply Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ _))
          show 1 ≤ i.val + 1 ∧ i.val + 1 < ℓ
          have := i.isLt
          omega
    · rintro a (rfl | ⟨j, hj, rfl⟩)
      · rw [← hfinal]
        exact (hscalar _ _).mpr (Ideal.subset_span (Set.mem_insert _ _))
      · rcases hj with ⟨hj0, hjℓ⟩
        let i : Fin ℓ := ⟨j - 1, by omega⟩
        have hi : i.val + 1 = j := by change j - 1 + 1 = j; omega
        rw [← hi, ← hroot]
        exact (hscalar _ _).mpr
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  rwa [← heq]

end PrimeRadicals

theorem OMA.solution : type_of% @OMA.S_mo_253019.main := PrimeRadicals.canonical
