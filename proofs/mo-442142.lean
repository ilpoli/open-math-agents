import OMAStatements.S_mo_442142

/-!
# Piecewise-Periodic Cone Partition of Semilinear Sets

We prove that a subset `X ⊆ ℕ^n` is semilinear if and only if `ℕ^n` admits a finite
disjoint partition into shifted closed simplicial lattice cones on each of which `X`
agrees with a pattern in the half-open fundamental cell plus the `ℕ`-span of the rays.
-/

open scoped BigOperators Pointwise
open OMA.S_mo_442142

namespace Mo442142

section ReverseDirection

private lemma semilinear_of_cone_partition {n : ℕ} {X : Set (Fin n → ℕ)}
    (m : ℕ) (P : Fin m → ConePiece n)
    (hpart : ∀ x : Fin n → ℕ, ∃! i : Fin m, x ∈ (P i).region (Set.Ici 0))
    (hper : ∀ i : Fin m, X ∩ (P i).region (Set.Ici 0) = (P i).periodicSet) :
    IsSemilinearSet X := by
  have hX_eq : X = ⋃ i : Fin m, (P i).periodicSet := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, _⟩ := hpart x
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [← hper i]
      exact ⟨hx, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [← hper i] at hi
      exact hi.1
  rw [hX_eq]
  refine IsSemilinearSet.iUnion fun i => ?_
  have hpi_eq : (P i).periodicSet = ⋃ a ∈ (P i).pattern,
      a +ᵥ (AddSubmonoid.closure (Set.range (P i).ray) : Set (Fin n → ℕ)) := by
    ext x
    simp only [ConePiece.periodicSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_vadd_set,
      SetLike.mem_coe, vadd_eq_add, exists_prop]
    constructor
    · rintro ⟨a, ha, k, hk⟩
      refine ⟨a, ha, ∑ j : Fin (P i).numRays, k j • (P i).ray j,
        AddSubmonoid.sum_mem _ fun j _ =>
          nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) _, ?_⟩
      ext coord
      simpa [Finset.sum_apply] using (hk coord).symm
    · rintro ⟨a, ha, y, hy, rfl⟩
      classical
      rw [AddSubmonoid.mem_closure_iff_of_fintype] at hy
      obtain ⟨k, rfl⟩ := hy
      let idx : ↑(Set.range (P i).ray) → Fin (P i).numRays := fun r => Classical.choose r.2
      have hidx : ∀ r : ↑(Set.range (P i).ray), (P i).ray (idx r) = r.1 := fun r =>
        Classical.choose_spec r.2
      let k' : Fin (P i).numRays → ℕ := fun j =>
        ∑ r : ↑(Set.range (P i).ray), if idx r = j then k r else 0
      refine ⟨a, ha, k', fun coord => ?_⟩
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, k', Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hidx r]
  rw [hpi_eq]
  exact IsSemilinearSet.biUnion_finset fun a _ =>
    IsLinearSet.isSemilinearSet ⟨a, Set.range (P i).ray, Set.finite_range _, rfl⟩

end ReverseDirection

section HyperplanesAndModulus

private abbrev LinIneq (n : ℕ) := (Fin n → ℤ) × ℤ

private def LinIneq.holds {n : ℕ} (H : LinIneq n) (x : Fin n → ℕ) : Prop :=
  H.2 ≤ ∑ i : Fin n, H.1 i * (x i : ℤ)

private noncomputable def toRatVec {n : ℕ} (v : Fin n → ℕ) : Fin n → ℚ :=
  fun i => (v i : ℚ)

private lemma toRatVec_add {n : ℕ} (u v : Fin n → ℕ) :
    toRatVec (u + v) = toRatVec u + toRatVec v := by
  ext i; simp [toRatVec]

private lemma toRatVec_nsmul {n : ℕ} (k : ℕ) (v : Fin n → ℕ) :
    toRatVec (k • v) = (k : ℚ) • toRatVec v := by
  ext i; simp [toRatVec]

private lemma toRatVec_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℕ) :
    toRatVec (∑ j ∈ s, f j) = ∑ j ∈ s, toRatVec (f j) := by
  ext i; simp [toRatVec, Finset.sum_apply]

private lemma toRatVec_inj {n : ℕ} {u v : Fin n → ℕ} : toRatVec u = toRatVec v ↔ u = v := by
  simp [funext_iff, toRatVec]

private lemma linearIndepOn_toRatVec {n : ℕ} {t : Set (Fin n → ℕ)}
    (ht : LinearIndepOn ℕ id t) : LinearIndepOn ℚ toRatVec t := by
  rw [LinearIndepOn, ← LinearIndependent.iff_fractionRing ℤ ℚ, ← LinearIndepOn, linearIndepOn_iff'']
  intro s f hs hf heq i hi
  rw [linearIndepOn_iff_linearIndepOn_finset] at ht
  specialize ht s hs
  rw [linearIndepOn_finset_iffₛ] at ht
  specialize ht (Int.toNat ∘ f) (Int.toNat ∘ (-·) ∘ f) ?_ i hi
  · simp_rw [← toRatVec_inj, toRatVec_sum, toRatVec_nsmul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← heq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : ((f j).toNat : ℚ) - ((-f j).toNat : ℚ) = (f j : ℚ) := by
      exact_mod_cast (f j).toNat_sub_toNat_neg
    simp only [Function.comp_apply, id_eq]
    ext coord
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, toRatVec]
    rw [hsub, zsmul_eq_mul]
  · rw [← (f i).toNat_sub_toNat_neg, sub_eq_zero, Int.natCast_inj]
    simpa using ht

private lemma proper_linear_hyperplanes_modulus {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : IsProperLinearSet S) :
    ∃ (ℋ : Finset (LinIneq n)) (M : ℕ), 0 < M ∧
      ∀ x y : Fin n → ℕ,
        (∀ H ∈ ℋ, H.holds x ↔ H.holds y) →
        (∀ i : Fin n, x i % M = y i % M) →
        (x ∈ S ↔ y ∈ S) := by
  classical
  rw [isProperLinearSet_iff] at hS
  obtain ⟨b, t, ht_ind, rfl⟩ := hS
  have ht_rat : LinearIndepOn ℚ toRatVec (t : Set (Fin n → ℕ)) := linearIndepOn_toRatVec ht_ind
  let BSet : Set (Fin n → ℕ) :=
    ht_rat.extend (Set.subset_union_left (t := Set.range (Pi.basisFun ℕ (Fin n))))
  have ht_sub : (t : Set (Fin n → ℕ)) ⊆ BSet := ht_rat.subset_extend _
  have hB_sub : BSet ⊆ (t : Set (Fin n → ℕ)) ∪ Set.range (Pi.basisFun ℕ (Fin n)) :=
    ht_rat.extend_subset _
  have hB_fin : BSet.Finite := (t.finite_toSet.union (Set.finite_range _)).subset hB_sub
  let BFin : Finset (Fin n → ℕ) := hB_fin.toFinset
  have hBFin_coe : (BFin : Set (Fin n → ℕ)) = BSet := hB_fin.coe_toFinset
  have hB_ind : LinearIndepOn ℚ toRatVec (BFin : Set (Fin n → ℕ)) := by
    rw [hBFin_coe]
    exact ht_rat.linearIndepOn_extend _
  have hB_span : Submodule.span ℚ (toRatVec '' (BFin : Set (Fin n → ℕ))) = ⊤ := by
    rw [hBFin_coe]
    dsimp only [BSet]
    rw [ht_rat.span_image_extend_eq_span_image, ← top_le_iff]
    refine le_trans ?_ (Submodule.span_mono (Set.image_mono Set.subset_union_right))
    rw [top_le_iff]
    convert (Pi.basisFun ℚ (Fin n)).span_eq using 2
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      ext coord; simp [toRatVec, Pi.basisFun_apply, Pi.single_apply]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      ext coord; simp [toRatVec, Pi.basisFun_apply, Pi.single_apply]
  let B : Module.Basis BFin ℚ (Fin n → ℚ) :=
    Module.Basis.mk hB_ind (Set.image_eq_range _ _ ▸ hB_span.ge)
  have hB_apply : ∀ e : BFin, B e = toRatVec e.1 := fun e => by simp [B]
  let c : BFin → Fin n → ℚ := fun e i => B.repr (Pi.single i (1 : ℚ)) e
  let D : ℕ := ∏ e : BFin, ∏ i : Fin n, (c e i).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun e _ => Finset.prod_pos fun i _ => (c e i).den_pos
  have hD_dvd : ∀ (e : BFin) (i : Fin n), (c e i).den ∣ D := fun e i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun i => (c e i).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun e => ∏ i, (c e i).den) (Finset.mem_univ e))
  let A : BFin → Fin n → ℤ := fun e i => ((D : ℚ) * c e i).num
  have hA_eq : ∀ (e : BFin) (i : Fin n), (A e i : ℚ) = (D : ℚ) * c e i := by
    intro e i
    obtain ⟨m, hm⟩ := hD_dvd e i
    have hm_rat : (D : ℚ) * c e i = ((m : ℤ) * (c e i).num : ℤ) := by
      calc (D : ℚ) * c e i
          = (((c e i).den * m : ℕ) : ℚ) * c e i := by rw [hm]
        _ = (m : ℚ) * (c e i * (c e i).den) := by push_cast; ring
        _ = (m : ℚ) * (c e i).num := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℤ) * (c e i).num : ℤ) := by push_cast; ring
    have hnum : A e i = (m : ℤ) * (c e i).num := by
      dsimp only [A]
      rw [hm_rat, Rat.num_intCast]
    rw [hnum, ← hm_rat]
  let d : BFin → ℤ := fun e => ∑ i : Fin n, A e i * (b i : ℤ)
  have h_repr : ∀ (x : Fin n → ℕ) (e : BFin),
      ((∑ i : Fin n, A e i * (x i : ℤ) - d e : ℤ) : ℚ) =
        (D : ℚ) * B.repr (toRatVec x - toRatVec b) e := by
    intro x e
    have hdecomp : toRatVec x - toRatVec b =
        ∑ i : Fin n, ((x i : ℚ) - (b i : ℚ)) • Pi.single i (1 : ℚ) := by
      ext j
      simp [toRatVec, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    push_cast
    dsimp only [d]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA_eq e i]
    dsimp only [c]
    ring
  have h_mem_iff : ∀ x : Fin n → ℕ,
      x ∈ b +ᵥ (AddSubmonoid.closure (t : Set (Fin n → ℕ)) : Set (Fin n → ℕ)) ↔
        (∀ e : BFin, e.1 ∈ t →
          d e ≤ ∑ i : Fin n, A e i * (x i : ℤ) ∧
            (D : ℤ) ∣ (∑ i : Fin n, A e i * (x i : ℤ) - d e)) ∧
        (∀ e : BFin, e.1 ∉ t → ∑ i : Fin n, A e i * (x i : ℤ) = d e) := by
    intro x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [AddSubmonoid.mem_closure_finset] at hy
      obtain ⟨k, _, rfl⟩ := hy
      have hy_rat : toRatVec (b + ∑ g ∈ t, k g • g) - toRatVec b =
          ∑ e : BFin, (if e.1 ∈ t then (k e.1 : ℚ) else 0) • B e := by
        rw [toRatVec_add, add_sub_cancel_left, toRatVec_sum]
        simp_rw [ite_smul, zero_smul]
        rw [← Finset.sum_filter]
        have h_bij : ∑ e ∈ Finset.univ.filter (fun e : BFin => e.1 ∈ t), (k e.1 : ℚ) • B e =
            ∑ g ∈ t, (k g : ℚ) • toRatVec g := by
          refine Finset.sum_bij (fun e _ => e.1)
            (fun _ he => (Finset.mem_filter.mp he).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun g hg => ⟨⟨g, hB_fin.mem_toFinset.mpr (ht_sub hg)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩)
            (fun e _ => by rw [hB_apply])
        rw [h_bij]
        refine (Finset.sum_congr rfl fun g _ => (toRatVec_nsmul _ _).symm).symm
      have h_coord : ∀ e : BFin,
          B.repr (toRatVec (b + ∑ g ∈ t, k g • g) - toRatVec b) e =
            if e.1 ∈ t then (k e.1 : ℚ) else 0 := fun e => by
        rw [hy_rat, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, B.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have hq := h_repr (b + ∑ g ∈ t, k g • g) e
        rw [h_coord e, if_pos he] at hq
        have hz : ∑ i : Fin n, A e i * ((b + ∑ g ∈ t, k g • g) i : ℤ) - d e =
            (D : ℤ) * (k e.1 : ℤ) := by
          exact_mod_cast hq
        exact ⟨by linarith [Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg (k e.1))],
          ⟨(k e.1 : ℤ), hz⟩⟩
      · have hq := h_repr (b + ∑ g ∈ t, k g • g) e
        rw [h_coord e, if_neg he, mul_zero] at hq
        have hz : ∑ i : Fin n, A e i * ((b + ∑ g ∈ t, k g • g) i : ℤ) - d e = 0 := by
          exact_mod_cast hq
        linarith
    · rintro ⟨h_in, h_out⟩
      have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hk_exists : ∀ e : BFin, ∃ m : ℕ,
          (if e.1 ∈ t then B.repr (toRatVec x - toRatVec b) e else 0) = (m : ℚ) ∧
          B.repr (toRatVec x - toRatVec b) e = if e.1 ∈ t then (m : ℚ) else 0 := by
        intro e
        by_cases he : e.1 ∈ t
        · obtain ⟨hle, ⟨q, hq_dvd⟩⟩ := h_in e he
          have hq_nonneg : 0 ≤ q := by
            have : (0 : ℤ) ≤ (D : ℤ) * q := by linarith
            exact nonneg_of_mul_nonneg_right this (Int.natCast_pos.mpr hD_pos)
          refine ⟨q.toNat, ?_, ?_⟩
          · rw [if_pos he]
            have hq_rat := h_repr x e
            rw [hq_dvd] at hq_rat
            push_cast at hq_rat
            have h1 := mul_left_cancel₀ hD_q hq_rat.symm
            rw [h1]
            exact_mod_cast (Int.toNat_of_nonneg hq_nonneg).symm
          · rw [if_pos he]
            have hq_rat := h_repr x e
            rw [hq_dvd] at hq_rat
            push_cast at hq_rat
            have h1 := mul_left_cancel₀ hD_q hq_rat.symm
            rw [h1]
            exact_mod_cast (Int.toNat_of_nonneg hq_nonneg).symm
        · refine ⟨0, by simp [he], ?_⟩
          rw [if_neg he]
          have hq_rat := h_repr x e
          rw [h_out e he, sub_self, Int.cast_zero] at hq_rat
          simpa using (mul_eq_zero.mp hq_rat.symm).resolve_left hD_q
      choose m hm_eq hm_repr using hk_exists
      refine ⟨∑ e ∈ Finset.univ.filter (fun e : BFin => e.1 ∈ t), m e • e.1, ?_, ?_⟩
      · exact AddSubmonoid.sum_mem _ fun e he =>
          nsmul_mem (AddSubmonoid.subset_closure (Finset.mem_filter.mp he).2) _
      · rw [← toRatVec_inj, toRatVec_add, toRatVec_sum]
        have hx_sum : toRatVec x - toRatVec b =
            ∑ e ∈ Finset.univ.filter (fun e : BFin => e.1 ∈ t), toRatVec (m e • e.1) := by
          conv_lhs => rw [← B.sum_repr (toRatVec x - toRatVec b)]
          have hzero : ∀ e ∈ Finset.univ.filter (fun e : BFin => ¬ e.1 ∈ t),
              B.repr (toRatVec x - toRatVec b) e • B e = 0 := by
            intro e he
            rw [hm_repr e, if_neg (Finset.mem_filter.mp he).2, zero_smul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : BFin => e.1 ∈ t)
            (fun e => B.repr (toRatVec x - toRatVec b) e • B e)]
          rw [Finset.sum_eq_zero hzero, add_zero]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hm_repr e, if_pos (Finset.mem_filter.mp he).2, toRatVec_nsmul, hB_apply]
        exact (sub_eq_iff_eq_add'.mp hx_sum).symm
  let ℋ : Finset (LinIneq n) :=
    (Finset.univ.image fun e : BFin => (A e, d e)) ∪
      ((Finset.univ.filter fun e : BFin => e.1 ∉ t).image fun e : BFin => (-A e, -d e))
  refine ⟨ℋ, D, hD_pos, fun x y hH hmod => ?_⟩
  rw [h_mem_iff x, h_mem_iff y]
  have hle_equiv : ∀ e : BFin,
      d e ≤ ∑ i : Fin n, A e i * (x i : ℤ) ↔ d e ≤ ∑ i : Fin n, A e i * (y i : ℤ) := by
    intro e
    have hmem : (A e, d e) ∈ ℋ :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
    exact hH _ hmem
  have heq_equiv : ∀ e : BFin, e.1 ∉ t →
      (∑ i : Fin n, A e i * (x i : ℤ) = d e ↔ ∑ i : Fin n, A e i * (y i : ℤ) = d e) := by
    intro e he
    have h1 := hle_equiv e
    have hmem2 : (-A e, -d e) ∈ ℋ := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
    have h2 := hH _ hmem2
    simp only [LinIneq.holds, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h2
    omega
  have hdvd_equiv : ∀ e : BFin,
      (D : ℤ) ∣ (∑ i : Fin n, A e i * (x i : ℤ) - d e) ↔
        (D : ℤ) ∣ (∑ i : Fin n, A e i * (y i : ℤ) - d e) := by
    intro e
    have hdiff : (D : ℤ) ∣
        ((∑ i : Fin n, A e i * (x i : ℤ) - d e) - (∑ i : Fin n, A e i * (y i : ℤ) - d e)) := by
      have hsub : (∑ i : Fin n, A e i * (x i : ℤ) - d e) - (∑ i : Fin n, A e i * (y i : ℤ) - d e) =
          ∑ i : Fin n, A e i * ((x i : ℤ) - (y i : ℤ)) := by
        calc (∑ i : Fin n, A e i * (x i : ℤ) - d e) - (∑ i : Fin n, A e i * (y i : ℤ) - d e)
            = ∑ i : Fin n, A e i * (x i : ℤ) - ∑ i : Fin n, A e i * (y i : ℤ) := by ring
          _ = ∑ i : Fin n, A e i * ((x i : ℤ) - (y i : ℤ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub]
      refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ (A e i)
      have hmi : (x i : ℤ) % (D : ℤ) = (y i : ℤ) % (D : ℤ) := by
        exact_mod_cast hmod i
      exact Int.modEq_iff_dvd.mp hmi.symm
    exact dvd_iff_dvd_of_dvd_sub hdiff
  refine and_congr (forall_congr' fun e => forall_congr' fun _ =>
    and_congr (hle_equiv e) (hdvd_equiv e)) (forall_congr' fun e => forall_congr' fun he => heq_equiv e he)

private lemma semilinear_hyperplanes_modulus {n : ℕ} {X : Set (Fin n → ℕ)}
    (hX : IsSemilinearSet X) :
    ∃ (ℋ : Finset (LinIneq n)) (M : ℕ), 0 < M ∧
      ∀ x y : Fin n → ℕ,
        (∀ H ∈ ℋ, H.holds x ↔ H.holds y) →
        (∀ i : Fin n, x i % M = y i % M) →
        (x ∈ X ↔ y ∈ X) := by
  classical
  have hP := hX.isProperSemilinearSet
  rw [isProperSemilinearSet_iff] at hP
  obtain ⟨𝒮, h𝒮, rfl⟩ := hP
  have h_each : ∀ S ∈ 𝒮, ∃ (ℋ_S : Finset (LinIneq n)) (M_S : ℕ), 0 < M_S ∧
      ∀ x y : Fin n → ℕ,
        (∀ H ∈ ℋ_S, H.holds x ↔ H.holds y) →
        (∀ i : Fin n, x i % M_S = y i % M_S) →
        (x ∈ S ↔ y ∈ S) := fun S hS => proper_linear_hyperplanes_modulus (h𝒮 S hS)
  choose! ℋf Mf hMf_pos hMf using h_each
  refine ⟨𝒮.biUnion ℋf, ∏ S ∈ 𝒮, Mf S, Finset.prod_pos fun S hS => hMf_pos S hS,
    fun x y hH hmod => ?_⟩
  simp only [Set.mem_sUnion, Finset.mem_coe]
  refine exists_congr fun S => and_congr_right fun hS => ?_
  refine hMf S hS x y (fun H hHS => hH H (Finset.mem_biUnion.mpr ⟨S, hS, hHS⟩)) fun i => ?_
  have hdvd : Mf S ∣ ∏ T ∈ 𝒮, Mf T := Finset.dvd_prod_of_mem _ hS
  exact Nat.ModEq.of_dvd hdvd (hmod i)

end HyperplanesAndModulus

section SimplicialCones

private structure SimpCone (n : ℕ) where
  apex : Fin n → ℝ
  k : ℕ
  ray : Fin k → Fin n → ℕ
  indep : LinearIndependent ℝ (fun j : Fin k => fun i : Fin n => (ray j i : ℝ))

private def SimpCone.pts {n : ℕ} (C : SimpCone n) : Set (Fin n → ℕ) :=
  {x | ∃ r : Fin C.k → ℝ, (∀ j, 0 ≤ r j) ∧
    ∀ i, (x i : ℝ) = C.apex i + ∑ j, r j * (C.ray j i : ℝ)}

private lemma SimpCone.k_le {n : ℕ} (C : SimpCone n) : C.k ≤ n := by
  simpa [Fintype.card_fin, Module.finrank_fin_fun] using C.indep.fintype_card_le_finrank

private lemma SimpCone.coeff_unique {n : ℕ} (C : SimpCone n) {x : Fin n → ℕ}
    {r₁ r₂ : Fin C.k → ℝ}
    (h₁ : ∀ i : Fin n, (x i : ℝ) = C.apex i + ∑ j, r₁ j * (C.ray j i : ℝ))
    (h₂ : ∀ i : Fin n, (x i : ℝ) = C.apex i + ∑ j, r₂ j * (C.ray j i : ℝ)) :
    r₁ = r₂ := by
  have hlin : ∑ j : Fin C.k, (r₁ j - r₂ j) • (fun i : Fin n => (C.ray j i : ℝ)) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    have e1 := h₁ i
    have e2 := h₂ i
    linarith
  ext j
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp C.indep) (fun j => r₁ j - r₂ j) hlin j)

private lemma SimpCone.exists_dual_int_matrix {n : ℕ} (C : SimpCone n) :
    ∃ (D : ℕ) (M : Fin C.k → Fin n → ℤ), 0 < D ∧
      ∀ (x : Fin n → ℕ) (r : Fin C.k → ℝ),
        (∀ i : Fin n, (x i : ℝ) = C.apex i + ∑ j, r j * (C.ray j i : ℝ)) →
        ∀ j : Fin C.k,
          (D : ℝ) * r j = ((∑ i : Fin n, M j i * (x i : ℤ) : ℤ) : ℝ) -
            ∑ i : Fin n, (M j i : ℝ) * C.apex i := by
  have h_rat_ind : LinearIndependent ℚ (fun j : Fin C.k => toRatVec (C.ray j)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    have hreal : ∑ l : Fin C.k, (f l : ℝ) • (fun i : Fin n => (C.ray l i : ℝ)) = 0 := by
      ext i
      have hfi := congr_fun hf i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, toRatVec] at hfi ⊢
      exact_mod_cast hfi
    have hj0 := (Fintype.linearIndependent_iff.mp C.indep) (fun l => (f l : ℝ)) hreal j
    exact_mod_cast hj0
  let Lmap : (Fin C.k → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    Fintype.linearCombination ℚ (fun j : Fin C.k => toRatVec (C.ray j))
  have hL_ker : LinearMap.ker Lmap = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    simp only [Submodule.mem_bot]
    ext j
    exact (Fintype.linearIndependent_iff.mp h_rat_ind) f
      (by simpa [Lmap, Fintype.linearCombination_apply] using hf) j
  obtain ⟨φ, hφ⟩ := Lmap.exists_leftInverse_of_injective hL_ker
  have hφ_ray : ∀ j : Fin C.k, φ (toRatVec (C.ray j)) = Pi.single j (1 : ℚ) := by
    intro j
    have := LinearMap.congr_fun hφ (Pi.single j (1 : ℚ))
    simpa [Lmap, Fintype.linearCombination_apply] using this
  let c : Fin C.k → Fin n → ℚ := fun j i => φ (Pi.single i (1 : ℚ)) j
  let D : ℕ := ∏ j : Fin C.k, ∏ i : Fin n, (c j i).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (c j i).den_pos
  have hD_dvd : ∀ (j : Fin C.k) (i : Fin n), (c j i).den ∣ D := fun j i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun i => (c j i).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun j => ∏ i, (c j i).den) (Finset.mem_univ j))
  let M : Fin C.k → Fin n → ℤ := fun j i => ((D : ℚ) * c j i).num
  have hM_eq : ∀ (j : Fin C.k) (i : Fin n), (M j i : ℚ) = (D : ℚ) * c j i := by
    intro j i
    obtain ⟨m, hm⟩ := hD_dvd j i
    have hm_rat : (D : ℚ) * c j i = ((m : ℤ) * (c j i).num : ℤ) := by
      calc (D : ℚ) * c j i
          = (((c j i).den * m : ℕ) : ℚ) * c j i := by rw [hm]
        _ = (m : ℚ) * (c j i * (c j i).den) := by push_cast; ring
        _ = (m : ℚ) * (c j i).num := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℤ) * (c j i).num : ℤ) := by push_cast; ring
    have hnum : M j i = (m : ℤ) * (c j i).num := by
      dsimp only [M]
      rw [hm_rat, Rat.num_intCast]
    rw [hnum, ← hm_rat]
  have hM_dual : ∀ j j' : Fin C.k,
      ∑ i : Fin n, (M j i : ℝ) * (C.ray j' i : ℝ) = if j = j' then (D : ℝ) else 0 := by
    intro j j'
    have hq : ∑ i : Fin n, (M j i : ℚ) * (C.ray j' i : ℚ) = if j = j' then (D : ℚ) else 0 := by
      have hdecomp : toRatVec (C.ray j') =
          ∑ i : Fin n, (C.ray j' i : ℚ) • Pi.single i (1 : ℚ) := by
        ext i'; simp [toRatVec, Finset.sum_apply, Pi.single_apply]
      have hφ_j : φ (toRatVec (C.ray j')) j = if j = j' then 1 else 0 := by
        rw [hφ_ray j', Pi.single_apply]
      have hφ_sum : φ (toRatVec (C.ray j')) j =
          ∑ i : Fin n, (C.ray j' i : ℚ) * c j i := by
        rw [hdecomp, map_sum]
        simp [c, Finset.sum_apply, smul_eq_mul]
      rw [hφ_sum] at hφ_j
      calc ∑ i : Fin n, (M j i : ℚ) * (C.ray j' i : ℚ)
          = ∑ i : Fin n, ((D : ℚ) * c j i) * (C.ray j' i : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hM_eq j i]
        _ = (D : ℚ) * ∑ i : Fin n, (C.ray j' i : ℚ) * c j i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (D : ℚ) * (if j = j' then 1 else 0) := by rw [hφ_j]
        _ = if j = j' then (D : ℚ) else 0 := by split_ifs <;> simp
    exact_mod_cast hq
  refine ⟨D, M, hD_pos, fun x r hx j => ?_⟩
  have hsum : ∑ i : Fin n, (M j i : ℝ) * (x i : ℝ) =
      ∑ i : Fin n, (M j i : ℝ) * C.apex i +
        ∑ i : Fin n, (M j i : ℝ) * ∑ j', r j' * (C.ray j' i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hx i, mul_add]
  have hswap : ∑ i : Fin n, (M j i : ℝ) * ∑ j', r j' * (C.ray j' i : ℝ) =
      ∑ j' : Fin C.k, r j' * ∑ i : Fin n, (M j i : ℝ) * (C.ray j' i : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hswap] at hsum
  simp only [hM_dual, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  have hcast : ((∑ i : Fin n, M j i * (x i : ℤ) : ℤ) : ℝ) =
      ∑ i : Fin n, (M j i : ℝ) * (x i : ℝ) := by
    push_cast; rfl
  linarith

private lemma SimpCone.finite_coeff_lt {n : ℕ} (C : SimpCone n) (j : Fin C.k) (B : ℝ) :
    {t : ℝ | ∃ x : Fin n → ℕ, ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
      (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
      r j = t ∧ t < B}.Finite := by
  obtain ⟨D, M, hD_pos, hM⟩ := C.exists_dual_int_matrix
  let cj : ℝ := ∑ i : Fin n, (M j i : ℝ) * C.apex i
  let F : Finset ℝ := (Finset.Icc ⌊cj⌋ ⌈(D : ℝ) * B + cj⌉).image
    fun m : ℤ => ((m : ℝ) - cj) / (D : ℝ)
  refine F.finite_toSet.subset ?_
  rintro t ⟨x, r, hr_nn, hxr, rfl, hlt⟩
  let m : ℤ := ∑ i : Fin n, M j i * (x i : ℤ)
  have hm_eq : (D : ℝ) * r j = (m : ℝ) - cj := hM x r hxr j
  have hD_pos_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hm_ge : ⌊cj⌋ ≤ m := by
    rw [Int.floor_le_iff]
    have hnn : 0 ≤ (D : ℝ) * r j := mul_nonneg hD_pos_r.le (hr_nn j)
    linarith [Int.lt_floor_add_one cj]
  have hm_le : m ≤ ⌈(D : ℝ) * B + cj⌉ := by
    refine Int.le_ceil_iff.mpr ?_
    have hlt' : (D : ℝ) * r j < (D : ℝ) * B := mul_lt_mul_of_pos_left hlt hD_pos_r
    linarith [Int.ceil_lt_add_one ((D : ℝ) * B + cj)]
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, ?_⟩
  rw [← hm_eq, mul_div_cancel_left₀ _ hD_pos_r.ne']

private lemma SimpCone.exists_min_pos_diff {n : ℕ} (C : SimpCone n) (p q : Fin C.k)
    (α β : ℕ) (hα : 0 < α)
    (hne : ∃ (x : Fin n → ℕ) (r : Fin C.k → ℝ), (∀ l, 0 ≤ r l) ∧
      (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
      (β : ℝ) * r q < (α : ℝ) * r p) :
    ∃ ε > 0, ∀ (x : Fin n → ℕ) (r : Fin C.k → ℝ),
      (∀ l, 0 ≤ r l) →
      (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) →
      (β : ℝ) * r q < (α : ℝ) * r p →
      ε ≤ r p - ((β : ℝ) / (α : ℝ)) * r q := by
  obtain ⟨D, M, hD_pos, hM⟩ := C.exists_dual_int_matrix
  obtain ⟨x₀, r₀, hr₀_nn, hx₀r₀, hx₀_lt⟩ := hne
  let cp : ℝ := ∑ i : Fin n, (M p i : ℝ) * C.apex i
  let cq : ℝ := ∑ i : Fin n, (M q i : ℝ) * C.apex i
  let c₀ : ℝ := (α : ℝ) * cp - (β : ℝ) * cq
  let v₀ : ℝ := (α : ℝ) * r₀ p - (β : ℝ) * r₀ q
  have hv₀_pos : 0 < v₀ := sub_pos.mpr hx₀_lt
  have hD_pos_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hα_pos_r : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  let K₀ : ℤ := (α : ℤ) * (∑ i : Fin n, M p i * (x₀ i : ℤ)) -
    (β : ℤ) * (∑ i : Fin n, M q i * (x₀ i : ℤ))
  have hK₀_eq : (D : ℝ) * v₀ = (K₀ : ℝ) - c₀ := by
    have hp := hM x₀ r₀ hx₀r₀ p
    have hq := hM x₀ r₀ hx₀r₀ q
    dsimp only [v₀, K₀, c₀, cp, cq]
    push_cast at hp hq ⊢
    linear_combination (α : ℝ) * hp - (β : ℝ) * hq
  let S : Finset ℝ :=
    ((Finset.Icc ⌊c₀⌋ ⌈c₀ + (D : ℝ) * v₀⌉).filter (fun K : ℤ => c₀ < (K : ℝ))).image
      fun K : ℤ => ((K : ℝ) - c₀) / ((D : ℝ) * (α : ℝ))
  have hS_ne : S.Nonempty := by
    refine ⟨((K₀ : ℝ) - c₀) / ((D : ℝ) * (α : ℝ)), Finset.mem_image.mpr ⟨K₀, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Int.floor_le_iff.mpr ?_
      have := mul_pos hD_pos_r hv₀_pos
      linarith [Int.lt_floor_add_one c₀]
    · refine Int.le_ceil_iff.mpr ?_
      linarith [Int.ceil_lt_add_one (c₀ + (D : ℝ) * v₀)]
    · have := mul_pos hD_pos_r hv₀_pos
      linarith
  let ε : ℝ := S.min' hS_ne
  have hε_pos : 0 < ε := by
    obtain ⟨K, hK, hKeq⟩ := Finset.mem_image.mp (S.min'_mem hS_ne)
    have hcK : c₀ < (K : ℝ) := (Finset.mem_filter.mp hK).2
    have hε_eq : ε = ((K : ℝ) - c₀) / ((D : ℝ) * (α : ℝ)) := hKeq.symm
    rw [hε_eq]
    exact div_pos (sub_pos.mpr hcK) (mul_pos hD_pos_r hα_pos_r)
  refine ⟨ε, hε_pos, fun x r _ hxr hlt => ?_⟩
  let v : ℝ := (α : ℝ) * r p - (β : ℝ) * r q
  have hv_pos : 0 < v := sub_pos.mpr hlt
  have hv_eq : r p - ((β : ℝ) / (α : ℝ)) * r q = v / (α : ℝ) := by
    dsimp only [v]; field_simp
  rw [hv_eq]
  by_cases hv_le : v ≤ v₀
  · let K : ℤ := (α : ℤ) * (∑ i : Fin n, M p i * (x i : ℤ)) -
      (β : ℤ) * (∑ i : Fin n, M q i * (x i : ℤ))
    have hK_eq : (D : ℝ) * v = (K : ℝ) - c₀ := by
      have hp := hM x r hxr p
      have hq := hM x r hxr q
      dsimp only [v, K, c₀, cp, cq]
      push_cast at hp hq ⊢
      linear_combination (α : ℝ) * hp - (β : ℝ) * hq
    have hK_mem : v / (α : ℝ) ∈ S := by
      refine Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · refine Int.floor_le_iff.mpr ?_
        have := mul_pos hD_pos_r hv_pos
        linarith [Int.lt_floor_add_one c₀]
      · refine Int.le_ceil_iff.mpr ?_
        have : (D : ℝ) * v ≤ (D : ℝ) * v₀ := mul_le_mul_of_nonneg_left hv_le hD_pos_r.le
        linarith [Int.ceil_lt_add_one (c₀ + (D : ℝ) * v₀)]
      · have := mul_pos hD_pos_r hv_pos
        linarith
      · rw [← hK_eq]
        field_simp
    exact Finset.min'_le S _ hK_mem
  · rw [not_le] at hv_le
    have hv₀_mem : v₀ / (α : ℝ) ∈ S := by
      refine Finset.mem_image.mpr ⟨K₀, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Int.floor_le_iff.mpr ?_
          have := mul_pos hD_pos_r hv₀_pos
          linarith [Int.lt_floor_add_one c₀]
        · refine Int.le_ceil_iff.mpr ?_
          linarith [Int.ceil_lt_add_one (c₀ + (D : ℝ) * v₀)]
        · have := mul_pos hD_pos_r hv₀_pos
          linarith
      · rw [← hK₀_eq]
        field_simp
    exact (Finset.min'_le S _ hv₀_mem).trans (div_le_div_of_nonneg_right hv_le.le hα_pos_r.le)

private def univCone (n : ℕ) : SimpCone n where
  apex := 0
  k := n
  ray := fun j => Pi.single j 1
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    have hj := congr_fun hf j
    simpa [Finset.sum_apply, Pi.single_apply] using hj

private lemma univCone_pts (n : ℕ) : (univCone n).pts = Set.univ := by
  ext x
  refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨fun j => (x j : ℝ),
    fun j => Nat.cast_nonneg _, fun i => ?_⟩⟩
  simp only [univCone, Pi.zero_apply, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private def SimpCone.removeRay {n k' : ℕ} (C : SimpCone n) (hk : C.k = k' + 1)
    (j₀ : Fin (k' + 1)) (u : Fin n → ℝ) : SimpCone n where
  apex := u
  k := k'
  ray := fun j => C.ray (Fin.cast hk.symm (j₀.succAbove j))
  indep := C.indep.comp (fun j : Fin k' => Fin.cast hk.symm (j₀.succAbove j))
    ((Fin.cast_injective hk.symm).comp j₀.succAbove_right_injective)

private def SimpCone.replaceRay {n : ℕ} (C : SimpCone n) (p q : Fin C.k) (hpq : p ≠ q)
    (α β : ℕ) (hα : 0 < α) (u : Fin n → ℝ) : SimpCone n where
  apex := u
  k := C.k
  ray := fun j => if j = q then (fun i => β * C.ray p i + α * C.ray q i) else C.ray j
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c' : Fin C.k → ℝ := fun j =>
      if j = p then c p + (β : ℝ) * c q
      else if j = q then (α : ℝ) * c q
      else c j
    have hc' : ∑ j : Fin C.k, c' j • (fun i : Fin n => (C.ray j i : ℝ)) = 0 := by
      ext i
      have hci := congr_fun hc i
      have h_eq : ∑ j : Fin C.k, c' j * (C.ray j i : ℝ) =
          ∑ j : Fin C.k, c j *
            ((if j = q then β * C.ray p i + α * C.ray q i else C.ray j i : ℕ) : ℝ) := by
        have h1 : ∑ j : Fin C.k, c' j * (C.ray j i : ℝ) =
            c' p * (C.ray p i : ℝ) + c' q * (C.ray q i : ℝ) +
              ∑ j ∈ (Finset.univ.erase q).erase p, c' j * (C.ray j i : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
          ring
        have h2 : ∑ j : Fin C.k, c j *
              ((if j = q then β * C.ray p i + α * C.ray q i else C.ray j i : ℕ) : ℝ) =
            c p * (C.ray p i : ℝ) +
              c q * ((β : ℝ) * (C.ray p i : ℝ) + (α : ℝ) * (C.ray q i : ℝ)) +
              ∑ j ∈ (Finset.univ.erase q).erase p, c j * (C.ray j i : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
          simp only [↓reduceIte, hpq, Nat.cast_add, Nat.cast_mul]
          have hsum_er : ∑ j ∈ (Finset.univ.erase q).erase p, c j *
                ((if j = q then β * C.ray p i + α * C.ray q i else C.ray j i : ℕ) : ℝ) =
              ∑ j ∈ (Finset.univ.erase q).erase p, c j * (C.ray j i : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjq : j ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hjq]
          rw [hsum_er]
          ring
        rw [h1, h2]
        have hc'p : c' p = c p + (β : ℝ) * c q := by simp [c']
        have hc'q : c' q = (α : ℝ) * c q := by simp [c', hpq.symm]
        have hsum_er : ∑ j ∈ (Finset.univ.erase q).erase p, c' j * (C.ray j i : ℝ) =
            ∑ j ∈ (Finset.univ.erase q).erase p, c j * (C.ray j i : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
          have hjq : j ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [c', hjp, hjq]
        rw [hc'p, hc'q, hsum_er]
        ring
      have hfun : ∀ j : Fin C.k,
          (((if j = q then fun i => β * C.ray p i + α * C.ray q i else C.ray j) i : ℕ) : ℝ) =
            ((if j = q then β * C.ray p i + α * C.ray q i else C.ray j i : ℕ) : ℝ) :=
        fun j => by split_ifs <;> rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci ⊢
      simp_rw [hfun] at hci
      linarith
    have hzero := Fintype.linearIndependent_iff.mp C.indep c' hc'
    have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
    have hcq : c q = 0 := by
      have hq := hzero q
      simp only [c', hpq.symm, ↓reduceIte, mul_eq_zero] at hq
      exact hq.resolve_left hα_ne
    have hcp : c p = 0 := by
      have hp := hzero p
      simp only [c', ↓reduceIte, hcq, mul_zero, add_zero] at hp
      exact hp
    intro j
    by_cases hjp : j = p
    · subst hjp; exact hcp
    · by_cases hjq : j = q
      · subst hjq; exact hcq
      · have hj := hzero j
        simpa [c', hjp, hjq] using hj

private def SimpCone.mergeTwoRays {n k' : ℕ} (C : SimpCone n) (hk : C.k = k' + 1)
    (p q : Fin (k' + 1)) (hpq : p ≠ q) (α β : ℕ) (hα : 0 < α) : SimpCone n where
  apex := C.apex
  k := k'
  ray := fun j =>
    let idx := q.succAbove j
    if idx = p then fun i => β * C.ray (Fin.cast hk.symm p) i + α * C.ray (Fin.cast hk.symm q) i
    else C.ray (Fin.cast hk.symm idx)
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨jp, hjp⟩ : ∃ jp : Fin k', q.succAbove jp = p :=
      Fin.exists_succAbove_eq hpq
    let p' : Fin C.k := Fin.cast hk.symm p
    let q' : Fin C.k := Fin.cast hk.symm q
    have hpq' : p' ≠ q' := fun h => hpq (Fin.cast_injective hk.symm h)
    let c' : Fin C.k → ℝ := fun l =>
      let l₀ := Fin.cast hk l
      if l₀ = p then (β : ℝ) * c jp
      else if l₀ = q then (α : ℝ) * c jp
      else ∑ j : Fin k', if q.succAbove j = l₀ then c j else 0
    have hc' : ∑ l : Fin C.k, c' l • (fun i : Fin n => (C.ray l i : ℝ)) = 0 := by
      ext i
      have hci := congr_fun hc i
      have h_lhs : ∑ l : Fin C.k, c' l * (C.ray l i : ℝ) =
          c jp * ((β : ℝ) * (C.ray p' i : ℝ) + (α : ℝ) * (C.ray q' i : ℝ)) +
            ∑ j ∈ Finset.univ.erase jp, c j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) := by
        have h1 : ∑ l : Fin C.k, c' l * (C.ray l i : ℝ) =
            c' p' * (C.ray p' i : ℝ) + c' q' * (C.ray q' i : ℝ) +
              ∑ l ∈ (Finset.univ.erase q').erase p', c' l * (C.ray l i : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q'),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq', Finset.mem_univ p'⟩)]
          ring
        have h_bij : ∑ j ∈ Finset.univ.erase jp,
              c j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) =
            ∑ l ∈ (Finset.univ.erase q').erase p', c' l * (C.ray l i : ℝ) := by
          refine Finset.sum_bij (fun j _ => Fin.cast hk.symm (q.succAbove j)) ?_ ?_ ?_ ?_
          · intro j hj
            have hj_ne : j ≠ jp := (Finset.mem_erase.mp hj).1
            have h1' : Fin.cast hk.symm (q.succAbove j) ≠ q' := fun heq =>
              q.succAbove_ne j (Fin.cast_injective hk.symm heq)
            have h2' : Fin.cast hk.symm (q.succAbove j) ≠ p' := fun heq => by
              apply hj_ne
              apply q.succAbove_right_injective
              rw [hjp]
              exact Fin.cast_injective hk.symm heq
            exact Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_univ _⟩⟩
          · intro j₁ _ j₂ _ heq
            exact q.succAbove_right_injective (Fin.cast_injective hk.symm heq)
          · intro l hl
            have hlp : l ≠ p' := (Finset.mem_erase.mp hl).1
            have hlq : l ≠ q' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hlq₀ : Fin.cast hk l ≠ q := fun heq =>
              hlq (Fin.cast_injective hk (by simpa [q'] using heq))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hlq₀
            refine ⟨j, Finset.mem_erase.mpr ⟨fun heq => hlp ?_, Finset.mem_univ j⟩, ?_⟩
            · apply Fin.cast_injective hk
              simpa [p'] using (heq ▸ hj : q.succAbove jp = Fin.cast hk l).symm.trans hjp
            · exact Fin.cast_injective hk (by simpa using hj)
          · intro j hj
            have hj_ne : j ≠ jp := (Finset.mem_erase.mp hj).1
            have hcast_eq : Fin.cast hk (Fin.cast hk.symm (q.succAbove j)) = q.succAbove j :=
              Fin.ext rfl
            have h_p : q.succAbove j ≠ p := by
              simpa [← hjp] using fun heq => hj_ne (q.succAbove_right_injective heq)
            have h_q : q.succAbove j ≠ q := q.succAbove_ne j
            have hc'_val : c' (Fin.cast hk.symm (q.succAbove j)) = c j := by
              dsimp only [c']
              rw [hcast_eq, if_neg h_p, if_neg h_q]
              rw [Finset.sum_eq_single j]
              · simp
              · intro b _ hb
                simp [q.succAbove_right_injective.ne hb]
              · intro hmem; exact (hmem (Finset.mem_univ j)).elim
            rw [hc'_val]
        rw [h1, ← h_bij]
        have hc'p : c' p' = (β : ℝ) * c jp := by
          have : Fin.cast hk p' = p := Fin.ext rfl
          simp [c', this]
        have hc'q : c' q' = (α : ℝ) * c jp := by
          have : Fin.cast hk q' = q := Fin.ext rfl
          simp [c', this, hpq.symm]
        rw [hc'p, hc'q]
        ring
      have h_rhs : ∑ j : Fin k', c j *
            ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
              else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) =
          c jp * ((β : ℝ) * (C.ray p' i : ℝ) + (α : ℝ) * (C.ray q' i : ℝ)) +
            ∑ j ∈ Finset.univ.erase jp, c j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jp), hjp]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_ne : j ≠ jp := (Finset.mem_erase.mp hj).1
        have hne : q.succAbove j ≠ p := by
          rw [← hjp]
          exact q.succAbove_right_injective.ne hj_ne
        simp [hne]
      have hfun : ∀ j : Fin k',
          (((if q.succAbove j = p then fun i => β * C.ray p' i + α * C.ray q' i
              else C.ray (Fin.cast hk.symm (q.succAbove j))) i : ℕ) : ℝ) =
            ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
              else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) :=
        fun j => by split_ifs <;> rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci ⊢
      dsimp only [p', q'] at h_rhs hfun
      simp_rw [hfun] at hci
      linarith
    have hzero := Fintype.linearIndependent_iff.mp C.indep c' hc'
    have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
    have hcjp : c jp = 0 := by
      have hq := hzero q'
      have hq_cast : Fin.cast hk q' = q := Fin.ext rfl
      dsimp only [c'] at hq
      rw [hq_cast, if_neg hpq.symm, if_pos rfl] at hq
      exact (mul_eq_zero.mp hq).resolve_left hα_ne
    intro j
    by_cases hj : j = jp
    · subst hj; exact hcjp
    · have hj_cast := hzero (Fin.cast hk.symm (q.succAbove j))
      have hj_eq : Fin.cast hk (Fin.cast hk.symm (q.succAbove j)) = q.succAbove j := Fin.ext rfl
      have h_p : q.succAbove j ≠ p := by
        rw [← hjp]
        exact q.succAbove_right_injective.ne hj
      have h_q : q.succAbove j ≠ q := q.succAbove_ne j
      dsimp only [c'] at hj_cast
      rw [hj_eq, if_neg h_p, if_neg h_q] at hj_cast
      rw [Finset.sum_eq_single j] at hj_cast
      · simpa using hj_cast
      · intro b _ hb
        simp [q.succAbove_right_injective.ne hb]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim

end SimplicialCones

section HyperplaneRefinement

private def rayVal {n : ℕ} (H : LinIneq n) (v : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, H.1 i * (v i : ℤ)

private def apexVal {n : ℕ} (H : LinIneq n) (C : SimpCone n) : ℝ :=
  ∑ i : Fin n, (H.1 i : ℝ) * C.apex i

private lemma linIneq_val_eq {n : ℕ} (H : LinIneq n) (C : SimpCone n)
    {x : Fin n → ℕ} {r : Fin C.k → ℝ}
    (hxr : ∀ i : Fin n, (x i : ℝ) = C.apex i + ∑ j, r j * (C.ray j i : ℝ)) :
    ((∑ i : Fin n, H.1 i * (x i : ℤ) : ℤ) : ℝ) =
      apexVal H C + ∑ j : Fin C.k, r j * (rayVal H (C.ray j) : ℝ) := by
  have h1 : ((∑ i : Fin n, H.1 i * (x i : ℤ) : ℤ) : ℝ) =
      ∑ i : Fin n, (H.1 i : ℝ) * (x i : ℝ) := by
    push_cast; rfl
  rw [h1]
  have h2 : ∑ i : Fin n, (H.1 i : ℝ) * (x i : ℝ) =
      ∑ i : Fin n, (H.1 i : ℝ) * C.apex i +
        ∑ i : Fin n, (H.1 i : ℝ) * ∑ j : Fin C.k, r j * (C.ray j i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hxr i, mul_add]
  rw [h2]
  dsimp only [apexVal, rayVal]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma linIneq_holds_iff_real {n : ℕ} (H : LinIneq n) (C : SimpCone n)
    {x : Fin n → ℕ} {r : Fin C.k → ℝ}
    (hxr : ∀ i : Fin n, (x i : ℝ) = C.apex i + ∑ j, r j * (C.ray j i : ℝ)) :
    H.holds x ↔ (H.2 : ℝ) ≤ apexVal H C + ∑ j : Fin C.k, r j * (rayVal H (C.ray j) : ℝ) := by
  rw [LinIneq.holds, ← linIneq_val_eq H C hxr]
  exact_mod_cast Iff.rfl

private lemma SimpCone.shift_pts {n : ℕ} (C : SimpCone n) (j₀ : Fin C.k)
    {B : ℝ} (hB : 0 ≤ B) :
    ({ apex := fun i => C.apex i + B * (C.ray j₀ i : ℝ)
       k := C.k
       ray := C.ray
       indep := C.indep } : SimpCone n).pts =
      {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
        (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧ B ≤ r j₀} := by
  ext x
  simp only [SimpCone.pts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r', hr'_nn, hxr'⟩
    let r : Fin C.k → ℝ := fun l => if l = j₀ then r' l + B else r' l
    refine ⟨r, fun l => ?_, fun i => ?_, ?_⟩
    · dsimp only [r]; split_ifs <;> linarith [hr'_nn l]
    · rw [hxr' i]
      dsimp only [r]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [↓reduceIte]
      have h_er : ∑ l ∈ Finset.univ.erase j₀,
            (if l = j₀ then r' l + B else r' l) * (C.ray l i : ℝ) =
          ∑ l ∈ Finset.univ.erase j₀, r' l * (C.ray l i : ℝ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        simp [(Finset.mem_erase.mp hl).1]
      rw [h_er]
      ring
    · simp only [r, ↓reduceIte]; linarith [hr'_nn j₀]
  · rintro ⟨r, hr_nn, hxr, hrj⟩
    let r' : Fin C.k → ℝ := fun l => if l = j₀ then r l - B else r l
    refine ⟨r', fun l => ?_, fun i => ?_⟩
    · dsimp only [r']; split_ifs with h
      · subst h; linarith
      · exact hr_nn l
    · rw [hxr i]
      dsimp only [r']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [↓reduceIte]
      have h_er : ∑ l ∈ Finset.univ.erase j₀,
            (if l = j₀ then r l - B else r l) * (C.ray l i : ℝ) =
          ∑ l ∈ Finset.univ.erase j₀, r l * (C.ray l i : ℝ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        simp [(Finset.mem_erase.mp hl).1]
      rw [h_er]
      ring

private lemma SimpCone.removeRay_pts {n k' : ℕ} (C : SimpCone n) (hk : C.k = k' + 1)
    (j₀ : Fin (k' + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (C.removeRay hk j₀ (fun i => C.apex i + t * (C.ray (Fin.cast hk.symm j₀) i : ℝ))).pts =
      {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
        (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
        r (Fin.cast hk.symm j₀) = t} := by
  classical
  ext x
  simp only [SimpCone.pts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r', hr'_nn, hxr'⟩
    let r₁ : Fin k' → ℝ := r'
    have hr₁_nn : ∀ j : Fin k', 0 ≤ r₁ j := fun j => hr'_nn j
    have hxr₁ : ∀ i : Fin n, (x i : ℝ) =
        (C.apex i + t * (C.ray (Fin.cast hk.symm j₀) i : ℝ)) +
          ∑ j : Fin k', r₁ j * (C.ray (Fin.cast hk.symm (j₀.succAbove j)) i : ℝ) := by
      intro i
      dsimp only [SimpCone.removeRay] at hxr'
      convert hxr' i
      congr 1
    let r : Fin C.k → ℝ := fun l =>
      (if l = Fin.cast hk.symm j₀ then t else 0) +
        ∑ j : Fin k', if Fin.cast hk.symm (j₀.succAbove j) = l then r₁ j else 0
    refine ⟨r, fun l => ?_, fun i => ?_, ?_⟩
    · refine add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun j _ => ?_)
      split_ifs <;> [exact hr₁_nn j; exact le_rfl]
    · rw [hxr₁ i]
      have h_split : ∑ l : Fin C.k, r l * (C.ray l i : ℝ) =
          t * (C.ray (Fin.cast hk.symm j₀) i : ℝ) +
            ∑ j : Fin k', r₁ j * (C.ray (Fin.cast hk.symm (j₀.succAbove j)) i : ℝ) := by
        have h_bij : ∑ j : Fin k', r₁ j * (C.ray (Fin.cast hk.symm (j₀.succAbove j)) i : ℝ) =
            ∑ l ∈ Finset.univ.erase (Fin.cast hk.symm j₀),
              r l * (C.ray l i : ℝ) := by
          refine Finset.sum_bij (fun j _ => Fin.cast hk.symm (j₀.succAbove j)) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_erase.mpr
              ⟨fun heq => j₀.succAbove_ne j (Fin.cast_injective hk.symm heq), Finset.mem_univ _⟩
          · intro j₁ _ j₂ _ heq
            exact j₀.succAbove_right_injective (Fin.cast_injective hk.symm heq)
          · intro l hl
            have hl_ne : Fin.cast hk l ≠ j₀ := fun heq =>
              (Finset.mem_erase.mp hl).1 (Fin.cast_injective hk (by simpa using heq))
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hl_ne
            exact ⟨j, Finset.mem_univ j, Fin.cast_injective hk (by simpa using hj)⟩
          · intro j _
            have hne : Fin.cast hk.symm (j₀.succAbove j) ≠ Fin.cast hk.symm j₀ :=
              fun heq => j₀.succAbove_ne j (Fin.cast_injective hk.symm heq)
            have hsum_j : r (Fin.cast hk.symm (j₀.succAbove j)) = r₁ j := by
              dsimp only [r]
              rw [if_neg hne, zero_add, Finset.sum_eq_single j]
              · simp
              · intro b _ hb
                rw [if_neg]
                exact fun heq => hb (j₀.succAbove_right_injective (Fin.cast_injective hk.symm heq))
              · intro hmem; exact (hmem (Finset.mem_univ j)).elim
            rw [hsum_j]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.cast hk.symm j₀)), h_bij]
        congr 1
        dsimp only [r]
        rw [if_pos rfl]
        have h0 : ∑ j : Fin k',
            (if Fin.cast hk.symm (j₀.succAbove j) = Fin.cast hk.symm j₀ then r₁ j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun heq =>
            j₀.succAbove_ne j (Fin.cast_injective hk.symm heq)
        rw [h0, add_zero]
      rw [h_split]
      ring
    · dsimp only [r]
      rw [if_pos rfl]
      have h0 : ∑ j : Fin k',
          (if Fin.cast hk.symm (j₀.succAbove j) = Fin.cast hk.symm j₀ then r₁ j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg fun heq =>
          j₀.succAbove_ne j (Fin.cast_injective hk.symm heq)
      rw [h0, add_zero]
  · rintro ⟨r, hr_nn, hxr, hrt⟩
    let r' : Fin k' → ℝ := fun j => r (Fin.cast hk.symm (j₀.succAbove j))
    refine ⟨r', fun j => hr_nn _, fun i => ?_⟩
    have h_bij : ∑ j : Fin k', r' j *
          (C.ray (Fin.cast hk.symm (j₀.succAbove j)) i : ℝ) =
        ∑ l ∈ Finset.univ.erase (Fin.cast hk.symm j₀), r l * (C.ray l i : ℝ) := by
      refine Finset.sum_bij (fun j _ => Fin.cast hk.symm (j₀.succAbove j)) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr
          ⟨fun heq => j₀.succAbove_ne j (Fin.cast_injective hk.symm heq), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ heq
        exact j₀.succAbove_right_injective (Fin.cast_injective hk.symm heq)
      · intro l hl
        have hl_ne : Fin.cast hk l ≠ j₀ := fun heq =>
          (Finset.mem_erase.mp hl).1 (Fin.cast_injective hk (by simpa using heq))
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hl_ne
        exact ⟨j, Finset.mem_univ j, Fin.cast_injective hk (by simpa using hj)⟩
      · intro _ _; rfl
    have hsum_er := Finset.add_sum_erase Finset.univ
      (fun l => r l * (C.ray l i : ℝ)) (Finset.mem_univ (Fin.cast hk.symm j₀))
    rw [hrt, ← h_bij] at hsum_er
    have h_res : (x i : ℝ) = (C.apex i + t * (C.ray (Fin.cast hk.symm j₀) i : ℝ)) +
        ∑ j : Fin k', r' j * (C.ray (Fin.cast hk.symm (j₀.succAbove j)) i : ℝ) := by
      rw [hxr i, ← hsum_er]; ring
    dsimp only [SimpCone.removeRay]
    convert h_res
    congr 1

private lemma SimpCone.replaceRay_pts {n : ℕ} (C : SimpCone n) (p q : Fin C.k) (hpq : p ≠ q)
    (α β : ℕ) (hα : 0 < α) (_hβ : 0 < β) {ε : ℝ} (hε : 0 ≤ ε) :
    (C.replaceRay p q hpq α β hα (fun i => C.apex i + ε * (C.ray p i : ℝ))).pts =
      {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
        (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
        ε ≤ r p - ((β : ℝ) / (α : ℝ)) * r q} := by
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hβ_nn : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  ext x
  simp only [SimpCone.pts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r', hr'_nn, hxr'⟩
    let r₁ : Fin C.k → ℝ := r'
    have hr₁_nn : ∀ l : Fin C.k, 0 ≤ r₁ l := fun l => hr'_nn l
    have hxr₁ : ∀ i : Fin n, (x i : ℝ) = (C.apex i + ε * (C.ray p i : ℝ)) +
        ∑ l : Fin C.k, r₁ l *
          ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) := by
      intro i
      have hfun : ∀ l : Fin C.k,
          (((if l = q then fun i => β * C.ray p i + α * C.ray q i else C.ray l) i : ℕ) : ℝ) =
            ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) :=
        fun l => by split_ifs <;> rfl
      have h := hxr' i
      dsimp only [SimpCone.replaceRay] at h
      refine h.trans ?_
      congr 1
      refine Finset.sum_congr (by congr 1) fun l _ => ?_
      change r₁ l * _ = r₁ l * _
      rw [hfun l]
    let r : Fin C.k → ℝ := fun l =>
      if l = p then r₁ p + ε + (β : ℝ) * r₁ q
      else if l = q then (α : ℝ) * r₁ q
      else r₁ l
    refine ⟨r, fun l => ?_, fun i => ?_, ?_⟩
    · dsimp only [r]; split_ifs
      · positivity [hr₁_nn p, hr₁_nn q]
      · positivity [hr₁_nn q]
      · exact hr₁_nn l
    · rw [hxr₁ i]
      have h1 : ∑ l : Fin C.k, r₁ l *
            ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) =
          r₁ p * (C.ray p i : ℝ) +
            r₁ q * ((β : ℝ) * (C.ray p i : ℝ) + (α : ℝ) * (C.ray q i : ℝ)) +
            ∑ l ∈ (Finset.univ.erase q).erase p, r₁ l * (C.ray l i : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
        simp only [↓reduceIte, hpq, Nat.cast_add, Nat.cast_mul]
        have h_er : ∑ l ∈ (Finset.univ.erase q).erase p, r₁ l *
              ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) =
            ∑ l ∈ (Finset.univ.erase q).erase p, r₁ l * (C.ray l i : ℝ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlq : l ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [hlq]
        rw [h_er]
        ring
      have h2 : ∑ l : Fin C.k, r l * (C.ray l i : ℝ) =
          (r₁ p + ε + (β : ℝ) * r₁ q) * (C.ray p i : ℝ) +
            ((α : ℝ) * r₁ q) * (C.ray q i : ℝ) +
            ∑ l ∈ (Finset.univ.erase q).erase p, r₁ l * (C.ray l i : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
        have hrp : r p = r₁ p + ε + (β : ℝ) * r₁ q := by simp [r]
        have hrq : r q = (α : ℝ) * r₁ q := by simp [r, hpq.symm]
        have h_er : ∑ l ∈ (Finset.univ.erase q).erase p, r l * (C.ray l i : ℝ) =
            ∑ l ∈ (Finset.univ.erase q).erase p, r₁ l * (C.ray l i : ℝ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlp : l ≠ p := (Finset.mem_erase.mp hl).1
          have hlq : l ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [r, hlp, hlq]
        rw [hrp, hrq, h_er]
        ring
      rw [h1, h2]
      ring
    · have hrp : r p = r₁ p + ε + (β : ℝ) * r₁ q := by simp [r]
      have hrq : r q = (α : ℝ) * r₁ q := by simp [r, hpq.symm]
      rw [hrp, hrq]
      have hdiv : ((β : ℝ) / (α : ℝ)) * ((α : ℝ) * r₁ q) = (β : ℝ) * r₁ q := by
        field_simp
      rw [hdiv]
      linarith [hr₁_nn p]
  · rintro ⟨r, hr_nn, hxr, hr_ineq⟩
    let r' : Fin C.k → ℝ := fun l =>
      if l = p then r p - ((β : ℝ) / (α : ℝ)) * r q - ε
      else if l = q then r q / (α : ℝ)
      else r l
    refine ⟨r', fun l => ?_, fun i => ?_⟩
    · dsimp only [r']; split_ifs
      · linarith
      · exact div_nonneg (hr_nn q) hα_pos.le
      · exact hr_nn l
    · have h1 : ∑ l : Fin C.k, r' l *
            ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) =
          (r p - ((β : ℝ) / (α : ℝ)) * r q - ε) * (C.ray p i : ℝ) +
            (r q / (α : ℝ)) * ((β : ℝ) * (C.ray p i : ℝ) + (α : ℝ) * (C.ray q i : ℝ)) +
            ∑ l ∈ (Finset.univ.erase q).erase p, r l * (C.ray l i : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
        simp only [↓reduceIte, hpq, Nat.cast_add, Nat.cast_mul]
        have hr'p : r' p = r p - ((β : ℝ) / (α : ℝ)) * r q - ε := by simp [r']
        have hr'q : r' q = r q / (α : ℝ) := by simp [r', hpq.symm]
        have h_er : ∑ l ∈ (Finset.univ.erase q).erase p, r' l *
              ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) =
            ∑ l ∈ (Finset.univ.erase q).erase p, r l * (C.ray l i : ℝ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlp : l ≠ p := (Finset.mem_erase.mp hl).1
          have hlq : l ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [r', hlp, hlq]
        rw [hr'p, hr'q, h_er]
        ring
      have h2 : ∑ l : Fin C.k, r l * (C.ray l i : ℝ) =
          r p * (C.ray p i : ℝ) + r q * (C.ray q i : ℝ) +
            ∑ l ∈ (Finset.univ.erase q).erase p, r l * (C.ray l i : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
        ring
      have hfun : ∀ l : Fin C.k,
          (((if l = q then fun i => β * C.ray p i + α * C.ray q i else C.ray l) i : ℕ) : ℝ) =
            ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) :=
        fun l => by split_ifs <;> rfl
      have h_res : (x i : ℝ) = (C.apex i + ε * (C.ray p i : ℝ)) +
          ∑ l : Fin C.k, r' l *
            ((if l = q then β * C.ray p i + α * C.ray q i else C.ray l i : ℕ) : ℝ) := by
        rw [hxr i, h1, h2]
        field_simp
        ring
      dsimp only [SimpCone.replaceRay]
      refine h_res.trans ?_
      congr 1
      refine Finset.sum_congr (by congr 1) fun l _ => ?_
      rw [← hfun l]

private lemma SimpCone.mergeTwoRays_pts {n k' : ℕ} (C : SimpCone n) (hk : C.k = k' + 1)
    (p q : Fin (k' + 1)) (hpq : p ≠ q) (α β : ℕ) (hα : 0 < α) (_hβ : 0 < β) :
    (C.mergeTwoRays hk p q hpq α β hα).pts =
      {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
        (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
        (α : ℝ) * r (Fin.cast hk.symm p) = (β : ℝ) * r (Fin.cast hk.symm q)} := by
  classical
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hβ_nn : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  obtain ⟨jp, hjp⟩ : ∃ jp : Fin k', q.succAbove jp = p := Fin.exists_succAbove_eq hpq
  let p' : Fin C.k := Fin.cast hk.symm p
  let q' : Fin C.k := Fin.cast hk.symm q
  have hpq' : p' ≠ q' := fun h => hpq (Fin.cast_injective hk.symm h)
  ext x
  simp only [SimpCone.pts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r', hr'_nn, hxr'⟩
    let r₁ : Fin k' → ℝ := r'
    have hr₁_nn : ∀ j : Fin k', 0 ≤ r₁ j := fun j => hr'_nn j
    have hfun : ∀ (i : Fin n) (j : Fin k'),
        (((if q.succAbove j = p then fun i => β * C.ray (Fin.cast hk.symm p) i +
              α * C.ray (Fin.cast hk.symm q) i
            else C.ray (Fin.cast hk.symm (q.succAbove j))) i : ℕ) : ℝ) =
          ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
            else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) :=
      fun i j => by split_ifs <;> rfl
    have hxr₁ : ∀ i : Fin n, (x i : ℝ) = C.apex i +
        ∑ j : Fin k', r₁ j *
          ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
            else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) := by
      intro i
      have h := hxr' i
      dsimp only [SimpCone.mergeTwoRays] at h
      convert h using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      change r₁ j * _ = r₁ j * _
      rw [hfun i j]
    let r : Fin C.k → ℝ := fun l =>
      let l₀ := Fin.cast hk l
      if l₀ = p then (β : ℝ) * r₁ jp
      else if l₀ = q then (α : ℝ) * r₁ jp
      else ∑ j : Fin k', if q.succAbove j = l₀ then r₁ j else 0
    refine ⟨r, fun l => ?_, fun i => ?_, ?_⟩
    · dsimp only [r]; split_ifs
      · exact mul_nonneg hβ_nn (hr₁_nn jp)
      · exact mul_nonneg hα_pos.le (hr₁_nn jp)
      · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hr₁_nn j; exact le_rfl]
    · rw [hxr₁ i]
      have h_rhs : ∑ j : Fin k', r₁ j *
            ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
              else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) =
          r₁ jp * ((β : ℝ) * (C.ray p' i : ℝ) + (α : ℝ) * (C.ray q' i : ℝ)) +
            ∑ j ∈ Finset.univ.erase jp,
              r₁ j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jp), hjp]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : q.succAbove j ≠ p := by
          rw [← hjp]
          exact q.succAbove_right_injective.ne (Finset.mem_erase.mp hj).1
        simp [hne]
      have h_bij : ∑ j ∈ Finset.univ.erase jp,
            r₁ j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) =
          ∑ l ∈ (Finset.univ.erase q').erase p', r l * (C.ray l i : ℝ) := by
        refine Finset.sum_bij (fun j _ => Fin.cast hk.symm (q.succAbove j)) ?_ ?_ ?_ ?_
        · intro j hj
          have h1' : Fin.cast hk.symm (q.succAbove j) ≠ q' :=
            fun heq => q.succAbove_ne j (Fin.cast_injective hk.symm heq)
          have h2' : Fin.cast hk.symm (q.succAbove j) ≠ p' := fun heq => by
            apply (Finset.mem_erase.mp hj).1
            apply q.succAbove_right_injective
            rw [hjp]
            exact Fin.cast_injective hk.symm heq
          exact Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_univ _⟩⟩
        · intro j₁ _ j₂ _ heq
          exact q.succAbove_right_injective (Fin.cast_injective hk.symm heq)
        · intro l hl
          have hlp : l ≠ p' := (Finset.mem_erase.mp hl).1
          have hlq : l ≠ q' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlq₀ : Fin.cast hk l ≠ q :=
            fun heq => hlq (Fin.cast_injective hk (by simpa [q'] using heq))
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hlq₀
          refine ⟨j, Finset.mem_erase.mpr ⟨fun heq => hlp ?_, Finset.mem_univ j⟩, ?_⟩
          · apply Fin.cast_injective hk
            simpa [p'] using (heq ▸ hj : q.succAbove jp = Fin.cast hk l).symm.trans hjp
          · exact Fin.cast_injective hk (by simpa using hj)
        · intro j hj
          have hcast_eq : Fin.cast hk (Fin.cast hk.symm (q.succAbove j)) = q.succAbove j :=
            Fin.ext rfl
          have h_p : q.succAbove j ≠ p := by
            rw [← hjp]; exact q.succAbove_right_injective.ne (Finset.mem_erase.mp hj).1
          have h_q : q.succAbove j ≠ q := q.succAbove_ne j
          have hr_val : r (Fin.cast hk.symm (q.succAbove j)) = r₁ j := by
            dsimp only [r]
            rw [hcast_eq, if_neg h_p, if_neg h_q]
            rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hb; simp [q.succAbove_right_injective.ne hb]
            · intro hmem; exact (hmem (Finset.mem_univ j)).elim
          rw [hr_val]
      have hrp : r p' = (β : ℝ) * r₁ jp := by
        have h : Fin.cast hk p' = p := Fin.ext rfl
        simp [r, h]
      have hrq : r q' = (α : ℝ) * r₁ jp := by
        have h : Fin.cast hk q' = q := Fin.ext rfl
        simp [r, h, hpq.symm]
      rw [h_rhs, h_bij, ← Finset.add_sum_erase _ _ (Finset.mem_univ q'),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq', Finset.mem_univ p'⟩),
        hrp, hrq]
      ring
    · have hp_cast : Fin.cast hk (Fin.cast hk.symm p) = p := Fin.ext rfl
      have hq_cast : Fin.cast hk (Fin.cast hk.symm q) = q := Fin.ext rfl
      dsimp only [r]
      rw [hp_cast, hq_cast, if_pos rfl, if_neg hpq.symm, if_pos rfl]
      ring
  · rintro ⟨r, hr_nn, hxr, hr_eq⟩
    let r' : Fin k' → ℝ := fun j =>
      if q.succAbove j = p then r q' / (α : ℝ) else r (Fin.cast hk.symm (q.succAbove j))
    refine ⟨r', fun j => ?_, fun i => ?_⟩
    · dsimp only [r']; split_ifs
      · exact div_nonneg (hr_nn q') hα_pos.le
      · exact hr_nn _
    · have hfun : ∀ j : Fin k',
          (((if q.succAbove j = p then fun i => β * C.ray (Fin.cast hk.symm p) i +
                α * C.ray (Fin.cast hk.symm q) i
              else C.ray (Fin.cast hk.symm (q.succAbove j))) i : ℕ) : ℝ) =
            ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
              else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) :=
        fun j => by split_ifs <;> rfl
      have h_bij : ∑ j ∈ Finset.univ.erase jp,
            r' j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) =
          ∑ l ∈ (Finset.univ.erase q').erase p', r l * (C.ray l i : ℝ) := by
        refine Finset.sum_bij (fun j _ => Fin.cast hk.symm (q.succAbove j)) ?_ ?_ ?_ ?_
        · intro j hj
          have h1' : Fin.cast hk.symm (q.succAbove j) ≠ q' :=
            fun heq => q.succAbove_ne j (Fin.cast_injective hk.symm heq)
          have h2' : Fin.cast hk.symm (q.succAbove j) ≠ p' := fun heq => by
            apply (Finset.mem_erase.mp hj).1
            apply q.succAbove_right_injective
            rw [hjp]
            exact Fin.cast_injective hk.symm heq
          exact Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_univ _⟩⟩
        · intro j₁ _ j₂ _ heq
          exact q.succAbove_right_injective (Fin.cast_injective hk.symm heq)
        · intro l hl
          have hlp : l ≠ p' := (Finset.mem_erase.mp hl).1
          have hlq : l ≠ q' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlq₀ : Fin.cast hk l ≠ q :=
            fun heq => hlq (Fin.cast_injective hk (by simpa [q'] using heq))
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hlq₀
          refine ⟨j, Finset.mem_erase.mpr ⟨fun heq => hlp ?_, Finset.mem_univ j⟩, ?_⟩
          · apply Fin.cast_injective hk
            simpa [p'] using (heq ▸ hj : q.succAbove jp = Fin.cast hk l).symm.trans hjp
          · exact Fin.cast_injective hk (by simpa using hj)
        · intro j hj
          have h_p : q.succAbove j ≠ p := by
            rw [← hjp]; exact q.succAbove_right_injective.ne (Finset.mem_erase.mp hj).1
          simp [r', h_p]
      have h_res : (x i : ℝ) = C.apex i + ∑ j : Fin k', r' j *
            ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
              else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) := by
        rw [hxr i, ← Finset.add_sum_erase _ _ (Finset.mem_univ jp), hjp]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul]
        have h_er' : ∑ j ∈ Finset.univ.erase jp,
              r' j * ((if q.succAbove j = p then β * C.ray p' i + α * C.ray q' i
                else C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℕ) : ℝ) =
            ∑ j ∈ Finset.univ.erase jp,
              r' j * (C.ray (Fin.cast hk.symm (q.succAbove j)) i : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h_p : q.succAbove j ≠ p := by
            rw [← hjp]; exact q.succAbove_right_injective.ne (Finset.mem_erase.mp hj).1
          simp [h_p]
        rw [h_er', h_bij, ← Finset.add_sum_erase _ _ (Finset.mem_univ q'),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq', Finset.mem_univ p'⟩)]
        have hr'jp : r' jp = r q' / (α : ℝ) := by simp [r', hjp]
        rw [hr'jp]
        have h_lin : r p' = (β : ℝ) * (r q' / (α : ℝ)) := by
          have h1 : (α : ℝ) * r p' = (β : ℝ) * r q' := hr_eq
          field_simp
          linarith
        have h_q_mul : (r q' / (α : ℝ)) *
              ((β : ℝ) * (C.ray p' i : ℝ) + (α : ℝ) * (C.ray q' i : ℝ)) =
            r p' * (C.ray p' i : ℝ) + r q' * (C.ray q' i : ℝ) := by
          rw [h_lin]
          field_simp
        rw [h_q_mul]
        ring
      dsimp only [SimpCone.mergeTwoRays]
      convert h_res using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hfun j]

private def DisjointPartition {n : ℕ} (L : List (SimpCone n)) (S : Set (Fin n → ℕ)) : Prop :=
  (∀ x : Fin n → ℕ, x ∈ S ↔ ∃ C ∈ L, x ∈ C.pts) ∧
  L.Pairwise (fun C₁ C₂ => Disjoint C₁.pts C₂.pts)

private lemma disjointPartition_nil {n : ℕ} : DisjointPartition ([] : List (SimpCone n)) ∅ :=
  ⟨fun _ => by simp, List.Pairwise.nil⟩

private lemma disjointPartition_singleton {n : ℕ} (C : SimpCone n) :
    DisjointPartition [C] C.pts :=
  ⟨fun x => by simp, List.pairwise_singleton _ _⟩

private lemma disjointPartition_append {n : ℕ} {L₁ L₂ : List (SimpCone n)} {S₁ S₂ : Set (Fin n → ℕ)}
    (h₁ : DisjointPartition L₁ S₁) (h₂ : DisjointPartition L₂ S₂) (hdisj : Disjoint S₁ S₂) :
    DisjointPartition (L₁ ++ L₂) (S₁ ∪ S₂) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Set.mem_union, List.mem_append, h₁.1 x, h₂.1 x]
    constructor
    · rintro (⟨C, hC, hx⟩ | ⟨C, hC, hx⟩) <;> exact ⟨C, by tauto, hx⟩
    · rintro ⟨C, hC | hC, hx⟩
      · exact Or.inl ⟨C, hC, hx⟩
      · exact Or.inr ⟨C, hC, hx⟩
  · rw [List.pairwise_append]
    refine ⟨h₁.2, h₂.2, fun C₁ hC₁ C₂ hC₂ => ?_⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact (Set.disjoint_left.mp hdisj) ((h₁.1 x).mpr ⟨C₁, hC₁, hx₁⟩) ((h₂.1 x).mpr ⟨C₂, hC₂, hx₂⟩)

private lemma disjointPartition_flatMap_list {n : ℕ} {α : Type*} (l : List α)
    (T : α → Set (Fin n → ℕ)) (f : α → List (SimpCone n))
    (hf : ∀ a ∈ l, DisjointPartition (f a) (T a))
    (hdisj : l.Pairwise (fun a₁ a₂ => Disjoint (T a₁) (T a₂))) :
    DisjointPartition (l.flatMap f) (⋃ a ∈ l, T a) := by
  induction l with
  | nil => simpa using disjointPartition_nil
  | cons a l ih =>
    simp only [List.flatMap_cons, List.mem_cons]
    have hdisj_cons := List.pairwise_cons.mp hdisj
    have hU_eq : (⋃ a_1, ⋃ (_ : a_1 = a ∨ a_1 ∈ l), T a_1) = T a ∪ ⋃ b ∈ l, T b := by
      ext x; simp
    change DisjointPartition (f a ++ l.flatMap f) (⋃ a_1, ⋃ (_ : a_1 = a ∨ a_1 ∈ l), T a_1)
    rw [hU_eq]
    refine disjointPartition_append (hf a List.mem_cons_self)
      (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) hdisj_cons.2) ?_
    rw [Set.disjoint_left]
    intro x hxa hxl
    simp only [Set.mem_iUnion, exists_prop] at hxl
    obtain ⟨b, hbl, hxb⟩ := hxl
    exact (Set.disjoint_left.mp (hdisj_cons.1 b hbl)) hxa hxb

private lemma disjointPartition_flatMap_cones {n : ℕ} (L : List (SimpCone n)) {S : Set (Fin n → ℕ)}
    (hL : DisjointPartition L S) (f : SimpCone n → List (SimpCone n))
    (hf : ∀ C ∈ L, DisjointPartition (f C) C.pts) :
    DisjointPartition (L.flatMap f) S := by
  have h1 := disjointPartition_flatMap_list L SimpCone.pts f hf hL.2
  have hS_eq : (⋃ C ∈ L, C.pts) = S := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    exact (hL.1 x).symm
  rwa [hS_eq] at h1

private def numNonzero {n : ℕ} (H : LinIneq n) (C : SimpCone n) : ℕ :=
  (Finset.univ.filter fun j : Fin C.k => rayVal H (C.ray j) ≠ 0).card

private lemma numNonzero_replaceRay_lt {n : ℕ} (H : LinIneq n) (C : SimpCone n)
    (p q : Fin C.k) (hpq : p ≠ q) (α β : ℕ) (hα : 0 < α)
    (h_zero : (β : ℤ) * rayVal H (C.ray p) + (α : ℤ) * rayVal H (C.ray q) = 0)
    (hq_nz : rayVal H (C.ray q) ≠ 0)
    (u : Fin n → ℝ) :
    numNonzero H (C.replaceRay p q hpq α β hα u) < numNonzero H C := by
  dsimp only [numNonzero]
  refine Finset.card_lt_card ?_
  have hsub : Finset.univ.filter (fun j : Fin C.k =>
        rayVal H ((C.replaceRay p q hpq α β hα u).ray j) ≠ 0) ⊆
      (Finset.univ.filter fun j : Fin C.k => rayVal H (C.ray j) ≠ 0).erase q := by
    intro j hj
    rw [Finset.mem_filter] at hj
    dsimp only [SimpCone.replaceRay] at hj
    by_cases hjq : j = q
    · subst hjq
      simp only [↓reduceIte] at hj
      have h0 : rayVal H (fun i => β * C.ray p i + α * C.ray j i) = 0 := by
        dsimp only [rayVal]
        push_cast
        have hsum : ∑ i : Fin n, H.1 i * ((β : ℤ) * (C.ray p i : ℤ) + (α : ℤ) * (C.ray j i : ℤ)) =
            (β : ℤ) * rayVal H (C.ray p) + (α : ℤ) * rayVal H (C.ray j) := by
          dsimp only [rayVal]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, h_zero]
      exact (hj.2 h0).elim
    · refine Finset.mem_erase.mpr ⟨hjq, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
      simpa [hjq] using hj.2
  have hq_mem : q ∈ Finset.univ.filter (fun j : Fin C.k => rayVal H (C.ray j) ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_nz⟩
  exact hsub.trans_ssubset (Finset.erase_ssubset hq_mem)

private lemma refine_cone_by_ineq {n : ℕ} (H : LinIneq n) (C : SimpCone n) :
    ∃ L : List (SimpCone n), DisjointPartition L C.pts ∧
      ∀ C' ∈ L, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
  classical
  induction h_dim : C.k using Nat.strong_induction_on generalizing C with
  | h k ih_dim =>
    induction h_nz : numNonzero H C using Nat.strong_induction_on generalizing C with
    | h nz ih_nz =>
      subst h_dim h_nz
      by_cases h_pos_ex : ∃ p : Fin C.k, 0 < rayVal H (C.ray p)
      · by_cases h_neg_ex : ∃ q : Fin C.k, rayVal H (C.ray q) < 0
        · -- Case 4: both a positive ray `p` and a negative ray `q`
          obtain ⟨p, hp⟩ := h_pos_ex
          obtain ⟨q, hq⟩ := h_neg_ex
          have hpq : p ≠ q := fun heq => by subst heq; omega
          let α : ℕ := (rayVal H (C.ray p)).toNat
          let β : ℕ := (-rayVal H (C.ray q)).toNat
          have hα_pos : 0 < α := by omega
          have hβ_pos : 0 < β := by omega
          have hα_eq : (α : ℤ) = rayVal H (C.ray p) := Int.toNat_of_nonneg hp.le
          have hβ_eq : (β : ℤ) = -rayVal H (C.ray q) := Int.toNat_of_nonneg (by omega)
          have h_rq_eq : rayVal H (C.ray q) = -(β : ℤ) := by omega
          have hCk_pos : 0 < C.k := Nat.pos_of_ne_zero fun h0 => by
            rw [h0] at p; exact Fin.elim0 p
          let k' : ℕ := C.k - 1
          have hk : C.k = k' + 1 := (Nat.sub_add_cancel hCk_pos).symm
          let p₀ : Fin (k' + 1) := Fin.cast hk p
          let q₀ : Fin (k' + 1) := Fin.cast hk q
          have hpq₀ : p₀ ≠ q₀ := fun h => hpq (Fin.cast_injective hk h)
          -- Subcone 0: `α * r p = β * r q`
          let C₀ := C.mergeTwoRays hk p₀ q₀ hpq₀ α β hα_pos
          have hk'_lt : C₀.k < C.k := by dsimp only [C₀, SimpCone.mergeTwoRays]; omega
          obtain ⟨L₀, hL₀_part, hL₀_sign⟩ := ih_dim C₀.k hk'_lt C₀ rfl
          have hC₀_pts : C₀.pts =
              {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
                (α : ℝ) * r p = (β : ℝ) * r q} := by
            have h1 := C.mergeTwoRays_pts hk p₀ q₀ hpq₀ α β hα_pos hβ_pos
            have hp0 : Fin.cast hk.symm p₀ = p := Fin.ext rfl
            have hq0 : Fin.cast hk.symm q₀ = q := Fin.ext rfl
            rw [hp0, hq0] at h1
            exact h1
          -- Subcone 1: `β * r q < α * r p`
          let S₁ : Set (Fin n → ℕ) :=
            {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
              (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
              (β : ℝ) * r q < (α : ℝ) * r p}
          have hL₁_exists : ∃ L₁ : List (SimpCone n), DisjointPartition L₁ S₁ ∧
              ∀ C' ∈ L₁, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
            by_cases hne₁ : ∃ (x : Fin n → ℕ) (r : Fin C.k → ℝ), (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
                (β : ℝ) * r q < (α : ℝ) * r p
            · obtain ⟨ε₁, hε₁_pos, hε₁⟩ := C.exists_min_pos_diff p q α β hα_pos hne₁
              let u₁ : Fin n → ℝ := fun i => C.apex i + ε₁ * (C.ray p i : ℝ)
              let C₁ := C.replaceRay p q hpq α β hα_pos u₁
              have hC₁_pts : C₁.pts = S₁ := by
                rw [C.replaceRay_pts p q hpq α β hα_pos hβ_pos hε₁_pos.le]
                ext x
                simp only [S₁, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨r, hr_nn, hxr, hdiff⟩
                  refine ⟨r, hr_nn, hxr, ?_⟩
                  have h1 : (β : ℝ) / (α : ℝ) * r q < r p := by linarith
                  have hα_pos_r : (0 : ℝ) < α := Nat.cast_pos.mpr hα_pos
                  calc (β : ℝ) * r q = (α : ℝ) * ((β : ℝ) / (α : ℝ) * r q) := by field_simp
                    _ < (α : ℝ) * r p := mul_lt_mul_of_pos_left h1 hα_pos_r
                · rintro ⟨r, hr_nn, hxr, hlt⟩
                  exact ⟨r, hr_nn, hxr, hε₁ x r hr_nn hxr hlt⟩
              have hC₁_dim : C₁.k = C.k := rfl
              have hC₁_nz : numNonzero H C₁ < numNonzero H C := by
                refine numNonzero_replaceRay_lt H C p q hpq α β hα_pos ?_ (by omega) u₁
                rw [← hα_eq, h_rq_eq]; ring
              obtain ⟨L₁, hL₁_part, hL₁_sign⟩ := ih_nz (numNonzero H C₁) hC₁_nz C₁ hC₁_dim rfl
              exact ⟨L₁, hC₁_pts ▸ hL₁_part, hL₁_sign⟩
            · refine ⟨[], ?_, fun _ h => by simp at h⟩
              have hS₁_empty : S₁ = ∅ := by
                ext x
                simp only [S₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                intro ⟨r, hr_nn, hxr, hlt⟩
                exact hne₁ ⟨x, r, hr_nn, hxr, hlt⟩
              rw [hS₁_empty]
              exact disjointPartition_nil
          -- Subcone 2: `α * r p < β * r q`
          let S₂ : Set (Fin n → ℕ) :=
            {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
              (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
              (α : ℝ) * r p < (β : ℝ) * r q}
          have hL₂_exists : ∃ L₂ : List (SimpCone n), DisjointPartition L₂ S₂ ∧
              ∀ C' ∈ L₂, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
            by_cases hne₂ : ∃ (x : Fin n → ℕ) (r : Fin C.k → ℝ), (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
                (α : ℝ) * r p < (β : ℝ) * r q
            · obtain ⟨ε₂, hε₂_pos, hε₂⟩ := C.exists_min_pos_diff q p β α hβ_pos hne₂
              let u₂ : Fin n → ℝ := fun i => C.apex i + ε₂ * (C.ray q i : ℝ)
              let C₂ := C.replaceRay q p hpq.symm β α hβ_pos u₂
              have hC₂_pts : C₂.pts = S₂ := by
                rw [C.replaceRay_pts q p hpq.symm β α hβ_pos hα_pos hε₂_pos.le]
                ext x
                simp only [S₂, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨r, hr_nn, hxr, hdiff⟩
                  refine ⟨r, hr_nn, hxr, ?_⟩
                  have h1 : (α : ℝ) / (β : ℝ) * r p < r q := by linarith
                  have hβ_pos_r : (0 : ℝ) < β := Nat.cast_pos.mpr hβ_pos
                  calc (α : ℝ) * r p = (β : ℝ) * ((α : ℝ) / (β : ℝ) * r p) := by field_simp
                    _ < (β : ℝ) * r q := mul_lt_mul_of_pos_left h1 hβ_pos_r
                · rintro ⟨r, hr_nn, hxr, hlt⟩
                  exact ⟨r, hr_nn, hxr, hε₂ x r hr_nn hxr hlt⟩
              have hC₂_dim : C₂.k = C.k := rfl
              have hC₂_nz : numNonzero H C₂ < numNonzero H C := by
                refine numNonzero_replaceRay_lt H C q p hpq.symm β α hβ_pos ?_ (by omega) u₂
                rw [← hα_eq, h_rq_eq]; ring
              obtain ⟨L₂, hL₂_part, hL₂_sign⟩ := ih_nz (numNonzero H C₂) hC₂_nz C₂ hC₂_dim rfl
              exact ⟨L₂, hC₂_pts ▸ hL₂_part, hL₂_sign⟩
            · refine ⟨[], ?_, fun _ h => by simp at h⟩
              have hS₂_empty : S₂ = ∅ := by
                ext x
                simp only [S₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                intro ⟨r, hr_nn, hxr, hlt⟩
                exact hne₂ ⟨x, r, hr_nn, hxr, hlt⟩
              rw [hS₂_empty]
              exact disjointPartition_nil
          obtain ⟨L₁, hL₁_part, hL₁_sign⟩ := hL₁_exists
          obtain ⟨L₂, hL₂_part, hL₂_sign⟩ := hL₂_exists
          have hdisj_01 : Disjoint C₀.pts S₁ := by
            rw [Set.disjoint_left, hC₀_pts]
            rintro x ⟨r₁, _, hxr₁, h_eq⟩ ⟨r₂, _, hxr₂, h_lt⟩
            obtain rfl := C.coeff_unique hxr₁ hxr₂
            linarith
          have hdisj_01_2 : Disjoint (C₀.pts ∪ S₁) S₂ := by
            rw [Set.disjoint_left]
            rintro x (hx₀ | hx₁) ⟨r₂, _, hxr₂, h_lt⟩
            · rw [hC₀_pts] at hx₀
              obtain ⟨r₁, _, hxr₁, h_eq⟩ := hx₀
              obtain rfl := C.coeff_unique hxr₁ hxr₂
              linarith
            · obtain ⟨r₁, _, hxr₁, h_gt⟩ := hx₁
              obtain rfl := C.coeff_unique hxr₁ hxr₂
              linarith
          have hU_eq : (C₀.pts ∪ S₁) ∪ S₂ = C.pts := by
            ext x
            rw [hC₀_pts]
            simp only [Set.mem_union, S₁, S₂, SimpCone.pts, Set.mem_ofPred_eq]
            constructor
            · rintro ((⟨r, hr_nn, hxr, _⟩ | ⟨r, hr_nn, hxr, _⟩) | ⟨r, hr_nn, hxr, _⟩) <;>
                exact ⟨r, hr_nn, hxr⟩
            · rintro ⟨r, hr_nn, hxr⟩
              rcases lt_trichotomy ((α : ℝ) * r p) ((β : ℝ) * r q) with hlt | heq | hgt
              · exact Or.inr ⟨r, hr_nn, hxr, hlt⟩
              · exact Or.inl (Or.inl ⟨r, hr_nn, hxr, heq⟩)
              · exact Or.inl (Or.inr ⟨r, hr_nn, hxr, hgt⟩)
          refine ⟨(L₀ ++ L₁) ++ L₂, ?_, fun C' hC' => ?_⟩
          · rw [← hU_eq]
            exact disjointPartition_append
              (disjointPartition_append hL₀_part hL₁_part hdisj_01) hL₂_part hdisj_01_2
          · simp only [List.mem_append] at hC'
            rcases hC' with (h | h) | h
            · exact hL₀_sign C' h
            · exact hL₁_sign C' h
            · exact hL₂_sign C' h
        · -- Case 2: `∃ p, 0 < rayVal H (C.ray p)`, and `∀ q, 0 ≤ rayVal H (C.ray q)`
          push Not at h_neg_ex
          obtain ⟨j₀, hj₀⟩ := h_pos_ex
          by_cases hapex : (H.2 : ℝ) ≤ apexVal H C
          · refine ⟨[C], disjointPartition_singleton C, fun C' hC' => ?_⟩
            rw [List.mem_singleton.mp hC']
            refine Or.inl fun x hx => ?_
            obtain ⟨r, hr_nn, hxr⟩ := hx
            rw [linIneq_holds_iff_real H C hxr]
            have hsum_nn : 0 ≤ ∑ j : Fin C.k, r j * (rayVal H (C.ray j) : ℝ) :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hr_nn j) (Int.cast_nonneg (h_neg_ex j))
            linarith
          · rw [not_le] at hapex
            let α : ℕ := (rayVal H (C.ray j₀)).toNat
            have hα_pos : 0 < α := by omega
            have hα_eq : (α : ℝ) = (rayVal H (C.ray j₀) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj₀.le
            let B : ℝ := ((H.2 : ℝ) - apexVal H C) / (α : ℝ)
            have hB_pos : 0 < B := div_pos (sub_pos.mpr hapex) (Nat.cast_pos.mpr hα_pos)
            let C_tail : SimpCone n :=
              { apex := fun i => C.apex i + B * (C.ray j₀ i : ℝ)
                k := C.k
                ray := C.ray
                indep := C.indep }
            have h_tail_pts : C_tail.pts =
                {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
                  (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧ B ≤ r j₀} :=
              C.shift_pts j₀ hB_pos.le
            have h_tail_holds : ∀ x ∈ C_tail.pts, H.holds x := by
              intro x hx
              rw [h_tail_pts] at hx
              obtain ⟨r, hr_nn, hxr, hB_le⟩ := hx
              rw [linIneq_holds_iff_real H C hxr]
              have h_single : (H.2 : ℝ) ≤ apexVal H C + r j₀ * (rayVal H (C.ray j₀) : ℝ) := by
                have hmul : B * (α : ℝ) ≤ r j₀ * (rayVal H (C.ray j₀) : ℝ) := by
                  rw [← hα_eq]
                  exact mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg α)
                have hBα : B * (α : ℝ) = (H.2 : ℝ) - apexVal H C := by
                  dsimp only [B]; field_simp
                linarith
              have h_er : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, r j * (rayVal H (C.ray j) : ℝ) :=
                Finset.sum_nonneg fun j _ =>
                  mul_nonneg (hr_nn j) (Int.cast_nonneg (h_neg_ex j))
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              linarith
            let S_lt : Set ℝ :=
              {t : ℝ | ∃ (x : Fin n → ℕ) (r : Fin C.k → ℝ), (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
                r j₀ = t ∧ t < B}
            have hS_fin : S_lt.Finite := C.finite_coeff_lt j₀ B
            let tList : List ℝ := hS_fin.toFinset.toList
            have htList_nodup : tList.Nodup := Finset.nodup_toList _
            have hCk_pos : 0 < C.k := Nat.pos_of_ne_zero fun h0 => by
              rw [h0] at j₀; exact Fin.elim0 j₀
            let k' : ℕ := C.k - 1
            have hk : C.k = k' + 1 := (Nat.sub_add_cancel hCk_pos).symm
            let j₀' : Fin (k' + 1) := Fin.cast hk j₀
            have hj₀'_cast : Fin.cast hk.symm j₀' = j₀ := Fin.ext rfl
            let T_slice : ℝ → Set (Fin n → ℕ) := fun t =>
              {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧ r j₀ = t}
            have h_slice_cone : ∀ t ∈ tList, ∃ L_t : List (SimpCone n),
                DisjointPartition L_t (T_slice t) ∧
                ∀ C' ∈ L_t, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
              intro t ht
              have ht_mem : t ∈ S_lt := hS_fin.mem_toFinset.mp (Finset.mem_toList.mp ht)
              obtain ⟨_, r₀, hr₀_nn, _, rfl, _⟩ := ht_mem
              let C_t := C.removeRay hk j₀'
                (fun i => C.apex i + r₀ j₀ * (C.ray j₀ i : ℝ))
              have hC_t_lt : C_t.k < C.k := by dsimp only [C_t, SimpCone.removeRay]; omega
              obtain ⟨L_t, hL_t_part, hL_t_sign⟩ := ih_dim C_t.k hC_t_lt C_t rfl
              have hC_t_pts : C_t.pts = T_slice (r₀ j₀) := by
                have heq := C.removeRay_pts hk j₀' (hr₀_nn j₀)
                rw [hj₀'_cast] at heq
                exact heq
              exact ⟨L_t, hC_t_pts ▸ hL_t_part, hL_t_sign⟩
            let Lf := fun t : ℝ =>
              if h : t ∈ tList then Classical.choose (h_slice_cone t h) else []
            have hLf : ∀ t ∈ tList, DisjointPartition (Lf t) (T_slice t) ∧
                ∀ C' ∈ Lf t, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
              intro t ht
              dsimp only [Lf]
              rw [dif_pos ht]
              exact Classical.choose_spec (h_slice_cone t ht)
            have hT_disj : tList.Pairwise (fun t₁ t₂ => Disjoint (T_slice t₁) (T_slice t₂)) := by
              refine htList_nodup.imp_of_mem fun {t₁ t₂} _ _ hne => ?_
              rw [Set.disjoint_left]
              rintro x ⟨r₁, _, hxr₁, rfl⟩ ⟨r₂, _, hxr₂, h_eq⟩
              obtain rfl := C.coeff_unique hxr₁ hxr₂
              exact hne h_eq
            have h_slices_part := disjointPartition_flatMap_list tList T_slice Lf
              (fun t ht => (hLf t ht).1) hT_disj
            have h_disj_tail : Disjoint C_tail.pts (⋃ t ∈ tList, T_slice t) := by
              rw [Set.disjoint_left, h_tail_pts]
              rintro x ⟨r₁, _, hxr₁, hB_le⟩ hxU
              simp only [Set.mem_iUnion, exists_prop] at hxU
              obtain ⟨t, ht, r₂, _, hxr₂, h_eq⟩ := hxU
              have ht_mem : t ∈ S_lt := hS_fin.mem_toFinset.mp (Finset.mem_toList.mp ht)
              obtain ⟨_, _, _, _, rfl, ht_lt⟩ := ht_mem
              obtain rfl := C.coeff_unique hxr₁ hxr₂
              linarith
            have h_cover : C_tail.pts ∪ (⋃ t ∈ tList, T_slice t) = C.pts := by
              ext x
              rw [h_tail_pts]
              simp only [Set.mem_union, Set.mem_iUnion, exists_prop,
                T_slice, SimpCone.pts, Set.mem_ofPred_eq]
              constructor
              · rintro (⟨r, hr_nn, hxr, _⟩ | ⟨t, _, r, hr_nn, hxr, _⟩) <;>
                  exact ⟨r, hr_nn, hxr⟩
              · rintro ⟨r, hr_nn, hxr⟩
                by_cases hB_le : B ≤ r j₀
                · exact Or.inl ⟨r, hr_nn, hxr, hB_le⟩
                · rw [not_le] at hB_le
                  refine Or.inr ⟨r j₀, ?_, r, hr_nn, hxr, rfl⟩
                  exact Finset.mem_toList.mpr (hS_fin.mem_toFinset.mpr ⟨x, r, hr_nn, hxr, rfl, hB_le⟩)
            refine ⟨[C_tail] ++ tList.flatMap Lf, ?_, fun C' hC' => ?_⟩
            · rw [← h_cover]
              exact disjointPartition_append (disjointPartition_singleton C_tail)
                h_slices_part h_disj_tail
            · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hC'
              rcases hC' with rfl | ⟨t, ht, hCt⟩
              · exact Or.inl h_tail_holds
              · exact (hLf t ht).2 C' hCt
      · -- Not positive on any ray
        push Not at h_pos_ex
        by_cases h_neg_ex : ∃ j₀ : Fin C.k, rayVal H (C.ray j₀) < 0
        · -- Case 3: `∀ j, rayVal H (C.ray j) ≤ 0` and `∃ j₀, rayVal H (C.ray j₀) < 0`
          obtain ⟨j₀, hj₀⟩ := h_neg_ex
          by_cases hapex : apexVal H C < (H.2 : ℝ)
          · refine ⟨[C], disjointPartition_singleton C, fun C' hC' => ?_⟩
            rw [List.mem_singleton.mp hC']
            refine Or.inr fun x hx => ?_
            obtain ⟨r, hr_nn, hxr⟩ := hx
            rw [linIneq_holds_iff_real H C hxr]
            have hsum_np : ∑ j : Fin C.k, r j * (rayVal H (C.ray j) : ℝ) ≤ 0 :=
              Finset.sum_nonpos fun j _ =>
                mul_nonpos_of_nonneg_of_nonpos (hr_nn j) (Int.cast_nonpos.mpr (h_pos_ex j))
            linarith
          · rw [not_lt] at hapex
            let β : ℕ := (-rayVal H (C.ray j₀)).toNat
            have hβ_pos : 0 < β := by omega
            have hβ_eq : (β : ℝ) = -(rayVal H (C.ray j₀) : ℝ) := by
              have := Int.toNat_of_nonneg (by omega : 0 ≤ -rayVal H (C.ray j₀))
              exact_mod_cast this
            let B : ℝ := (apexVal H C - ((H.2 : ℝ) - 1)) / (β : ℝ)
            have hB_pos : 0 < B := div_pos (by linarith) (Nat.cast_pos.mpr hβ_pos)
            let C_tail : SimpCone n :=
              { apex := fun i => C.apex i + B * (C.ray j₀ i : ℝ)
                k := C.k
                ray := C.ray
                indep := C.indep }
            have h_tail_pts : C_tail.pts =
                {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
                  (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧ B ≤ r j₀} :=
              C.shift_pts j₀ hB_pos.le
            have h_tail_fails : ∀ x ∈ C_tail.pts, ¬ H.holds x := by
              intro x hx
              rw [h_tail_pts] at hx
              obtain ⟨r, hr_nn, hxr, hB_le⟩ := hx
              rw [linIneq_holds_iff_real H C hxr]
              have h_single : apexVal H C + r j₀ * (rayVal H (C.ray j₀) : ℝ) ≤ (H.2 : ℝ) - 1 := by
                have hmul : B * (β : ℝ) ≤ r j₀ * (β : ℝ) :=
                  mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg β)
                have hBβ : B * (β : ℝ) = apexVal H C - ((H.2 : ℝ) - 1) := by
                  dsimp only [B]; field_simp
                have hrj : r j₀ * (rayVal H (C.ray j₀) : ℝ) = -(r j₀ * (β : ℝ)) := by
                  rw [show (rayVal H (C.ray j₀) : ℝ) = -(β : ℝ) by linarith]
                  ring
                linarith
              have h_er : ∑ j ∈ Finset.univ.erase j₀, r j * (rayVal H (C.ray j) : ℝ) ≤ 0 :=
                Finset.sum_nonpos fun j _ =>
                  mul_nonpos_of_nonneg_of_nonpos (hr_nn j) (Int.cast_nonpos.mpr (h_pos_ex j))
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              linarith
            let S_lt : Set ℝ :=
              {t : ℝ | ∃ (x : Fin n → ℕ) (r : Fin C.k → ℝ), (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
                r j₀ = t ∧ t < B}
            have hS_fin : S_lt.Finite := C.finite_coeff_lt j₀ B
            let tList : List ℝ := hS_fin.toFinset.toList
            have htList_nodup : tList.Nodup := Finset.nodup_toList _
            have hCk_pos : 0 < C.k := Nat.pos_of_ne_zero fun h0 => by
              rw [h0] at j₀; exact Fin.elim0 j₀
            let k' : ℕ := C.k - 1
            have hk : C.k = k' + 1 := (Nat.sub_add_cancel hCk_pos).symm
            let j₀' : Fin (k' + 1) := Fin.cast hk j₀
            have hj₀'_cast : Fin.cast hk.symm j₀' = j₀ := Fin.ext rfl
            let T_slice : ℝ → Set (Fin n → ℕ) := fun t =>
              {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
                (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧ r j₀ = t}
            have h_slice_cone : ∀ t ∈ tList, ∃ L_t : List (SimpCone n),
                DisjointPartition L_t (T_slice t) ∧
                ∀ C' ∈ L_t, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
              intro t ht
              have ht_mem : t ∈ S_lt := hS_fin.mem_toFinset.mp (Finset.mem_toList.mp ht)
              obtain ⟨_, r₀, hr₀_nn, _, rfl, _⟩ := ht_mem
              let C_t := C.removeRay hk j₀'
                (fun i => C.apex i + r₀ j₀ * (C.ray j₀ i : ℝ))
              have hC_t_lt : C_t.k < C.k := by dsimp only [C_t, SimpCone.removeRay]; omega
              obtain ⟨L_t, hL_t_part, hL_t_sign⟩ := ih_dim C_t.k hC_t_lt C_t rfl
              have hC_t_pts : C_t.pts = T_slice (r₀ j₀) := by
                have heq := C.removeRay_pts hk j₀' (hr₀_nn j₀)
                rw [hj₀'_cast] at heq
                exact heq
              exact ⟨L_t, hC_t_pts ▸ hL_t_part, hL_t_sign⟩
            let Lf := fun t : ℝ =>
              if h : t ∈ tList then Classical.choose (h_slice_cone t h) else []
            have hLf : ∀ t ∈ tList, DisjointPartition (Lf t) (T_slice t) ∧
                ∀ C' ∈ Lf t, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
              intro t ht
              dsimp only [Lf]
              rw [dif_pos ht]
              exact Classical.choose_spec (h_slice_cone t ht)
            have hT_disj : tList.Pairwise (fun t₁ t₂ => Disjoint (T_slice t₁) (T_slice t₂)) := by
              refine htList_nodup.imp_of_mem fun {t₁ t₂} _ _ hne => ?_
              rw [Set.disjoint_left]
              rintro x ⟨r₁, _, hxr₁, rfl⟩ ⟨r₂, _, hxr₂, h_eq⟩
              obtain rfl := C.coeff_unique hxr₁ hxr₂
              exact hne h_eq
            have h_slices_part := disjointPartition_flatMap_list tList T_slice Lf
              (fun t ht => (hLf t ht).1) hT_disj
            have h_disj_tail : Disjoint C_tail.pts (⋃ t ∈ tList, T_slice t) := by
              rw [Set.disjoint_left, h_tail_pts]
              rintro x ⟨r₁, _, hxr₁, hB_le⟩ hxU
              simp only [Set.mem_iUnion, exists_prop] at hxU
              obtain ⟨t, ht, r₂, _, hxr₂, h_eq⟩ := hxU
              have ht_mem : t ∈ S_lt := hS_fin.mem_toFinset.mp (Finset.mem_toList.mp ht)
              obtain ⟨_, _, _, _, rfl, ht_lt⟩ := ht_mem
              obtain rfl := C.coeff_unique hxr₁ hxr₂
              linarith
            have h_cover : C_tail.pts ∪ (⋃ t ∈ tList, T_slice t) = C.pts := by
              ext x
              rw [h_tail_pts]
              simp only [Set.mem_union, Set.mem_iUnion, exists_prop,
                T_slice, SimpCone.pts, Set.mem_ofPred_eq]
              constructor
              · rintro (⟨r, hr_nn, hxr, _⟩ | ⟨t, _, r, hr_nn, hxr, _⟩) <;>
                  exact ⟨r, hr_nn, hxr⟩
              · rintro ⟨r, hr_nn, hxr⟩
                by_cases hB_le : B ≤ r j₀
                · exact Or.inl ⟨r, hr_nn, hxr, hB_le⟩
                · rw [not_le] at hB_le
                  refine Or.inr ⟨r j₀, ?_, r, hr_nn, hxr, rfl⟩
                  exact Finset.mem_toList.mpr
                    (hS_fin.mem_toFinset.mpr ⟨x, r, hr_nn, hxr, rfl, hB_le⟩)
            refine ⟨[C_tail] ++ tList.flatMap Lf, ?_, fun C' hC' => ?_⟩
            · rw [← h_cover]
              exact disjointPartition_append (disjointPartition_singleton C_tail)
                h_slices_part h_disj_tail
            · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hC'
              rcases hC' with rfl | ⟨t, ht, hCt⟩
              · exact Or.inr h_tail_fails
              · exact (hLf t ht).2 C' hCt
        · -- Case 1: `∀ j, rayVal H (C.ray j) = 0`
          push Not at h_neg_ex
          have h_all0 : ∀ j : Fin C.k, rayVal H (C.ray j) = 0 := fun j =>
            le_antisymm (h_pos_ex j) (h_neg_ex j)
          refine ⟨[C], disjointPartition_singleton C, fun C' hC' => ?_⟩
          rw [List.mem_singleton.mp hC']
          by_cases hapex : (H.2 : ℝ) ≤ apexVal H C
          · refine Or.inl fun x hx => ?_
            obtain ⟨r, _, hxr⟩ := hx
            rw [linIneq_holds_iff_real H C hxr]
            simp only [h_all0, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
            exact hapex
          · refine Or.inr fun x hx => ?_
            obtain ⟨r, _, hxr⟩ := hx
            rw [linIneq_holds_iff_real H C hxr]
            simp only [h_all0, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
            exact hapex

private lemma refine_partition_by_finset {n : ℕ} (ℋ : Finset (LinIneq n)) :
    ∃ L : List (SimpCone n), DisjointPartition L Set.univ ∧
      ∀ C ∈ L, ∀ H ∈ ℋ, (∀ x ∈ C.pts, H.holds x) ∨ (∀ x ∈ C.pts, ¬ H.holds x) := by
  classical
  induction ℋ using Finset.induction_on with
  | empty =>
    refine ⟨[univCone n], ?_, fun _ _ H hH => by simp at hH⟩
    rw [← univCone_pts n]
    exact disjointPartition_singleton _
  | insert H ℋ' _ ih =>
    obtain ⟨L', hL'_part, hL'_sign⟩ := ih
    have h_step : ∀ C ∈ L', ∃ L_C : List (SimpCone n), DisjointPartition L_C C.pts ∧
        ∀ C' ∈ L_C, (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := fun C _ =>
      refine_cone_by_ineq H C
    choose! Lf hLf_part hLf_sign using h_step
    refine ⟨L'.flatMap Lf, disjointPartition_flatMap_cones L' hL'_part Lf hLf_part, ?_⟩
    intro C' hC' H' hH'
    rw [List.mem_flatMap] at hC'
    obtain ⟨C, hCL', hC'C⟩ := hC'
    rw [Finset.mem_insert] at hH'
    rcases hH' with rfl | hH'
    · exact hLf_sign C hCL' C' hC'C
    · have hsub : C'.pts ⊆ C.pts := fun x hx =>
        (hLf_part C hCL' |>.1 x).mpr ⟨C', hC'C, hx⟩
      rcases hL'_sign C hCL' H' hH' with h | h
      · exact Or.inl fun x hx => h x (hsub hx)
      · exact Or.inr fun x hx => h x (hsub hx)

private lemma SimpCone.removeRay_pts_shifted {n k' : ℕ} (C : SimpCone n) (hk : C.k = k' + 1)
    (j₀ : Fin (k' + 1)) (r_a : Fin (k' + 1) → ℝ) (hr_a : ∀ l, 0 ≤ r_a l)
    {t : ℝ} (ht : 0 ≤ t) :
    (C.removeRay hk j₀ (fun i =>
        C.apex i + t * (C.ray (Fin.cast hk.symm j₀) i : ℝ) +
          ∑ l : Fin (k' + 1), if l < j₀ then
            r_a l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0)).pts =
      {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
        (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
        r (Fin.cast hk.symm j₀) = t ∧
        ∀ l : Fin (k' + 1), l < j₀ → r_a l ≤ r (Fin.cast hk.symm l)} := by
  classical
  let C_sh : SimpCone n :=
    { apex := fun i => C.apex i +
        ∑ l : Fin (k' + 1), if l < j₀ then r_a l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0
      k := C.k
      ray := C.ray
      indep := C.indep }
  have h1 := C_sh.removeRay_pts hk j₀ ht
  have hcone_eq : (C_sh.removeRay hk j₀
      (fun i => C_sh.apex i + t * (C_sh.ray (Fin.cast hk.symm j₀) i : ℝ))).pts =
      (C.removeRay hk j₀ (fun i =>
        C.apex i + t * (C.ray (Fin.cast hk.symm j₀) i : ℝ) +
          ∑ l : Fin (k' + 1), if l < j₀ then
            r_a l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0)).pts := by
    have hu : (fun i => C_sh.apex i + t * (C_sh.ray (Fin.cast hk.symm j₀) i : ℝ)) =
        (fun i => C.apex i + t * (C.ray (Fin.cast hk.symm j₀) i : ℝ) +
          ∑ l : Fin (k' + 1), if l < j₀ then
            r_a l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0) := by
      ext i; dsimp only [C_sh]; ring
    simp only [SimpCone.pts, SimpCone.removeRay, C_sh, hu]
    rfl
  rw [← hcone_eq, h1]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r', hr'_nn, hxr', hr't⟩
    let r : Fin C.k → ℝ := fun l =>
      r' l + if Fin.cast hk l < j₀ then r_a (Fin.cast hk l) else 0
    refine ⟨r, fun l => ?_, fun i => ?_, ?_, fun l hl => ?_⟩
    · dsimp only [r]; split_ifs
      · exact add_nonneg (hr'_nn l) (hr_a _)
      · linarith [hr'_nn l]
    · rw [hxr' i]
      dsimp only [C_sh, r]
      have h_bij : ∑ l : Fin (k' + 1),
            (if l < j₀ then r_a l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0) =
          ∑ l : Fin C.k,
            (if Fin.cast hk l < j₀ then r_a (Fin.cast hk l) * (C.ray l i : ℝ) else 0) := by
        refine Finset.sum_bij (fun l _ => Fin.cast hk.symm l)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.cast_injective hk.symm h)
          (fun l _ => ⟨Fin.cast hk l, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun l _ => by
            have hcast : Fin.cast hk (Fin.cast hk.symm l) = l := Fin.ext rfl
            rw [hcast])
      rw [h_bij, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    · have hcast : Fin.cast hk (Fin.cast hk.symm j₀) = j₀ := Fin.ext rfl
      simp [r, hcast, hr't]
    · have hcast : Fin.cast hk (Fin.cast hk.symm l) = l := Fin.ext rfl
      simp only [r, hcast, hl, ↓reduceIte]
      linarith [hr'_nn (Fin.cast hk.symm l)]
  · rintro ⟨r, hr_nn, hxr, hrt, hlt_ge⟩
    let r' : Fin C.k → ℝ := fun l =>
      r l - if Fin.cast hk l < j₀ then r_a (Fin.cast hk l) else 0
    refine ⟨r', fun l => ?_, fun i => ?_, ?_⟩
    · dsimp only [r']; split_ifs with hl
      · exact sub_nonneg.mpr (by simpa [Fin.ext rfl] using hlt_ge (Fin.cast hk l) hl)
      · linarith [hr_nn l]
    · rw [hxr i]
      dsimp only [C_sh, r']
      have h_bij : ∑ l : Fin (k' + 1),
            (if l < j₀ then r_a l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0) =
          ∑ l : Fin C.k,
            (if Fin.cast hk l < j₀ then r_a (Fin.cast hk l) * (C.ray l i : ℝ) else 0) := by
        refine Finset.sum_bij (fun l _ => Fin.cast hk.symm l)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.cast_injective hk.symm h)
          (fun l _ => ⟨Fin.cast hk l, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun l _ => by
            have hcast : Fin.cast hk (Fin.cast hk.symm l) = l := Fin.ext rfl
            rw [hcast])
      rw [h_bij, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    · have hcast : Fin.cast hk (Fin.cast hk.symm j₀) = j₀ := Fin.ext rfl
      simp [r', hcast, hrt]

private lemma snap_apex_to_nat {n : ℕ} (C : SimpCone n) :
    ∃ L : List (SimpCone n), DisjointPartition L C.pts ∧
      ∀ C' ∈ L, ∃ a : Fin n → ℕ, C'.apex = fun i => (a i : ℝ) := by
  classical
  induction h_dim : C.k using Nat.strong_induction_on generalizing C with
  | h k ih =>
    subst h_dim
    by_cases hne : C.pts.Nonempty
    · obtain ⟨a, r_a, hr_a_nn, hxa⟩ := hne
      let C_main : SimpCone n :=
        { apex := fun i => (a i : ℝ)
          k := C.k
          ray := C.ray
          indep := C.indep }
      have h_main_pts : C_main.pts =
          {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
            (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
            ∀ l, r_a l ≤ r l} := by
        ext x
        simp only [SimpCone.pts, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨r', hr'_nn, hxr'⟩
          refine ⟨fun l => r_a l + r' l, fun l => add_nonneg (hr_a_nn l) (hr'_nn l),
            fun i => ?_, fun l => le_add_of_nonneg_right (hr'_nn l)⟩
          rw [hxr' i]
          dsimp only [C_main]
          rw [hxa i, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
        · rintro ⟨r, _, hxr, hle⟩
          refine ⟨fun l => r l - r_a l, fun l => sub_nonneg.mpr (hle l), fun i => ?_⟩
          rw [hxr i]
          dsimp only [C_main]
          rw [hxa i, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
      rcases Nat.eq_zero_or_pos C.k with hk0 | hkpos
      · refine ⟨[C_main], ?_, fun C' hC' => ⟨a, by rw [List.mem_singleton.mp hC']⟩⟩
        have h_eq : C_main.pts = C.pts := by
          rw [h_main_pts]
          ext x
          simp only [SimpCone.pts, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨r, hr_nn, hxr, _⟩; exact ⟨r, hr_nn, hxr⟩
          · rintro ⟨r, hr_nn, hxr⟩
            refine ⟨r, hr_nn, hxr, fun l => ?_⟩
            exact (hk0 ▸ l).elim0
        rw [← h_eq]
        exact disjointPartition_singleton C_main
      · let k' : ℕ := C.k - 1
        have hk : C.k = k' + 1 := (Nat.sub_add_cancel hkpos).symm
        let r₀ : Fin (k' + 1) → ℝ := fun l => r_a (Fin.cast hk.symm l)
        have hr₀_nn : ∀ l, 0 ≤ r₀ l := fun l => hr_a_nn _
        let S_j : Fin (k' + 1) → Set ℝ := fun j =>
          {t : ℝ | ∃ (x : Fin n → ℕ) (r : Fin C.k → ℝ), (∀ l, 0 ≤ r l) ∧
            (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
            r (Fin.cast hk.symm j) = t ∧ t < r₀ j}
        have hS_fin : ∀ j : Fin (k' + 1), (S_j j).Finite := fun j =>
          C.finite_coeff_lt (Fin.cast hk.symm j) (r₀ j)
        let slicePairs : List (Fin (k' + 1) × ℝ) :=
          (List.finRange (k' + 1)).flatMap fun j =>
            ((hS_fin j).toFinset.toList).map fun t => (j, t)
        have h_pairs_nodup : slicePairs.Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun j _ => (Finset.nodup_toList _).map (fun _ _ h => (Prod.mk.injEq ..).mp h |>.2), ?_⟩
          have h_fin_nd : (List.finRange (k' + 1)).Nodup := List.nodup_finRange _
          refine h_fin_nd.imp_of_mem fun {j₁ j₂} _ _ hne => ?_
          intro ⟨j, t⟩ hj₁ hj₂
          simp only [List.mem_map] at hj₁ hj₂
          obtain ⟨t₁, _, ht₁⟩ := hj₁
          obtain ⟨t₂, _, ht₂⟩ := hj₂
          have hj_eq : j₁ = j₂ := congr_arg Prod.fst (ht₁.trans ht₂.symm)
          exact hne hj_eq
        let T_pair : (Fin (k' + 1) × ℝ) → Set (Fin n → ℕ) := fun p =>
          {x : Fin n → ℕ | ∃ r : Fin C.k → ℝ, (∀ l, 0 ≤ r l) ∧
            (∀ i, (x i : ℝ) = C.apex i + ∑ l, r l * (C.ray l i : ℝ)) ∧
            r (Fin.cast hk.symm p.1) = p.2 ∧
            ∀ l : Fin (k' + 1), l < p.1 → r₀ l ≤ r (Fin.cast hk.symm l)}
        have h_pair_cone : ∀ p ∈ slicePairs, ∃ L_p : List (SimpCone n),
            DisjointPartition L_p (T_pair p) ∧
            ∀ C' ∈ L_p, ∃ b : Fin n → ℕ, C'.apex = fun i => (b i : ℝ) := by
          rintro ⟨j, t⟩ hp
          simp only [slicePairs, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_map, Prod.mk.injEq] at hp
          obtain ⟨j', t', ht', rfl, rfl⟩ := hp
          have ht_mem : t' ∈ S_j j' := (hS_fin j').mem_toFinset.mp (Finset.mem_toList.mp ht')
          obtain ⟨_, r₁, hr₁_nn, _, rfl, _⟩ := ht_mem
          let C_p := C.removeRay hk j' (fun i =>
            C.apex i + r₁ (Fin.cast hk.symm j') * (C.ray (Fin.cast hk.symm j') i : ℝ) +
              ∑ l : Fin (k' + 1), if l < j' then
                r₀ l * (C.ray (Fin.cast hk.symm l) i : ℝ) else 0)
          have hC_p_lt : C_p.k < C.k := by dsimp only [C_p, SimpCone.removeRay]; omega
          obtain ⟨L_p, hL_p_part, hL_p_nat⟩ := ih C_p.k hC_p_lt C_p rfl
          have hC_p_pts : C_p.pts = T_pair (j', r₁ (Fin.cast hk.symm j')) :=
            C.removeRay_pts_shifted hk j' r₀ hr₀_nn (hr₁_nn _)
          exact ⟨L_p, hC_p_pts ▸ hL_p_part, hL_p_nat⟩
        let Lf := fun p : Fin (k' + 1) × ℝ =>
          if h : p ∈ slicePairs then Classical.choose (h_pair_cone p h) else []
        have hLf : ∀ p ∈ slicePairs, DisjointPartition (Lf p) (T_pair p) ∧
            ∀ C' ∈ Lf p, ∃ b : Fin n → ℕ, C'.apex = fun i => (b i : ℝ) := by
          intro p hp
          dsimp only [Lf]
          rw [dif_pos hp]
          exact Classical.choose_spec (h_pair_cone p hp)
        have h_pair_mem : ∀ p ∈ slicePairs, p.2 < r₀ p.1 := by
          rintro ⟨j, t⟩ hp
          simp only [slicePairs, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_map, Prod.mk.injEq] at hp
          obtain ⟨j', t', ht', rfl, rfl⟩ := hp
          have ht_mem : t' ∈ S_j j' := (hS_fin j').mem_toFinset.mp (Finset.mem_toList.mp ht')
          obtain ⟨_, _, _, _, rfl, hlt⟩ := ht_mem
          exact hlt
        have hT_disj : slicePairs.Pairwise (fun p₁ p₂ => Disjoint (T_pair p₁) (T_pair p₂)) := by
          refine h_pairs_nodup.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
          rw [Set.disjoint_left]
          rintro x ⟨r₁, _, hxr₁, hr₁_eq, hr₁_lt⟩ ⟨r₂, _, hxr₂, hr₂_eq, hr₂_lt⟩
          obtain rfl := C.coeff_unique hxr₁ hxr₂
          rcases lt_trichotomy p₁.1 p₂.1 with h12 | h12 | h12
          · have hge := hr₂_lt p₁.1 h12
            have hlt := h_pair_mem p₁ hp₁
            linarith
          · have heq2 : p₁.2 = p₂.2 := by
              rw [← hr₁_eq, ← hr₂_eq, h12]
            exact hne (Prod.ext h12 heq2)
          · have hge := hr₁_lt p₂.1 h12
            have hlt := h_pair_mem p₂ hp₂
            linarith
        have h_slices_part := disjointPartition_flatMap_list slicePairs T_pair Lf
          (fun p hp => (hLf p hp).1) hT_disj
        have h_disj_main : Disjoint C_main.pts (⋃ p ∈ slicePairs, T_pair p) := by
          rw [Set.disjoint_left, h_main_pts]
          rintro x ⟨r₁, _, hxr₁, hge⟩ hxU
          simp only [Set.mem_iUnion, exists_prop] at hxU
          obtain ⟨p, hp, r₂, _, hxr₂, h_eq, _⟩ := hxU
          obtain rfl := C.coeff_unique hxr₁ hxr₂
          have hge_p := hge (Fin.cast hk.symm p.1)
          have hlt_p := h_pair_mem p hp
          dsimp only [r₀] at hlt_p
          linarith
        have h_cover : C_main.pts ∪ (⋃ p ∈ slicePairs, T_pair p) = C.pts := by
          ext x
          rw [h_main_pts]
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop,
            T_pair, SimpCone.pts, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨r, hr_nn, hxr, _⟩ | ⟨p, _, r, hr_nn, hxr, _⟩) <;> exact ⟨r, hr_nn, hxr⟩
          · rintro ⟨r, hr_nn, hxr⟩
            by_cases h_all : ∀ l, r_a l ≤ r l
            · exact Or.inl ⟨r, hr_nn, hxr, h_all⟩
            · push Not at h_all
              let bad : Finset (Fin (k' + 1)) :=
                Finset.univ.filter fun j => r (Fin.cast hk.symm j) < r₀ j
              have hbad_ne : bad.Nonempty := by
                obtain ⟨l, hl⟩ := h_all
                refine ⟨Fin.cast hk l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                have hcast : Fin.cast hk.symm (Fin.cast hk l) = l := Fin.ext rfl
                simpa [r₀, hcast] using hl
              let j := bad.min' hbad_ne
              have hj_lt : r (Fin.cast hk.symm j) < r₀ j :=
                (Finset.mem_filter.mp (bad.min'_mem hbad_ne)).2
              have hj_least : ∀ l : Fin (k' + 1), l < j → r₀ l ≤ r (Fin.cast hk.symm l) := by
                intro l hl
                by_contra hcon
                rw [not_le] at hcon
                have hl_mem : l ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩
                exact not_lt_of_ge (bad.min'_le l hl_mem) hl
              refine Or.inr ⟨(j, r (Fin.cast hk.symm j)), ?_, r, hr_nn, hxr, rfl, hj_least⟩
              simp only [slicePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
              refine ⟨j, r (Fin.cast hk.symm j), ?_, rfl⟩
              exact Finset.mem_toList.mpr
                ((hS_fin j).mem_toFinset.mpr ⟨x, r, hr_nn, hxr, rfl, hj_lt⟩)
        refine ⟨[C_main] ++ slicePairs.flatMap Lf, ?_, fun C' hC' => ?_⟩
        · rw [← h_cover]
          exact disjointPartition_append (disjointPartition_singleton C_main)
            h_slices_part h_disj_main
        · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hC'
          rcases hC' with rfl | ⟨p, hp, hCp⟩
          · exact ⟨a, rfl⟩
          · exact (hLf p hp).2 C' hCp
    · have h_empty : C.pts = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [h_empty]
      exact ⟨[], disjointPartition_nil, fun _ h => by simp at h⟩

end HyperplaneRefinement

section ConeDecomposition

private def baseConePiece {n : ℕ} (M : ℕ) (C : SimpCone n) (a : Fin n → ℕ) : ConePiece n where
  apex := a
  numRays := C.k
  numRays_le := C.k_le.trans (Nat.le_succ n)
  ray := fun j i => M * C.ray j i
  pattern := ∅

private lemma baseConePiece_region_iff {n : ℕ} (M : ℕ) (C : SimpCone n) (a : Fin n → ℕ)
    (S : Set ℝ) (x : Fin n → ℕ) :
    x ∈ (baseConePiece M C a).region S ↔
      ∃ r : Fin C.k → ℝ, (∀ j, r j ∈ S) ∧
        ∀ i, (x i : ℝ) = (a i : ℝ) + ∑ j : Fin C.k, r j * ((M : ℝ) * (C.ray j i : ℝ)) := by
  simp only [ConePiece.region, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hxr⟩
    let r' : Fin C.k → ℝ := r
    refine ⟨r', hr, fun i => ?_⟩
    have h := hxr i
    dsimp only [baseConePiece] at h
    convert h using 2
    push_cast
    congr 1
  · rintro ⟨r, hr, hxr⟩
    refine ⟨r, hr, fun i => ?_⟩
    dsimp only [baseConePiece]
    convert hxr i using 2
    push_cast
    congr 1

private lemma baseConePiece_region_Ico_finite {n : ℕ} (M : ℕ) (C : SimpCone n) (a : Fin n → ℕ) :
    ((baseConePiece M C a).region (Set.Ico 0 1)).Finite := by
  have hsub : (baseConePiece M C a).region (Set.Ico 0 1) ⊆
      Set.pi Set.univ fun i : Fin n => Set.Iic (a i + ∑ j : Fin C.k, M * C.ray j i) := by
    intro x hx
    rw [baseConePiece_region_iff] at hx
    obtain ⟨r, hr, hxr⟩ := hx
    intro i _
    have h_real : (x i : ℝ) ≤ ((a i + ∑ j : Fin C.k, M * C.ray j i : ℕ) : ℝ) := by
      rw [hxr i]
      push_cast
      have hsum : ∑ j : Fin C.k, r j * ((M : ℝ) * (C.ray j i : ℝ)) ≤
          ∑ j : Fin C.k, (M : ℝ) * (C.ray j i : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hlt : r j ≤ 1 := (hr j).2.le
        have hnn : (0 : ℝ) ≤ (M : ℝ) * (C.ray j i : ℝ) := by positivity
        nlinarith
      linarith
    exact Nat.cast_le.mp h_real
  exact (Set.Finite.pi fun _ => Set.finite_le_nat _).subset hsub

private noncomputable def mkConePiece {n : ℕ} (M : ℕ) (X : Set (Fin n → ℕ))
    (C : SimpCone n) (a : Fin n → ℕ) : ConePiece n where
  apex := a
  numRays := C.k
  numRays_le := C.k_le.trans (Nat.le_succ n)
  ray := fun j i => M * C.ray j i
  pattern := ((baseConePiece_region_Ico_finite M C a).subset
    (Set.inter_subset_right : X ∩ (baseConePiece M C a).region (Set.Ico 0 1) ⊆ _)).toFinset

private lemma mkConePiece_region_iff {n : ℕ} (M : ℕ) (X : Set (Fin n → ℕ))
    (C : SimpCone n) (a : Fin n → ℕ) (S : Set ℝ) (x : Fin n → ℕ) :
    x ∈ (mkConePiece M X C a).region S ↔
      ∃ r : Fin C.k → ℝ, (∀ j, r j ∈ S) ∧
        ∀ i, (x i : ℝ) = (a i : ℝ) + ∑ j : Fin C.k, r j * ((M : ℝ) * (C.ray j i : ℝ)) := by
  simp only [ConePiece.region, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hxr⟩
    let r' : Fin C.k → ℝ := r
    refine ⟨r', hr, fun i => ?_⟩
    have h := hxr i
    dsimp only [mkConePiece] at h
    convert h using 2
    push_cast
    congr 1
  · rintro ⟨r, hr, hxr⟩
    refine ⟨r, hr, fun i => ?_⟩
    dsimp only [mkConePiece]
    convert hxr i using 2
    push_cast
    congr 1

private lemma mkConePiece_periodicSet_iff {n : ℕ} (M : ℕ) (X : Set (Fin n → ℕ))
    (C : SimpCone n) (a : Fin n → ℕ) (x : Fin n → ℕ) :
    x ∈ (mkConePiece M X C a).periodicSet ↔
      ∃ b ∈ (mkConePiece M X C a).pattern, ∃ k : Fin C.k → ℕ,
        ∀ i, x i = b i + ∑ j : Fin C.k, k j * (M * C.ray j i) := by
  simp only [ConePiece.periodicSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, k, hxk⟩
    let k' : Fin C.k → ℕ := k
    refine ⟨b, hb, k', fun i => ?_⟩
    have h := hxk i
    dsimp only [mkConePiece] at h
    convert h using 2
    congr 1
  · rintro ⟨b, hb, k, hxk⟩
    refine ⟨b, hb, k, fun i => ?_⟩
    dsimp only [mkConePiece]
    convert hxk i using 2
    congr 1

private lemma mkConePiece_region_Ici {n : ℕ} {M : ℕ} (hM : 0 < M) (X : Set (Fin n → ℕ))
    (C : SimpCone n) (a : Fin n → ℕ) (ha : C.apex = fun i => (a i : ℝ)) :
    (mkConePiece M X C a).region (Set.Ici 0) = C.pts := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  ext x
  rw [mkConePiece_region_iff]
  simp only [SimpCone.pts, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨r, hr_nn, hxr⟩
    let r' : Fin C.k → ℝ := fun j => (M : ℝ) * r j
    refine ⟨r', fun j => mul_nonneg hM_pos.le (hr_nn j), fun i => ?_⟩
    rw [hxr i, ha]
    dsimp only [r']
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · rintro ⟨r, hr_nn, hxr⟩
    let r' : Fin C.k → ℝ := fun j => r j / (M : ℝ)
    refine ⟨r', fun j => div_nonneg (hr_nn j) hM_pos.le, fun i => ?_⟩
    rw [hxr i, ha]
    dsimp only [r']
    congr 1
    refine Finset.sum_congr rfl fun j _ => by field_simp

private lemma mkConePiece_pattern_mem {n : ℕ} (M : ℕ) (X : Set (Fin n → ℕ))
    (C : SimpCone n) (a : Fin n → ℕ) :
    ∀ b ∈ (mkConePiece M X C a).pattern, b ∈ (mkConePiece M X C a).region (Set.Ico 0 1) := by
  intro b hb
  dsimp only [mkConePiece] at hb
  rw [Set.Finite.mem_toFinset] at hb
  rw [mkConePiece_region_iff]
  exact (baseConePiece_region_iff M C a (Set.Ico 0 1) b).mp hb.2

private lemma mkConePiece_periodic {n : ℕ} {M : ℕ} (hM : 0 < M) (X : Set (Fin n → ℕ))
    (C : SimpCone n) (a : Fin n → ℕ) (ha : C.apex = fun i => (a i : ℝ))
    (hmod : ∀ x ∈ C.pts, ∀ y ∈ C.pts, (∀ i : Fin n, x i % M = y i % M) → (x ∈ X ↔ y ∈ X)) :
    X ∩ (mkConePiece M X C a).region (Set.Ici 0) = (mkConePiece M X C a).periodicSet := by
  ext x
  rw [Set.mem_inter_iff, mkConePiece_periodicSet_iff]
  constructor
  · rintro ⟨hxX, hxR⟩
    have hxC : x ∈ C.pts := by rwa [← mkConePiece_region_Ici hM X C a ha]
    rw [mkConePiece_region_iff] at hxR
    obtain ⟨r, hr_nn, hxr⟩ := hxR
    let k : Fin C.k → ℕ := fun j => Nat.floor (r j)
    let f : Fin C.k → ℝ := fun j => r j - (k j : ℝ)
    have hf_Ico : ∀ j : Fin C.k, f j ∈ Set.Ico (0 : ℝ) 1 := fun j =>
      ⟨sub_nonneg.mpr (Nat.floor_le (hr_nn j)),
        sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (r j))⟩
    have hsum_le : ∀ i : Fin n, ∑ j : Fin C.k, k j * (M * C.ray j i) ≤ x i := by
      intro i
      refine (Nat.cast_le (α := ℝ)).mp ?_
      rw [hxr i]
      push_cast
      have h_le1 : ∑ j : Fin C.k, (k j : ℝ) * ((M : ℝ) * (C.ray j i : ℝ)) ≤
          ∑ j : Fin C.k, r j * ((M : ℝ) * (C.ray j i : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (hr_nn j)) (by positivity)
      have h_nonneg_a : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg (a i)
      linarith
    let b : Fin n → ℕ := fun i => x i - ∑ j : Fin C.k, k j * (M * C.ray j i)
    have hxb : ∀ i : Fin n, x i = b i + ∑ j : Fin C.k, k j * (M * C.ray j i) :=
      fun i => (Nat.sub_add_cancel (hsum_le i)).symm
    have hb_reg_base : b ∈ (baseConePiece M C a).region (Set.Ico 0 1) := by
      rw [baseConePiece_region_iff]
      refine ⟨f, hf_Ico, fun i => ?_⟩
      dsimp only [b, f]
      rw [Nat.cast_sub (hsum_le i), hxr i]
      push_cast
      have hsub : ∑ j : Fin C.k, (r j - (k j : ℝ)) * ((M : ℝ) * (C.ray j i : ℝ)) =
          ∑ j : Fin C.k, r j * ((M : ℝ) * (C.ray j i : ℝ)) -
            ∑ j : Fin C.k, (k j : ℝ) * ((M : ℝ) * (C.ray j i : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      ring
    have hbC : b ∈ C.pts := by
      rw [← mkConePiece_region_Ici hM X C a ha, mkConePiece_region_iff]
      rw [baseConePiece_region_iff] at hb_reg_base
      obtain ⟨r₀, hr₀, hbr₀⟩ := hb_reg_base
      exact ⟨r₀, fun j => (hr₀ j).1, hbr₀⟩
    have hb_mod : ∀ i : Fin n, b i % M = x i % M := by
      intro i
      rw [hxb i]
      have hmul : ∑ j : Fin C.k, k j * (M * C.ray j i) = M * ∑ j : Fin C.k, k j * C.ray j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    have hbX : b ∈ X := (hmod b hbC x hxC hb_mod).mpr hxX
    refine ⟨b, ?_, k, hxb⟩
    dsimp only [mkConePiece]
    rw [Set.Finite.mem_toFinset]
    exact ⟨hbX, hb_reg_base⟩
  · rintro ⟨b, hb_pat, k, hxb⟩
    dsimp only [mkConePiece] at hb_pat
    rw [Set.Finite.mem_toFinset] at hb_pat
    rcases hb_pat with ⟨hbX, hb_base⟩
    rw [baseConePiece_region_iff] at hb_base
    obtain ⟨r, hr_Ico, hbr⟩ := hb_base
    have hbC : b ∈ C.pts := by
      rw [← mkConePiece_region_Ici hM X C a ha, mkConePiece_region_iff]
      exact ⟨r, fun j => (hr_Ico j).1, hbr⟩
    have hxR : x ∈ (mkConePiece M X C a).region (Set.Ici 0) := by
      rw [mkConePiece_region_iff]
      let r' : Fin C.k → ℝ := fun j => r j + (k j : ℝ)
      refine ⟨r', fun j => add_nonneg (hr_Ico j).1 (Nat.cast_nonneg (k j)), fun i => ?_⟩
      have hcast : (x i : ℝ) = (b i : ℝ) + ∑ j : Fin C.k, (k j : ℝ) * ((M : ℝ) * (C.ray j i : ℝ)) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) (hxb i)
        push_cast at h
        exact h
      rw [hcast, hbr i]
      dsimp only [r']
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hxC : x ∈ C.pts := by rwa [← mkConePiece_region_Ici hM X C a ha]
    have hb_mod : ∀ i : Fin n, b i % M = x i % M := by
      intro i
      rw [hxb i]
      have hmul : ∑ j : Fin C.k, k j * (M * C.ray j i) = M * ∑ j : Fin C.k, k j * C.ray j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    exact ⟨(hmod b hbC x hxC hb_mod).mp hbX, hxR⟩

end ConeDecomposition

end Mo442142

theorem OMA.solution : type_of% @OMA.S_mo_442142.main := by
  intro n X
  constructor
  · intro hX
    obtain ⟨ℋ, M, hM, h_det⟩ := Mo442142.semilinear_hyperplanes_modulus hX
    obtain ⟨L₁, hL₁_part, hL₁_sign⟩ := Mo442142.refine_partition_by_finset ℋ
    let snapFn : Mo442142.SimpCone n → List (Mo442142.SimpCone n) :=
      fun C => Classical.choose (Mo442142.snap_apex_to_nat C)
    let L : List (Mo442142.SimpCone n) := L₁.flatMap snapFn
    have hL_part : Mo442142.DisjointPartition L Set.univ :=
      Mo442142.disjointPartition_flatMap_cones L₁ hL₁_part snapFn fun C _ =>
        (Classical.choose_spec (Mo442142.snap_apex_to_nat C)).1
    have hL_nat : ∀ C' ∈ L, ∃ a : Fin n → ℕ, C'.apex = fun i => (a i : ℝ) := by
      intro C' hC'
      rw [List.mem_flatMap] at hC'
      obtain ⟨C, _, hC'C⟩ := hC'
      exact (Classical.choose_spec (Mo442142.snap_apex_to_nat C)).2 C' hC'C
    have hL_sign : ∀ C' ∈ L, ∀ H ∈ ℋ,
        (∀ x ∈ C'.pts, H.holds x) ∨ (∀ x ∈ C'.pts, ¬ H.holds x) := by
      intro C' hC' H hH
      rw [List.mem_flatMap] at hC'
      obtain ⟨C, hC, hC'C⟩ := hC'
      have hsub : C'.pts ⊆ C.pts := fun x hx =>
        ((Classical.choose_spec (Mo442142.snap_apex_to_nat C)).1.1 x).mpr ⟨C', hC'C, hx⟩
      rcases hL₁_sign C hC H hH with h_pos | h_neg
      · exact Or.inl fun x hx => h_pos x (hsub hx)
      · exact Or.inr fun x hx => h_neg x (hsub hx)
    let P : Fin L.length → ConePiece n := fun idx =>
      Mo442142.mkConePiece M X (L.get idx)
        (Classical.choose (hL_nat (L.get idx) (List.mem_iff_get.mpr ⟨idx, rfl⟩)))
    have hP_reg : ∀ idx : Fin L.length, (P idx).region (Set.Ici 0) = (L.get idx).pts := by
      intro idx
      exact Mo442142.mkConePiece_region_Ici hM X (L.get idx)
        (Classical.choose (hL_nat (L.get idx) (List.mem_iff_get.mpr ⟨idx, rfl⟩)))
        (Classical.choose_spec (hL_nat (L.get idx) (List.mem_iff_get.mpr ⟨idx, rfl⟩)))
    refine ⟨L.length, P, ?_, ?_⟩
    · intro x
      obtain ⟨C, hC, hxC⟩ := (hL_part.1 x).mp (Set.mem_univ x)
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hC
      refine ⟨idx, ?_, ?_⟩
      · change x ∈ (P idx).region (Set.Ici 0)
        rw [hP_reg idx]
        exact hxC
      · intro idx' hx'
        change x ∈ (P idx').region (Set.Ici 0) at hx'
        rw [hP_reg idx'] at hx'
        by_contra hne
        have hpw := List.pairwise_iff_get.mp hL_part.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Set.disjoint_left.mp (hpw idx' idx hlt)) hx' hxC
        · exact (Set.disjoint_left.mp (hpw idx idx' hgt)) hxC hx'
    · intro idx
      refine ⟨?_, ?_⟩
      · exact Mo442142.mkConePiece_pattern_mem M X (L.get idx) _
      · refine Mo442142.mkConePiece_periodic hM X (L.get idx)
          (Classical.choose (hL_nat (L.get idx) (List.mem_iff_get.mpr ⟨idx, rfl⟩)))
          (Classical.choose_spec (hL_nat (L.get idx) (List.mem_iff_get.mpr ⟨idx, rfl⟩)))
          fun x hx y hy hxy_mod => ?_
        refine h_det x y (fun H hH => ?_) hxy_mod
        rcases hL_sign (L.get idx) (List.mem_iff_get.mpr ⟨idx, rfl⟩) H hH with h_pos | h_neg
        · exact iff_of_true (h_pos x hx) (h_pos y hy)
        · exact iff_of_false (h_neg x hx) (h_neg y hy)
  · rintro ⟨m, P, hpart, hper⟩
    exact Mo442142.semilinear_of_cone_partition m P hpart fun i => (hper i).2
