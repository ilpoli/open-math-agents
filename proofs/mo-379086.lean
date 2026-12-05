import OMAStatements.S_mo_379086

open Filter MeasureTheory ProbabilityTheory Finset
open OMA.S_mo_379086
open OMA.S_mo_379086.DieStopped
open OMA.S_mo_379086.DieExtinction
open OMA.S_mo_379086.DieStream
open OMA.S_mo_379086.DieDriftLaw
open OMA.S_mo_379086.DieAnswer
open OMA.S_mo_379086.DieFinite
open scoped ENNReal Topology BigOperators

namespace MO379086Proof

/-! ### Section 1: Product Measure Infrastructure on `law n` -/

lemma atom_isProbabilityMeasure {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (atom n) := by
  constructor
  simp only [atom, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)

lemma law_isProbabilityMeasure {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (law n) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (atom n) := fun _ => atom_isProbabilityMeasure hn
  unfold law
  infer_instance

/-- Shift of an infinite roll stream by `m` positions. -/
def shift {n : ℕ} (m : ℕ) (ω : ℕ → Fin n) : ℕ → Fin n := fun i => ω (m + i)

lemma measurable_initialWord {n : ℕ} (m : ℕ) : Measurable (initialWord (n := n) m) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  exact measurable_pi_apply i.val

lemma measurableSet_initialWord_eq {n : ℕ} (m : ℕ) (w : Word n m) :
    MeasurableSet {ω : ℕ → Fin n | initialWord m ω = w} :=
  (measurable_initialWord m) (MeasurableSet.singleton w)

lemma measurable_shift {n : ℕ} (m : ℕ) : Measurable (shift (n := n) m) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  exact measurable_pi_apply (m + i)

lemma atom_singleton {n : ℕ} (x : Fin n) : atom n {x} = (n : ℝ≥0∞)⁻¹ := by
  simp [atom]

/-- Key prefix-suffix factorization for `law n`: fixing the first `m` rolls to `w` and
requiring the shifted tail to lie in any measurable set `B` has measure `n⁻ᵐ * law n B`. -/
lemma law_prefix_and_shift {n : ℕ} (hn : 0 < n) (m : ℕ) (w : Word n m)
    {B : Set (ℕ → Fin n)} (hB : MeasurableSet B) :
    law n {ω | initialWord m ω = w ∧ shift m ω ∈ B} = ((n : ℝ≥0∞)⁻¹) ^ m * law n B := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (atom n) := fun _ => atom_isProbabilityMeasure hn
  -- Define the measure `ν B = n ^ m * law n {ω | initialWord m ω = w ∧ shift m ω ∈ B}`
  -- and show `ν = law n` via `Measure.eq_infinitePi`.
  let S : Set (ℕ → Fin n) := {ω | initialWord m ω = w}
  let ν : Measure (ℕ → Fin n) := ((n : ℝ≥0∞) ^ m) • ((law n).restrict S).map (shift m)
  have hν_apply : ∀ {E : Set (ℕ → Fin n)}, MeasurableSet E →
      ν E = ((n : ℝ≥0∞) ^ m) * law n {ω | initialWord m ω = w ∧ shift m ω ∈ E} := by
    intro E hE
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_shift m) hE,
      Measure.restrict_apply ((measurable_shift m) hE)]
    congr 2
    ext ω; simp [S, and_comm]
  have hν_eq : ν = law n := by
    refine @Measure.eq_infinitePi ℕ (fun _ => Fin n) _ (fun _ : ℕ => atom n)
      (fun _ => atom_isProbabilityMeasure hn) ν (fun s t ht => ?_)
    have hpi_meas : MeasurableSet ((s : Set ℕ).pi t) :=
      MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
    rw [hν_apply hpi_meas]
    let I : Finset ℕ := Finset.range m ∪ s.image (m + ·)
    let U : ℕ → Set (Fin n) := fun j =>
      if hj : j < m then {w ⟨j, hj⟩} else t (j - m)
    have hset : {ω : ℕ → Fin n | initialWord m ω = w ∧ shift m ω ∈ (s : Set ℕ).pi t} =
        (I : Set ℕ).pi U := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, I, Finset.mem_union,
        Finset.mem_range, Finset.mem_image, U]
      constructor
      · rintro ⟨hw, htail⟩ j (hjm | ⟨i, hi, rfl⟩)
        · rw [dif_pos hjm, Set.mem_singleton_iff]
          exact congrFun hw ⟨j, hjm⟩
        · have hnot : ¬ (m + i < m) := by omega
          rw [dif_neg hnot, Nat.add_sub_cancel_left]
          exact htail i hi
      · intro h
        refine ⟨?_, ?_⟩
        · funext ⟨j, hjm⟩
          have hj := h j (Or.inl hjm)
          rw [dif_pos hjm, Set.mem_singleton_iff] at hj
          exact hj
        · intro i hi
          have hj := h (m + i) (Or.inr ⟨i, hi, rfl⟩)
          have hnot : ¬ (m + i < m) := by omega
          rw [dif_neg hnot, Nat.add_sub_cancel_left] at hj
          exact hj
    rw [hset, law, @Measure.infinitePi_pi ℕ (fun _ => Fin n) _ (fun _ => atom n)
      (fun _ => atom_isProbabilityMeasure hn)]
    · have hdisj : Disjoint (Finset.range m) (s.image (m + ·)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rcases Finset.mem_image.1 hj2 with ⟨i, _, rfl⟩
        omega
      rw [Finset.prod_union hdisj]
      have h1 : ∏ j ∈ Finset.range m, atom n (U j) = ((n : ℝ≥0∞)⁻¹) ^ m := by
        have : ∀ j ∈ Finset.range m, atom n (U j) = (n : ℝ≥0∞)⁻¹ := fun j hj => by
          have hjm : j < m := Finset.mem_range.1 hj
          simp [U, hjm, atom_singleton]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
      have h2 : ∏ j ∈ s.image (m + ·), atom n (U j) = ∏ i ∈ s, atom n (t i) := by
        rw [Finset.prod_image (fun a _ b _ h => Nat.add_left_cancel h)]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hnot : ¬ (m + i < m) := by omega
        simp [U, hnot]
      rw [h1, h2, ← mul_assoc]
      have hpow : ((n : ℝ≥0∞) ^ m) * ((n : ℝ≥0∞)⁻¹) ^ m = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n),
          one_pow]
      rw [hpow, one_mul]
    · intro j _
      by_cases hjm : j < m
      · simp [U, hjm]
      · simp [U, hjm]
  have hB_eq : ν B = law n B := by rw [hν_eq]
  rw [hν_apply hB] at hB_eq
  calc
    law n {ω | initialWord m ω = w ∧ shift m ω ∈ B}
        = ((n : ℝ≥0∞)⁻¹) ^ m * (((n : ℝ≥0∞) ^ m) * law n {ω | initialWord m ω = w ∧ shift m ω ∈ B}) := by
          rw [← mul_assoc, ← mul_pow,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n),
            one_pow, one_mul]
    _ = ((n : ℝ≥0∞)⁻¹) ^ m * law n B := by rw [hB_eq]

lemma law_prefix_eq {n : ℕ} (hn : 0 < n) (m : ℕ) (w : Word n m) :
    law n {ω | initialWord m ω = w} = ((n : ℝ≥0∞)⁻¹) ^ m := by
  have := law_isProbabilityMeasure hn
  simpa [measure_univ] using law_prefix_and_shift hn m w MeasurableSet.univ

lemma law_map_shift {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (law n).map (shift m) = law n := by
  ext B hB
  rw [Measure.map_apply (measurable_shift m) hB]
  have hpart : (shift m) ⁻¹' B =
      ⋃ w : Word n m, {ω | initialWord m ω = w ∧ shift m ω ∈ B} := by
    ext ω; simp
  rw [hpart, measure_iUnion]
  · simp_rw [law_prefix_and_shift hn m _ hB, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n),
      one_pow, one_mul]
  · intro w₁ w₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
  · intro w
    exact (measurableSet_initialWord_eq m w).inter ((measurable_shift m) hB)

lemma measurePreserving_shift {n : ℕ} (hn : 0 < n) (m : ℕ) :
    MeasurePreserving (shift (n := n) m) (law n) (law n) :=
  ⟨measurable_shift m, law_map_shift hn m⟩

/-- Lebesgue integral on a fixed prefix cylinder `{ω | initialWord m ω = w}` shifts cleanly. -/
lemma setLIntegral_prefix_shift {n : ℕ} (hn : 0 < n) (m : ℕ) (w : Word n m)
    {g : (ℕ → Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | initialWord m ω = w}, g (shift m ω) ∂law n =
      ((n : ℝ≥0∞)⁻¹) ^ m * ∫⁻ ω, g ω ∂law n := by
  let S : Set (ℕ → Fin n) := {ω | initialWord m ω = w}
  have hmap : ((law n).restrict S).map (shift m) = (((n : ℝ≥0∞)⁻¹) ^ m) • law n := by
    ext B hB
    rw [Measure.map_apply (measurable_shift m) hB, Measure.restrict_apply ((measurable_shift m) hB),
      Measure.smul_apply, smul_eq_mul]
    have hset : shift m ⁻¹' B ∩ S = {ω | initialWord m ω = w ∧ shift m ω ∈ B} := by
      ext ω; simp [S, and_comm]
    rw [hset]
    exact law_prefix_and_shift hn m w hB
  rw [← lintegral_map hg (measurable_shift m), hmap, lintegral_smul_measure, smul_eq_mul]

/-- Lebesgue integral of a product `f (initialWord m ω) * g (shift m ω)` factors! -/
lemma lintegral_prefix_mul_shift {n : ℕ} (hn : 0 < n) (m : ℕ)
    (f : Word n m → ℝ≥0∞) {g : (ℕ → Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, f (initialWord m ω) * g (shift m ω) ∂law n =
      (∑ w : Word n m, ((n : ℝ≥0∞)⁻¹) ^ m * f w) * ∫⁻ ω, g ω ∂law n := by
  have huniv : (Set.univ : Set (ℕ → Fin n)) = ⋃ w : Word n m, {ω | initialWord m ω = w} := by
    ext ω; simp
  rw [← setLIntegral_univ, huniv, lintegral_iUnion]
  · simp_rw [tsum_fintype]
    have hterm : ∀ w : Word n m,
        ∫⁻ ω in {ω | initialWord m ω = w}, f (initialWord m ω) * g (shift m ω) ∂law n =
          ((n : ℝ≥0∞)⁻¹) ^ m * f w * ∫⁻ ω, g ω ∂law n := fun w => by
      have hcongr : Set.EqOn (fun ω => f (initialWord m ω) * g (shift m ω))
          (fun ω => f w * g (shift m ω)) {ω | initialWord m ω = w} := by
        intro ω hω; change initialWord m ω = w at hω; dsimp only; rw [hω]
      rw [setLIntegral_congr_fun (measurableSet_initialWord_eq m w) hcongr,
        lintegral_const_mul (f w) (show Measurable (fun ω => g (shift m ω)) from
          hg.comp (measurable_shift m)), setLIntegral_prefix_shift hn m w hg]
      ring
    simp_rw [hterm, Finset.sum_mul]
  · intro w; exact measurableSet_initialWord_eq m w
  · intro w₁ w₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)

/-- Bochner integral on a fixed prefix cylinder shifts cleanly. -/
lemma setIntegral_prefix_shift {n : ℕ} (hn : 0 < n) (m : ℕ) (w : Word n m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (ℕ → Fin n) → E} (hg : AEStronglyMeasurable g (law n)) :
    ∫ ω in {ω | initialWord m ω = w}, g (shift m ω) ∂law n =
      ((n : ℝ)⁻¹ ^ m) • ∫ ω, g ω ∂law n := by
  let S : Set (ℕ → Fin n) := {ω | initialWord m ω = w}
  have hmap : ((law n).restrict S).map (shift m) = (((n : ℝ≥0∞)⁻¹) ^ m) • law n := by
    ext B hB
    rw [Measure.map_apply (measurable_shift m) hB, Measure.restrict_apply ((measurable_shift m) hB),
      Measure.smul_apply, smul_eq_mul]
    have hset : shift m ⁻¹' B ∩ S = {ω | initialWord m ω = w ∧ shift m ω ∈ B} := by
      ext ω; simp [S, and_comm]
    rw [hset]
    exact law_prefix_and_shift hn m w hB
  have hg' : AEStronglyMeasurable g (((law n).restrict S).map (shift m)) := by
    rw [hmap]; exact hg.smul_measure _
  rw [← integral_map (measurable_shift m).aemeasurable hg', hmap, integral_smul_measure]
  have htoReal : (((n : ℝ≥0∞)⁻¹) ^ m).toReal = (n : ℝ)⁻¹ ^ m := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [htoReal]

/-- Bochner integral of a function depending only on the first `m` rolls is the uniform average. -/
lemma integral_initialWord {n : ℕ} (hn : 0 < n) (m : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Word n m → E) :
    ∫ ω, f (initialWord m ω) ∂law n = ((n : ℝ)⁻¹ ^ m) • ∑ w : Word n m, f w := by
  have := law_isProbabilityMeasure hn
  have huniv : (Set.univ : Set (ℕ → Fin n)) = ⋃ w ∈ (Finset.univ : Finset (Word n m)),
      {ω | initialWord m ω = w} := by
    ext ω; simp
  rw [← setIntegral_univ, huniv, integral_biUnion_finset]
  · have hterm : ∀ w : Word n m,
        ∫ ω in {ω | initialWord m ω = w}, f (initialWord m ω) ∂law n =
          ((n : ℝ)⁻¹ ^ m) • f w := fun w => by
      have hcongr : Set.EqOn (fun ω => f (initialWord m ω)) (fun _ => f w)
          {ω | initialWord m ω = w} := by
        intro ω hω; change initialWord m ω = w at hω; dsimp only; rw [hω]
      rw [setIntegral_congr_fun (measurableSet_initialWord_eq m w) hcongr,
        setIntegral_const, Measure.real, law_prefix_eq hn m w, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hterm, Finset.smul_sum]
  · intro w _; exact measurableSet_initialWord_eq m w
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  · intro w _
    have hcongr : Set.EqOn (fun ω => f (initialWord m ω)) (fun _ => f w)
        {ω | initialWord m ω = w} := by
      intro ω hω; change initialWord m ω = w at hω; dsimp only; rw [hω]
    exact (integrableOn_const (C := f w) (hs := measure_ne_top (law n) _)).congr_fun hcongr.symm
      (measurableSet_initialWord_eq m w)

/-- Bochner integral of `f (initialWord m ω) * g (shift m ω)` factors for real/complex values. -/
lemma integral_prefix_mul_shift {n : ℕ} (hn : 0 < n) (m : ℕ)
    {𝕜 : Type*} [RCLike 𝕜]
    (f : Word n m → 𝕜) {g : (ℕ → Fin n) → 𝕜} (hg_int : Integrable g (law n)) :
    ∫ ω, f (initialWord m ω) * g (shift m ω) ∂law n =
      (((n : ℝ)⁻¹ ^ m) • ∑ w : Word n m, f w) * ∫ ω, g ω ∂law n := by
  have := law_isProbabilityMeasure hn
  have huniv : (Set.univ : Set (ℕ → Fin n)) = ⋃ w ∈ (Finset.univ : Finset (Word n m)),
      {ω | initialWord m ω = w} := by
    ext ω; simp
  rw [← setIntegral_univ, huniv, integral_biUnion_finset]
  · have hterm : ∀ w : Word n m,
        ∫ ω in {ω | initialWord m ω = w}, f (initialWord m ω) * g (shift m ω) ∂law n =
          (((n : ℝ)⁻¹ ^ m) • f w) * ∫ ω, g ω ∂law n := fun w => by
      have hcongr : Set.EqOn (fun ω => f (initialWord m ω) * g (shift m ω))
          (fun ω => f w * g (shift m ω)) {ω | initialWord m ω = w} := by
        intro ω hω; change initialWord m ω = w at hω; dsimp only; rw [hω]
      rw [setIntegral_congr_fun (measurableSet_initialWord_eq m w) hcongr,
        integral_const_mul, setIntegral_prefix_shift hn m w hg_int.aestronglyMeasurable,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp_rw [hterm, ← Finset.sum_mul, Finset.smul_sum]
  · intro w _; exact measurableSet_initialWord_eq m w
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  · intro w _
    have hcongr : Set.EqOn (fun ω => f (initialWord m ω) * g (shift m ω))
        (fun ω => f w * g (shift m ω)) {ω | initialWord m ω = w} := by
      intro ω hω; change initialWord m ω = w at hω; dsimp only; rw [hω]
    have hg_shift : Integrable (fun ω => g (shift m ω)) (law n) :=
      (integrable_map_measure (by rw [law_map_shift hn m]; exact hg_int.aestronglyMeasurable)
        (measurable_shift m).aemeasurable).1 (by rwa [law_map_shift hn m])
    exact ((hg_shift.const_mul (f w)).integrableOn).congr_fun hcongr.symm
      (measurableSet_initialWord_eq m w)

lemma integral_eval_fin {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∫ ω, f (ω 0) ∂law n = (n : ℝ)⁻¹ * ∑ x : Fin n, f x := by
  have h := integral_initialWord hn 1 (fun w : Word n 1 => f (w 0))
  have hsum : ∑ w : Word n 1, f (w 0) = ∑ x : Fin n, f x := by
    refine Finset.sum_nbij (fun w => w 0) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro w₁ _ w₂ _ h12; funext i; fin_cases i; exact h12
    · intro x _; exact ⟨fun _ => x, Finset.mem_univ _, rfl⟩
  simpa [initialWord, hsum, smul_eq_mul] using h

/-! ### Section 2: Deterministic Walk Decomposition and Strong Markov Identities -/

lemma shift_zero {n : ℕ} (ω : ℕ → Fin n) : shift 0 ω = ω := by
  ext i; simp [shift]

lemma initialWord_tail {n : ℕ} (N : ℕ) (ω : ℕ → Fin n) :
    Fin.tail (initialWord (N + 1) ω) = initialWord N (shift 1 ω) := by
  funext i; simp [Fin.tail, initialWord, shift, Nat.add_comm]

lemma shift_add {n : ℕ} (m r : ℕ) (ω : ℕ → Fin n) :
    shift r (shift m ω) = shift (m + r) ω := by
  funext i; simp [shift, Nat.add_assoc]

lemma remaining_zero {n : ℕ} (k N : ℕ) (w : Word n N) : remaining k N 0 w = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [remaining, move, ih]

lemma pathPay_zero {n : ℕ} (k : ℕ) (g : ℕ → ℝ) (N : ℕ) (w : Word n N) :
    pathPay k g N 0 w = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [pathPay, alive, move, ih]

lemma remaining_add_time {n : ℕ} (k m r s : ℕ) (ω : ℕ → Fin n) :
    remaining k (m + r) s (initialWord (m + r) ω) =
      remaining k r (remaining k m s (initialWord m ω)) (initialWord r (shift m ω)) := by
  induction m generalizing s ω with
  | zero =>
    have h0 : ∀ a (_ : a = r), remaining k a s (initialWord a ω) =
        remaining k r s (initialWord r ω) := by rintro a rfl; rfl
    simpa only [remaining, shift_zero] using h0 (0 + r) (Nat.zero_add r)
  | succ m ih =>
    rw [Nat.succ_add, remaining, remaining]
    rw [initialWord_tail, initialWord_tail]
    have h := ih (s := move k s ((ω 0).val + 1)) (ω := shift 1 ω)
    simpa [shift_add, Nat.add_comm 1 m, initialWord] using h

lemma pay_add_time {n : ℕ} (k : ℕ) (g : ℕ → ℝ) (m r s : ℕ) (ω : ℕ → Fin n) :
    pay k g (m + r) s ω =
      pay k g m s ω + pay k g r (remaining k m s (initialWord m ω)) (shift m ω) := by
  induction m generalizing s ω with
  | zero =>
    have h0 : ∀ a (_ : a = r), pathPay k g a s (initialWord a ω) =
        pathPay k g r s (initialWord r ω) := by rintro a rfl; rfl
    simpa only [pay, pathPay, remaining, shift_zero, zero_add] using h0 (0 + r) (Nat.zero_add r)
  | succ m ih =>
    rw [pay, pay, Nat.succ_add, pathPay, pathPay, remaining, initialWord_tail, initialWord_tail]
    have h0 : initialWord (m + r + 1) ω 0 = ω 0 := rfl
    have h0' : initialWord (m + 1) ω 0 = ω 0 := rfl
    rw [h0, h0']
    have h := ih (s := move k s ((ω 0).val + 1)) (ω := shift 1 ω)
    simp only [pay, shift_add, Nat.add_comm 1 m] at h ⊢
    rw [h]; ring

lemma pay_eq_sum {n : ℕ} (k : ℕ) (g : ℕ → ℝ) (N s : ℕ) (ω : ℕ → Fin n) :
    pay k g N s ω =
      ∑ t ∈ Finset.range N,
        alive (remaining k t s (initialWord t ω)) * g ((ω t).val + 1) := by
  induction N generalizing s ω with
  | zero => simp [pay, pathPay]
  | succ N ih =>
    rw [Finset.sum_range_succ', pay, pathPay, initialWord_tail]
    have h0 : initialWord (N + 1) ω 0 = ω 0 := rfl
    rw [h0]
    have h := ih (s := move k s ((ω 0).val + 1)) (ω := shift 1 ω)
    rw [pay] at h
    rw [h]
    have hsum : ∑ t ∈ Finset.range N,
        alive (remaining k t (move k s ((ω 0).val + 1)) (initialWord t (shift 1 ω))) *
          g ((shift 1 ω t).val + 1) =
        ∑ t ∈ Finset.range N,
          alive (remaining k (t + 1) s (initialWord (t + 1) ω)) * g ((ω (t + 1)).val + 1) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [remaining, initialWord_tail]
      have h0t : initialWord (t + 1) ω 0 = ω 0 := rfl
      rw [h0t]
      simp [shift, Nat.add_comm 1 t]
    rw [hsum, remaining]; ring

/-- While `s₁` has not yet hit `0`, adding `s₂` shifts `remaining` by `+ s₂`. -/
lemma remaining_add_of_pos {n : ℕ} (k m s₁ s₂ : ℕ) (ω : ℕ → Fin n)
    (hpos : ∀ r < m, 0 < remaining k r s₁ (initialWord r ω)) :
    remaining k m (s₁ + s₂) (initialWord m ω) =
      remaining k m s₁ (initialWord m ω) + s₂ := by
  induction m generalizing s₁ ω with
  | zero => simp [remaining]
  | succ m ih =>
    have hs1 : 0 < s₁ := by simpa [remaining] using hpos 0 (Nat.zero_lt_succ m)
    obtain ⟨s₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs1.ne'
    simp only [remaining, Nat.succ_add, move, initialWord_tail]
    have h0 : initialWord (m + 1) ω 0 = ω 0 := rfl
    rw [h0]
    have hpos' : ∀ r < m, 0 < remaining k r (s₁' + children k ((ω 0).val + 1))
        (initialWord r (shift 1 ω)) := fun r hr => by
      have := hpos (r + 1) (Nat.succ_lt_succ hr)
      rw [remaining, move, initialWord_tail] at this
      have h0r : initialWord (r + 1) ω 0 = ω 0 := rfl
      rwa [h0r] at this
    have h := ih (s₁ := s₁' + children k ((ω 0).val + 1)) (ω := shift 1 ω) hpos'
    have hcomm : s₁' + s₂ + children k ((ω 0).val + 1) =
        s₁' + children k ((ω 0).val + 1) + s₂ := by omega
    rw [hcomm]
    exact h

/-- While `s₁` has not hit `0`, `pay` for `s₁ + s₂` agrees with `pay` for `s₁` (and with `partialSum`). -/
lemma pay_eq_partialSum_of_pos {n : ℕ} (k : ℕ) (g : ℕ → ℝ) (m s : ℕ) (ω : ℕ → Fin n)
    (hpos : ∀ r < m, 0 < remaining k r s (initialWord r ω)) :
    pay k g m s ω = partialSum (fun x => g (x.val + 1)) m ω := by
  rw [pay_eq_sum, partialSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : remaining k i.val s (initialWord i.val ω) ≠ 0 := (hpos i.val i.isLt).ne'
  simp [alive, hi]

lemma emptyAt_mono {n : ℕ} (k : ℕ) {N M : ℕ} (hNM : N ≤ M) (s : ℕ) :
    emptyAt (n := n) k N s ⊆ emptyAt k M s := by
  intro ω hω
  simp only [emptyAt, Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [remaining_add_time, hω, remaining_zero]

lemma measurableSet_emptyAt {n : ℕ} (k N s : ℕ) : MeasurableSet (emptyAt (n := n) k N s) := by
  change MeasurableSet (initialWord N ⁻¹' {w : Word n N | remaining k N s w = 0})
  exact (measurable_initialWord N) MeasurableSet.of_discrete

lemma measurableSet_terminates {n : ℕ} (k s : ℕ) : MeasurableSet (terminates (n := n) k s) :=
  MeasurableSet.iUnion (fun N => measurableSet_emptyAt k N s)

/-- `hitAt k m s` is the event that the game starting from `s` hits `0` for the FIRST time at `m`. -/
def hitAt {n : ℕ} (k m s : ℕ) : Set (ℕ → Fin n) :=
  {ω | remaining k m s (initialWord m ω) = 0 ∧ ∀ r < m, 0 < remaining k r s (initialWord r ω)}

lemma measurableSet_hitAt {n : ℕ} (k m s : ℕ) : MeasurableSet (hitAt (n := n) k m s) := by
  have h1 : MeasurableSet {ω : ℕ → Fin n | remaining k m s (initialWord m ω) = 0} :=
    measurableSet_emptyAt k m s
  have h2 : MeasurableSet {ω : ℕ → Fin n | ∀ r < m, 0 < remaining k r s (initialWord r ω)} := by
    have : {ω : ℕ → Fin n | ∀ r < m, 0 < remaining k r s (initialWord r ω)} =
        ⋂ r : Fin m, (emptyAt k r.val s)ᶜ := by
      ext ω; simp [emptyAt, Nat.pos_iff_ne_zero]
      exact ⟨fun h i => h i.val i.isLt, fun h r hr => h ⟨r, hr⟩⟩
    rw [this]
    exact MeasurableSet.iInter (fun i => (measurableSet_emptyAt k i.val s).compl)
  exact h1.inter h2

/-- `hitAt k m s` depends only on `initialWord m ω`. -/
def hitAtWord {n : ℕ} (k m s : ℕ) : Set (Word n m) :=
  {w | remaining k m s w = 0 ∧
    ∀ r (hr : r < m), 0 < remaining k r s (fun i : Fin r => w ⟨i.val, lt_trans i.isLt hr⟩)}

lemma mem_hitAt_iff {n : ℕ} (k m s : ℕ) (ω : ℕ → Fin n) :
    ω ∈ hitAt k m s ↔ initialWord m ω ∈ hitAtWord k m s := by
  rfl

lemma hitAt_pairwise_disjoint {n : ℕ} (k s : ℕ) :
    Pairwise (Function.onFun Disjoint (fun m => hitAt (n := n) k m s)) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h2.2 m₁ hlt; have := h1.1; omega
  · have := h1.2 m₂ hgt; have := h2.1; omega

lemma terminates_eq_iUnion_hitAt {n : ℕ} (k s : ℕ) :
    terminates (n := n) k s = ⋃ m : ℕ, hitAt k m s := by
  classical
  ext ω
  simp only [terminates, emptyAt, Set.mem_iUnion, Set.mem_ofPred_eq, hitAt]
  constructor
  · intro h
    refine ⟨Nat.find h, Nat.find_spec h, fun r hr => ?_⟩
    exact Nat.pos_of_ne_zero (Nat.find_min h hr)
  · rintro ⟨m, hm, _⟩; exact ⟨m, hm⟩

lemma lifetime_eq_of_hitAt {n : ℕ} {k m s : ℕ} {ω : ℕ → Fin n} (hω : ω ∈ hitAt k m s) :
    lifetime k s ω = (m : ℝ≥0∞) := by
  unfold lifetime
  refine le_antisymm ?_ ?_
  · refine iSup_le (fun N => ?_)
    have hle : pay k (fun _ => 1) N s ω ≤ (m : ℝ) := by
      rw [pay_eq_sum]
      calc
        ∑ t ∈ Finset.range N, alive (remaining k t s (initialWord t ω)) * 1
            ≤ ∑ t ∈ Finset.range (min N m), (1 : ℝ) := by
              rw [← Finset.sum_subset (Finset.range_mono (min_le_left N m))]
              · refine Finset.sum_le_sum (fun t _ => ?_)
                by_cases h0 : remaining k t s (initialWord t ω) = 0 <;> simp [alive, h0]
              · intro t ht ht'
                have hge : m ≤ t := by
                  simp only [Finset.mem_range, lt_min_iff] at ht ht'
                  omega
                have h0 : remaining k t s (initialWord t ω) = 0 := emptyAt_mono k hge s hω.1
                simp [alive, h0]
        _ ≤ (m : ℝ) := by simp
    exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)
  · refine le_iSup_of_le m ?_
    have heq : pay k (fun _ => 1) m s ω = (m : ℝ) := by
      rw [pay_eq_partialSum_of_pos k (fun _ => 1) m s ω hω.2]
      simp [partialSum]
    rw [heq]; simp

lemma firstHit_eq_of_hitAt {n : ℕ} {k m s : ℕ} {ω : ℕ → Fin n} (hω : ω ∈ hitAt k m s) :
    firstHit k s ω = m := by
  simp [firstHit, lifetime_eq_of_hitAt hω]

lemma lifetime_eq_top_of_not_terminates {n : ℕ} {k s : ℕ} {ω : ℕ → Fin n}
    (hω : ω ∉ terminates k s) :
    lifetime k s ω = ⊤ := by
  have hpos : ∀ r : ℕ, 0 < remaining k r s (initialWord r ω) := fun r => by
    apply Nat.pos_of_ne_zero
    intro h0; exact hω (Set.mem_iUnion.2 ⟨r, h0⟩)
  unfold lifetime
  refine ENNReal.eq_top_of_forall_nnreal_le (fun r => ?_)
  let N : ℕ := Nat.ceil (r : ℝ)
  have hrN : (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
    exact_mod_cast (Nat.le_ceil (r : ℝ))
  refine hrN.trans (le_iSup_of_le N ?_)
  have heq : pay k (fun _ => 1) N s ω = (N : ℝ) := by
    rw [pay_eq_partialSum_of_pos k (fun _ => 1) N s ω (fun t _ => hpos t)]
    simp [partialSum]
  rw [heq]; simp

/-- Strong Markov decomposition for `terminates k (s₁ + s₂)`: hitting `0` from `s₁ + s₂` is the
disjoint union over `m` of hitting `0` from `s₁` at `m` AND hitting `0` from `s₂` after `m`. -/
lemma terminates_add_eq_iUnion {n : ℕ} (k s₁ s₂ : ℕ) :
    terminates (n := n) k (s₁ + s₂) =
      ⋃ m : ℕ, hitAt k m s₁ ∩ (shift m) ⁻¹' (terminates k s₂) := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro hterm
    have hterm1 : ω ∈ terminates k s₁ := by
      rcases Set.mem_iUnion.1 hterm with ⟨N, hN⟩
      -- If `s₁` never hit `0` up to `N`, then `remaining k N (s₁ + s₂) = remaining k N s₁ + s₂ ≥ 1`!
      by_contra hnot
      have hpos : ∀ r < N, 0 < remaining k r s₁ (initialWord r ω) := fun r _ =>
        Nat.pos_of_ne_zero (fun h0 => hnot (Set.mem_iUnion.2 ⟨r, h0⟩))
      have hposN : 0 < remaining k N s₁ (initialWord N ω) :=
        Nat.pos_of_ne_zero (fun h0 => hnot (Set.mem_iUnion.2 ⟨N, h0⟩))
      have heq := remaining_add_of_pos k N s₁ s₂ ω hpos
      simp only [emptyAt, Set.mem_ofPred_eq] at hN
      omega
    rw [terminates_eq_iUnion_hitAt] at hterm1
    rcases Set.mem_iUnion.1 hterm1 with ⟨m, hm⟩
    refine ⟨m, hm, ?_⟩
    rcases Set.mem_iUnion.1 hterm with ⟨N, hN⟩
    have hN' : remaining k (m + N) (s₁ + s₂) (initialWord (m + N) ω) = 0 :=
      emptyAt_mono k (Nat.le_add_left N m) (s₁ + s₂) hN
    rw [remaining_add_time, remaining_add_of_pos k m s₁ s₂ ω hm.2, hm.1, zero_add] at hN'
    exact Set.mem_iUnion.2 ⟨N, hN'⟩
  · rintro ⟨m, hm, hterm2⟩
    rcases Set.mem_iUnion.1 hterm2 with ⟨r, hr⟩
    refine Set.mem_iUnion.2 ⟨m + r, ?_⟩
    simp only [emptyAt, Set.mem_ofPred_eq] at hr ⊢
    rw [remaining_add_time, remaining_add_of_pos k m s₁ s₂ ω hm.2, hm.1, zero_add]
    exact hr

/-- On `hitAt k m s₁ ∩ (shift m)⁻¹ (hitAt k r s₂)`, the combined game hits `0` at `m + r`
and its total payoff splits additively! -/
lemma hitAt_add_of_mem {n : ℕ} {k m r s₁ s₂ : ℕ} {ω : ℕ → Fin n}
    (h1 : ω ∈ hitAt k m s₁) (h2 : shift m ω ∈ hitAt k r s₂) :
    ω ∈ hitAt k (m + r) (s₁ + s₂) := by
  refine ⟨?_, ?_⟩
  · rw [remaining_add_time, remaining_add_of_pos k m s₁ s₂ ω h1.2, h1.1, zero_add]
    exact h2.1
  · intro t ht
    by_cases htm : t < m
    · rw [remaining_add_of_pos k t s₁ s₂ ω (fun u hu => h1.2 u (lt_trans hu htm))]
      have := h1.2 t htm; omega
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt htm)
      rw [remaining_add_time, remaining_add_of_pos k m s₁ s₂ ω h1.2, h1.1, zero_add]
      exact h2.2 u (by omega)

lemma pay_hitAt_add {n : ℕ} {k m r s₁ s₂ : ℕ} (g : ℕ → ℝ) {ω : ℕ → Fin n}
    (h1 : ω ∈ hitAt k m s₁) (_h2 : shift m ω ∈ hitAt k r s₂) :
    pay k g (m + r) (s₁ + s₂) ω = pay k g m s₁ ω + pay k g r s₂ (shift m ω) := by
  rw [pay_add_time, remaining_add_of_pos k m s₁ s₂ ω h1.2, h1.1, zero_add]
  congr 1
  rw [pay_eq_partialSum_of_pos k g m (s₁ + s₂) ω (fun t ht => by
      rw [remaining_add_of_pos k t s₁ s₂ ω (fun u hu => h1.2 u (lt_trans hu ht))]
      have := h1.2 t ht; omega),
    pay_eq_partialSum_of_pos k g m s₁ ω h1.2]

/-- Strong Markov factorization of termination probability: `law n (terminates k s) = (law n (terminates k 1)) ^ s`. -/
lemma law_terminates_add {n : ℕ} (hn : 0 < n) (k s₁ s₂ : ℕ) :
    law n (terminates k (s₁ + s₂)) = law n (terminates k s₁) * law n (terminates k s₂) := by
  classical
  rw [terminates_add_eq_iUnion, measure_iUnion]
  · have hterm : ∀ m : ℕ,
        law n (hitAt k m s₁ ∩ (shift m) ⁻¹' terminates k s₂) =
          law n (hitAt k m s₁) * law n (terminates k s₂) := fun m => by
      have hdecomp : hitAt k m s₁ ∩ (shift m) ⁻¹' terminates k s₂ =
          ⋃ w ∈ (Finset.univ.filter (fun w : Word n m => w ∈ hitAtWord k m s₁)),
            {ω | initialWord m ω = w ∧ shift m ω ∈ terminates k s₂} := by
        ext ω; simp [mem_hitAt_iff]
      rw [hdecomp, measure_biUnion_finset]
      · simp_rw [law_prefix_and_shift hn m _ (measurableSet_terminates k s₂), ← Finset.sum_mul]
        congr 1
        have hdecomp1 : hitAt k m s₁ =
            ⋃ w ∈ (Finset.univ.filter (fun w : Word n m => w ∈ hitAtWord k m s₁)),
              {ω | initialWord m ω = w} := by
          ext ω; simp [mem_hitAt_iff]
        rw [hdecomp1, measure_biUnion_finset]
        · simp_rw [law_prefix_eq hn m]
        · intro w₁ _ w₂ _ hne
          rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
        · intro w _; exact measurableSet_initialWord_eq m w
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
      · intro w _
        exact (measurableSet_initialWord_eq m w).inter
          ((measurable_shift m) (measurableSet_terminates k s₂))
    simp_rw [hterm, ENNReal.tsum_mul_right]
    congr 1
    rw [terminates_eq_iUnion_hitAt, measure_iUnion (hitAt_pairwise_disjoint k s₁)
      (fun m => measurableSet_hitAt k m s₁)]
  · intro m₁ m₂ hne
    exact ((hitAt_pairwise_disjoint k s₁ hne).mono Set.inter_subset_left Set.inter_subset_left)
  · intro m
    exact (measurableSet_hitAt k m s₁).inter ((measurable_shift m) (measurableSet_terminates k s₂))

lemma law_terminates_pow {n : ℕ} (hn : 0 < n) (k s : ℕ) :
    law n (terminates k s) = (law n (terminates k 1)) ^ s := by
  have := law_isProbabilityMeasure hn
  induction s with
  | zero =>
    have : terminates (n := n) k 0 = Set.univ := by
      ext ω; simp only [terminates, emptyAt, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨0, rfl⟩
    simp [this, measure_univ]
  | succ s ih =>
    rw [law_terminates_add hn k s 1, ih, pow_succ]

/-! ### Section 3: Extinction Probability, Criticality, and Infinite Expected Lifetime -/

lemma pgf_nonneg {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pgf n k s := by
  unfold pgf
  exact div_nonneg (add_nonneg (Nat.cast_nonneg k)
    (Finset.sum_nonneg (fun _ _ => pow_nonneg hs _))) (Nat.cast_nonneg n)

lemma pgf_mono {n k : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    pgf n k s₁ ≤ pgf n k s₂ := by
  unfold pgf
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hsum : ∑ x ∈ Finset.Ioc k n, s₁ ^ x ≤ ∑ x ∈ Finset.Ioc k n, s₂ ^ x :=
    Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ hs₁ h x)
  linarith

lemma pgf_one {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) : pgf n k 1 = 1 := by
  unfold pgf
  simp only [one_pow, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  have hcast : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hkn
  rw [hcast, div_self (Nat.cast_ne_zero.2 hn.ne')]

lemma byDepth_zero (n k : ℕ) : byDepth n k 0 = 0 := rfl

lemma byDepth_succ (n k g : ℕ) : byDepth n k (g + 1) = pgf n k (byDepth n k g) := by
  simp [byDepth, generation, Function.iterate_succ_apply']

lemma byDepth_mem_Icc {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (g : ℕ) :
    0 ≤ byDepth n k g ∧ byDepth n k g ≤ 1 := by
  induction g with
  | zero => simp [byDepth_zero]
  | succ g ih =>
    rw [byDepth_succ]
    refine ⟨pgf_nonneg ih.1, ?_⟩
    rw [← pgf_one hn hkn]
    exact pgf_mono ih.1 ih.2

lemma byDepth_mono {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) : Monotone (byDepth n k) := by
  refine monotone_nat_of_le_succ (fun g => ?_)
  induction g with
  | zero =>
    rw [byDepth_zero, byDepth_succ, byDepth_zero]
    exact pgf_nonneg le_rfl
  | succ g ih =>
    rw [byDepth_succ, byDepth_succ]
    exact pgf_mono (byDepth_mem_Icc hn hkn g).1 ih

lemma bddAbove_range_byDepth {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    BddAbove (Set.range (byDepth n k)) :=
  ⟨1, by rintro _ ⟨g, rfl⟩; exact (byDepth_mem_Icc hn hkn g).2⟩

lemma q_mem_Icc {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) : 0 ≤ q n k ∧ q n k ≤ 1 := by
  unfold q
  refine ⟨?_, ciSup_le (fun g => (byDepth_mem_Icc hn hkn g).2)⟩
  calc
    (0 : ℝ) = byDepth n k 0 := rfl
    _ ≤ ⨆ g, byDepth n k g := le_ciSup (bddAbove_range_byDepth hn hkn) 0

lemma q_le_of_pgf_le {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : pgf n k r ≤ r) : q n k ≤ r := by
  refine ciSup_le (fun g => ?_)
  induction g with
  | zero => simpa [byDepth_zero] using hr0
  | succ g ih =>
    rw [byDepth_succ]
    exact (pgf_mono (byDepth_mem_Icc hn hkn g).1 ih).trans hr

lemma pgf_continuous (n k : ℕ) : Continuous (pgf n k) := by
  unfold pgf
  fun_prop

lemma pgf_q_eq_q {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) : pgf n k (q n k) = q n k := by
  have htend : Tendsto (byDepth n k) atTop (𝓝 (q n k)) :=
    tendsto_atTop_ciSup (byDepth_mono hn hkn) (bddAbove_range_byDepth hn hkn)
  have h1 : Tendsto (fun g => pgf n k (byDepth n k g)) atTop (𝓝 (pgf n k (q n k))) :=
    (pgf_continuous n k).continuousAt.tendsto.comp htend
  have h2 : Tendsto (fun g => byDepth n k (g + 1)) atTop (𝓝 (q n k)) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have h2' : Tendsto (fun g => pgf n k (byDepth n k g)) atTop (𝓝 (q n k)) := by
    simpa only [byDepth_succ] using h2
  exact tendsto_nhds_unique h1 h2'

/-- Rewrite `∑ x : Fin n, r ^ children k (x.val + 1)` into `n * pgf n k r`. -/
lemma sum_pow_children {n k : ℕ} (hkn : k ≤ n) (r : ℝ) :
    ∑ x : Fin n, r ^ children k (x.val + 1) = (k : ℝ) + ∑ j ∈ Finset.Ioc k n, r ^ j := by
  have h1 : ∑ x : Fin n, r ^ children k (x.val + 1) =
      ∑ j ∈ Finset.Icc 1 n, r ^ children k j := by
    refine Finset.sum_nbij (fun x => x.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x₁ _ x₂ _ h; dsimp only at h; ext; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  rw [h1]
  have hunion : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Ioc k n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k n) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj1 hj2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hleft : ∑ j ∈ Finset.Icc 1 k, r ^ children k j = (k : ℝ) := by
    have : ∀ j ∈ Finset.Icc 1 k, r ^ children k j = 1 := fun j hj => by
      simp only [Finset.mem_Icc] at hj
      simp [children, hj.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  have hright : ∑ j ∈ Finset.Ioc k n, r ^ children k j = ∑ j ∈ Finset.Ioc k n, r ^ j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_Ioc] at hj
    have hnot : ¬ j ≤ k := by omega
    simp [children, hnot]
  rw [hleft, hright]

/-- Submultiplicativity of `emptyAt` probabilities at fixed horizon `N`. -/
lemma law_emptyAt_add_le {n : ℕ} (hn : 0 < n) (k N s₁ s₂ : ℕ) :
    law n (emptyAt k N (s₁ + s₂)) ≤ law n (emptyAt k N s₁) * law n (emptyAt k N s₂) := by
  classical
  have hsub : emptyAt (n := n) k N (s₁ + s₂) ⊆
      ⋃ m ∈ Finset.range (N + 1), hitAt k m s₁ ∩ (shift m) ⁻¹' (emptyAt k N s₂) := by
    intro ω hω
    simp only [emptyAt, Set.mem_ofPred_eq] at hω
    have hex : ∃ r ≤ N, remaining k r s₁ (initialWord r ω) = 0 := by
      by_contra hall
      push Not at hall
      have hpos : ∀ r < N, 0 < remaining k r s₁ (initialWord r ω) := fun r hr =>
        Nat.pos_of_ne_zero (hall r (le_of_lt hr))
      have hposN : 0 < remaining k N s₁ (initialWord N ω) :=
        Nat.pos_of_ne_zero (hall N le_rfl)
      have heq := remaining_add_of_pos k N s₁ s₂ ω hpos
      omega
    have hex' : ∃ r, remaining k r s₁ (initialWord r ω) = 0 :=
      let ⟨r, _, hr⟩ := hex; ⟨r, hr⟩
    let m := Nat.find hex'
    have hm_le : m ≤ N := by
      rcases hex with ⟨r, hrN, hr⟩
      exact (Nat.find_min' hex' hr).trans hrN
    have hm_hit : ω ∈ hitAt k m s₁ :=
      ⟨Nat.find_spec hex', fun r hr => Nat.pos_of_ne_zero (Nat.find_min hex' hr)⟩
    refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hm_le)) ⟨hm_hit, ?_⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm_le
    have hrem : remaining k r s₂ (initialWord r (shift m ω)) = 0 := by
      rw [hr, remaining_add_time, remaining_add_of_pos k m s₁ s₂ ω hm_hit.2,
        hm_hit.1, zero_add] at hω
      exact hω
    exact emptyAt_mono k (by omega : r ≤ N) s₂ hrem
  have hmeas_union : law n (⋃ m ∈ Finset.range (N + 1),
        hitAt k m s₁ ∩ (shift m) ⁻¹' (emptyAt k N s₂)) =
      ∑ m ∈ Finset.range (N + 1), law n (hitAt k m s₁) * law n (emptyAt k N s₂) := by
    rw [measure_biUnion_finset]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      have hdecomp : hitAt k m s₁ ∩ (shift m) ⁻¹' (emptyAt k N s₂) =
          ⋃ w ∈ (Finset.univ.filter (fun w : Word n m => w ∈ hitAtWord k m s₁)),
            {ω | initialWord m ω = w ∧ shift m ω ∈ emptyAt k N s₂} := by
        ext ω; simp [mem_hitAt_iff]
      rw [hdecomp, measure_biUnion_finset]
      · simp_rw [law_prefix_and_shift hn m _ (measurableSet_emptyAt k N s₂), ← Finset.sum_mul]
        congr 1
        have hdecomp1 : hitAt k m s₁ =
            ⋃ w ∈ (Finset.univ.filter (fun w : Word n m => w ∈ hitAtWord k m s₁)),
              {ω | initialWord m ω = w} := by
          ext ω; simp [mem_hitAt_iff]
        rw [hdecomp1, measure_biUnion_finset]
        · simp_rw [law_prefix_eq hn m]
        · intro w₁ _ w₂ _ hne
          rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
        · intro w _; exact measurableSet_initialWord_eq m w
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
      · intro w _
        exact (measurableSet_initialWord_eq m w).inter
          ((measurable_shift m) (measurableSet_emptyAt k N s₂))
    · intro m₁ _ m₂ _ hne
      exact (hitAt_pairwise_disjoint k s₁ hne).mono Set.inter_subset_left Set.inter_subset_left
    · intro m _
      exact (measurableSet_hitAt k m s₁).inter ((measurable_shift m) (measurableSet_emptyAt k N s₂))
  have hhit_eq : ∑ m ∈ Finset.range (N + 1), law n (hitAt k m s₁) = law n (emptyAt k N s₁) := by
    have hunion : emptyAt (n := n) k N s₁ = ⋃ m ∈ Finset.range (N + 1), hitAt k m s₁ := by
      ext ω
      simp only [emptyAt, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro hN
        have hex : ∃ r, remaining k r s₁ (initialWord r ω) = 0 := ⟨N, hN⟩
        exact ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex hN),
          Nat.find_spec hex, fun r hr => Nat.pos_of_ne_zero (Nat.find_min hex hr)⟩
      · rintro ⟨m, hm, hm0, _⟩
        exact emptyAt_mono k (Nat.le_of_lt_succ hm) s₁ hm0
    rw [hunion, measure_biUnion_finset]
    · intro m₁ _ m₂ _ hne; exact hitAt_pairwise_disjoint k s₁ hne
    · intro m _; exact measurableSet_hitAt k m s₁
  calc
    law n (emptyAt k N (s₁ + s₂))
        ≤ law n (⋃ m ∈ Finset.range (N + 1),
            hitAt k m s₁ ∩ (shift m) ⁻¹' (emptyAt k N s₂)) := measure_mono hsub
    _ = (∑ m ∈ Finset.range (N + 1), law n (hitAt k m s₁)) * law n (emptyAt k N s₂) := by
          rw [hmeas_union, ← Finset.sum_mul]
    _ = law n (emptyAt k N s₁) * law n (emptyAt k N s₂) := by rw [hhit_eq]

lemma law_emptyAt_pow_le {n : ℕ} (hn : 0 < n) (k N s : ℕ) :
    law n (emptyAt k N s) ≤ (law n (emptyAt k N 1)) ^ s := by
  have := law_isProbabilityMeasure hn
  induction s with
  | zero =>
    have : emptyAt (n := n) k N 0 = Set.univ := by
      ext ω; simp [emptyAt, remaining_zero]
    simp [this, measure_univ]
  | succ s ih =>
    calc
      law n (emptyAt k N (s + 1))
          ≤ law n (emptyAt k N s) * law n (emptyAt k N 1) := law_emptyAt_add_le hn k N s 1
      _ ≤ (law n (emptyAt k N 1)) ^ s * law n (emptyAt k N 1) := by gcongr
      _ = (law n (emptyAt k N 1)) ^ (s + 1) := by rw [pow_succ]

lemma real_emptyAt_le_byDepth {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (N : ℕ) :
    (law n).real (emptyAt k N 1) ≤ byDepth n k N := by
  have := law_isProbabilityMeasure hn
  induction N with
  | zero =>
    have : emptyAt (n := n) k 0 1 = ∅ := by ext ω; simp [emptyAt, remaining]
    simp [this, byDepth_zero]
  | succ N ih =>
    have hdecomp : emptyAt (n := n) k (N + 1) 1 =
        ⋃ w : Word n 1, {ω | initialWord 1 ω = w ∧
          shift 1 ω ∈ emptyAt k N (children k ((w 0).val + 1))} := by
      ext ω
      simp only [emptyAt, Set.mem_ofPred_eq, Set.mem_iUnion, remaining, move, zero_add,
        initialWord_tail]
      constructor
      · intro h; exact ⟨initialWord 1 ω, rfl, h⟩
      · rintro ⟨w, rfl, h⟩; exact h
    have hmeas : law n (emptyAt k (N + 1) 1) =
        ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ * law n (emptyAt k N (children k ((w 0).val + 1))) := by
      rw [hdecomp, measure_iUnion]
      · simp_rw [tsum_fintype]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        simpa [pow_one] using law_prefix_and_shift hn 1 w
          (measurableSet_emptyAt k N (children k ((w 0).val + 1)))
      · intro w₁ w₂ hne
        rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
      · intro w
        exact (measurableSet_initialWord_eq 1 w).inter
          ((measurable_shift 1) (measurableSet_emptyAt k N (children k ((w 0).val + 1))))
    have hle : law n (emptyAt k (N + 1) 1) ≤
        ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ * (law n (emptyAt k N 1)) ^ children k ((w 0).val + 1) := by
      rw [hmeas]
      refine Finset.sum_le_sum (fun w _ => ?_)
      gcongr
      exact law_emptyAt_pow_le hn k N _
    have hfin_rhs : ∀ w : Word n 1,
        (n : ℝ≥0∞)⁻¹ * (law n (emptyAt k N 1)) ^ children k ((w 0).val + 1) ≠ ⊤ := fun w =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn.ne'))
        (ENNReal.pow_ne_top (measure_ne_top _ _))
    have hreal : (law n).real (emptyAt k (N + 1) 1) ≤
        (n : ℝ)⁻¹ * ∑ x : Fin n, ((law n).real (emptyAt k N 1)) ^ children k (x.val + 1) := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun w _ => hfin_rhs w)) hle
      rw [ENNReal.toReal_sum (fun w _ => hfin_rhs w)] at h1
      have hsum : ∑ w : Word n 1,
            ((n : ℝ≥0∞)⁻¹ * (law n (emptyAt k N 1)) ^ children k ((w 0).val + 1)).toReal =
          (n : ℝ)⁻¹ * ∑ x : Fin n, ((law n).real (emptyAt k N 1)) ^ children k (x.val + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun w => w 0) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro w₁ _ w₂ _ h12; funext i; fin_cases i; exact h12
        · intro x _; exact ⟨fun _ => x, Finset.mem_univ _, rfl⟩
        · intro w _
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow]
          rfl
      rw [Measure.real, ← hsum]
      exact h1
    have hpgf : (n : ℝ)⁻¹ * ∑ x : Fin n, ((law n).real (emptyAt k N 1)) ^ children k (x.val + 1) =
        pgf n k ((law n).real (emptyAt k N 1)) := by
      rw [sum_pow_children hkn, pgf, div_eq_inv_mul]
    rw [hpgf] at hreal
    rw [byDepth_succ]
    exact hreal.trans (pgf_mono ENNReal.toReal_nonneg ih)

/-- Theorem (1b): Termination probability equals `DieExtinction.q n k`. -/
lemma real_terminates_eq_q {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    (law n).real (terminates k 1) = q n k := by
  have := law_isProbabilityMeasure hn
  -- First prove `pgf n k p = p` for `p = (law n).real (terminates k 1)`.
  have hdecomp : terminates (n := n) k 1 =
      ⋃ w : Word n 1, {ω | initialWord 1 ω = w ∧
        shift 1 ω ∈ terminates k (children k ((w 0).val + 1))} := by
    ext ω
    simp only [terminates, emptyAt, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, hN⟩
      cases N with
      | zero => simp [remaining] at hN
      | succ N =>
        rw [remaining, move, zero_add, initialWord_tail] at hN
        exact ⟨initialWord 1 ω, rfl, N, hN⟩
    · rintro ⟨w, rfl, N, hN⟩
      refine ⟨N + 1, ?_⟩
      rw [remaining, move, zero_add, initialWord_tail]
      exact hN
  have hmeas : law n (terminates k 1) =
      ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ * (law n (terminates k 1)) ^ children k ((w 0).val + 1) := by
    calc
      law n (terminates k 1)
          = law n (⋃ w : Word n 1, {ω | initialWord 1 ω = w ∧
              shift 1 ω ∈ terminates k (children k ((w 0).val + 1))}) := by rw [hdecomp]
      _ = ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ * (law n (terminates k 1)) ^ children k ((w 0).val + 1) := by
        rw [measure_iUnion]
        · simp_rw [tsum_fintype]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [show (n : ℝ≥0∞)⁻¹ = ((n : ℝ≥0∞)⁻¹) ^ 1 from (pow_one _).symm,
            ← law_terminates_pow hn k (children k ((w 0).val + 1))]
          exact law_prefix_and_shift hn 1 w
            (measurableSet_terminates k (children k ((w 0).val + 1)))
        · intro w₁ w₂ hne
          rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
        · intro w
          exact (measurableSet_initialWord_eq 1 w).inter
            ((measurable_shift 1) (measurableSet_terminates k (children k ((w 0).val + 1))))
  have hp_fix : pgf n k ((law n).real (terminates k 1)) = (law n).real (terminates k 1) := by
    have hfin : ∀ w : Word n 1,
        (n : ℝ≥0∞)⁻¹ * (law n (terminates k 1)) ^ children k ((w 0).val + 1) ≠ ⊤ := fun w =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn.ne'))
        (ENNReal.pow_ne_top (measure_ne_top _ _))
    have hreal : (law n).real (terminates k 1) =
        (n : ℝ)⁻¹ * ∑ x : Fin n, ((law n).real (terminates k 1)) ^ children k (x.val + 1) := by
      have h1 := congrArg ENNReal.toReal hmeas
      rw [ENNReal.toReal_sum (fun w _ => hfin w)] at h1
      calc
        (law n).real (terminates k 1)
            = ∑ w : Word n 1, ((n : ℝ≥0∞)⁻¹ * (law n (terminates k 1)) ^ children k ((w 0).val + 1)).toReal := h1
        _ = (n : ℝ)⁻¹ * ∑ x : Fin n, ((law n).real (terminates k 1)) ^ children k (x.val + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun w => w 0) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro w₁ _ w₂ _ h12; funext i; fin_cases i; exact h12
          · intro x _; exact ⟨fun _ => x, Finset.mem_univ _, rfl⟩
          · intro w _
            rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow]
            rfl
    rw [sum_pow_children hkn] at hreal
    rw [pgf, div_eq_inv_mul, ← hreal]
  -- Lower bound `q n k ≤ p`
  have hle1 : q n k ≤ (law n).real (terminates k 1) :=
    q_le_of_pgf_le hn hkn ENNReal.toReal_nonneg hp_fix.le
  -- Upper bound `p ≤ q n k` via monotone convergence of `emptyAt k N 1`
  have hle2 : (law n).real (terminates k 1) ≤ q n k := by
    have htend : Tendsto (fun N => law n (emptyAt k N 1)) atTop (𝓝 (law n (terminates k 1))) :=
      tendsto_measure_iUnion_atTop (fun _ _ h => emptyAt_mono k h 1)
    have htendR : Tendsto (fun N => (law n).real (emptyAt k N 1)) atTop
        (𝓝 ((law n).real (terminates k 1))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend
    refine le_of_tendsto htendR (Eventually.of_forall (fun N => ?_))
    exact (real_emptyAt_le_byDepth hn hkn N).trans (le_ciSup (bddAbove_range_byDepth hn hkn) N)
  exact le_antisymm hle2 hle1

/-- Theorem (1c): Extinction probability equals `1` iff `n - 1 ≤ k`. -/
lemma q_eq_one_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    q n k = 1 ↔ n - 1 ≤ k := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  constructor
  · intro hq
    by_contra hlt
    have hkn2 : k + 2 ≤ n := by omega
    -- Show derivative of `f s = pgf n k s - s` at `1` is strictly positive, so `pgf n k r < r` for some `r ∈ (0, 1)`.
    let f : ℝ → ℝ := fun s => pgf n k s - s
    have hderiv : HasDerivAt f ((∑ x ∈ Finset.Ioc k n, (x : ℝ)) / n - 1) 1 := by
      have hsum : HasDerivAt (fun s : ℝ => ∑ x ∈ Finset.Ioc k n, s ^ x)
          (∑ x ∈ Finset.Ioc k n, (x : ℝ)) 1 := by
        have h := HasDerivAt.fun_sum (u := Finset.Ioc k n) (fun x _ => hasDerivAt_pow x (1 : ℝ))
        simpa using h
      have hpgf : HasDerivAt (pgf n k) ((∑ x ∈ Finset.Ioc k n, (x : ℝ)) / n) 1 := by
        unfold pgf
        simpa using (hsum.const_add (k : ℝ)).div_const (n : ℝ)
      exact hpgf.sub (hasDerivAt_id 1)
    have hsum_gt : (n : ℝ) < ∑ x ∈ Finset.Ioc k n, (x : ℝ) := by
      have hsub : ({n - 1, n} : Finset ℕ) ⊆ Finset.Ioc k n := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at hx ⊢
        rcases hx with rfl | rfl <;> omega
      have hne : n - 1 ≠ n := by omega
      have hle : ((n - 1 : ℕ) : ℝ) + (n : ℝ) ≤ ∑ x ∈ Finset.Ioc k n, (x : ℝ) := by
        calc
          ((n - 1 : ℕ) : ℝ) + (n : ℝ) = ∑ x ∈ ({n - 1, n} : Finset ℕ), (x : ℝ) := by
            rw [Finset.sum_pair hne]
          _ ≤ ∑ x ∈ Finset.Ioc k n, (x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      have hn2 : (n : ℝ) < ((n - 1 : ℕ) : ℝ) + (n : ℝ) := by
        have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        linarith
      exact lt_of_lt_of_le hn2 hle
    have hderiv_pos : 0 < (∑ x ∈ Finset.Ioc k n, (x : ℝ)) / n - 1 := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      rw [sub_pos, one_lt_div hnR]
      exact hsum_gt
    have hf1 : f 1 = 0 := by simp [f, pgf_one hn hkn]
    have hslope := hderiv.tendsto_slope_zero_left
    have hev1 : ∀ᶠ s : ℝ in 𝓝[<] 0, 0 < s⁻¹ * (f (1 + s) - f 1) := by
      simpa [smul_eq_mul] using hslope.eventually (Ioi_mem_nhds hderiv_pos)
    have hev2 : ∀ᶠ s : ℝ in 𝓝[<] 0, (-1 : ℝ) < s :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    have hev3 : ∀ᶠ s : ℝ in 𝓝[<] 0, s < 0 := self_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3⟩ := (hev1.and (hev2.and hev3)).exists
    rw [hf1, sub_zero] at hs1
    have hfs_neg : f (1 + s) < 0 := by
      by_contra hge
      push Not at hge
      have : s⁻¹ * f (1 + s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hs3.le) hge
      linarith
    have hq_le : q n k ≤ 1 + s :=
      q_le_of_pgf_le hn hkn (by linarith) (by linarith [hfs_neg])
    linarith
  · intro hge
    by_cases heq : k = n
    · subst heq
      have h1 : byDepth k k 1 = 1 := by
        rw [byDepth_succ, byDepth_zero, pgf]
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        simp [hkR]
      exact le_antisymm (q_mem_Icc hn le_rfl).2 (h1 ▸ le_ciSup (bddAbove_range_byDepth hn le_rfl) 1)
    · have hk_eq : k = n - 1 := by omega
      have hn2 : 2 ≤ n := by omega
      have hfix := pgf_q_eq_q hn hkn
      have hqIcc := q_mem_Icc hn hkn
      by_contra hne
      have hq_lt : q n k < 1 := lt_of_le_of_ne hqIcc.2 hne
      -- For `k = n - 1`, `pgf n (n - 1) s > s` for every `s ∈ [0, 1)`.
      have hIoc : Finset.Ioc k n = {n} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have hpgf_s : pgf n k (q n k) = ((k : ℝ) + (q n k) ^ n) / n := by
        simp [pgf, hIoc]
      have hgt : q n k < pgf n k (q n k) := by
        rw [hpgf_s]
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
        rw [lt_div_iff₀ hnR]
        -- Need `q * n < k + q^n`, i.e., `0 < (n - 1) + q^n - n * q = (1 - q) * (k - ∑_{j=1}^{n-1} q^j)`.
        have hgeom : (1 - q n k) * ∑ j ∈ Finset.range n, (q n k) ^ j = 1 - (q n k) ^ n := by
          have := geom_sum_mul_neg (q n k) n
          linarith
        have hsum_lt : ∑ j ∈ Finset.range n, (q n k) ^ j < (n : ℝ) := by
          have hle_term : ∀ j ∈ Finset.range n, (q n k) ^ j ≤ (1 : ℝ) := fun j _ =>
            pow_le_one₀ hqIcc.1 hqIcc.2
          have hlt_one : 1 ∈ Finset.range n := Finset.mem_range.2 (by omega)
          have hstrict : (q n k) ^ 1 < (1 : ℝ) := by simpa using hq_lt
          calc
            ∑ j ∈ Finset.range n, (q n k) ^ j < ∑ _j ∈ Finset.range n, (1 : ℝ) :=
              Finset.sum_lt_sum hle_term ⟨1, hlt_one, hstrict⟩
            _ = (n : ℝ) := by simp
        have hprod : 0 < (1 - q n k) * ((n : ℝ) - ∑ j ∈ Finset.range n, (q n k) ^ j) :=
          mul_pos (by linarith) (by linarith)
        have hkR : (k : ℝ) = (n : ℝ) - 1 := by
          rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ n)]; simp
        nlinarith [hgeom, hprod, hkR]
      linarith

lemma real_terminates_eq_one_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (law n).real (terminates k 1) = 1 ↔ n - 1 ≤ k := by
  rw [real_terminates_eq_q (lt_of_lt_of_le hk hkn) hkn, q_eq_one_iff hk hkn]

/-- Measurability of `pay` and `lifetime`. -/
lemma measurable_pay {n : ℕ} (k : ℕ) (g : ℕ → ℝ) (N s : ℕ) :
    Measurable (pay (n := n) k g N s) :=
  (measurable_of_countable (pathPay k g N s)).comp (measurable_initialWord N)

lemma measurable_lifetime {n : ℕ} (k s : ℕ) : Measurable (lifetime (n := n) k s) :=
  Measurable.iSup (fun N => (measurable_pay k (fun _ => 1) N s).ennreal_ofReal)

/-- On `hitAt k m s₁`, `lifetime k (s₁ + s₂) ω = m + lifetime k s₂ (shift m ω)`. -/
lemma lifetime_add_of_hitAt {n : ℕ} {k m s₁ s₂ : ℕ} {ω : ℕ → Fin n} (h1 : ω ∈ hitAt k m s₁) :
    lifetime k (s₁ + s₂) ω = (m : ℝ≥0∞) + lifetime k s₂ (shift m ω) := by
  unfold lifetime
  refine le_antisymm ?_ ?_
  · refine iSup_le (fun N => ?_)
    have hmono_N : pay k (fun _ => 1) N (s₁ + s₂) ω ≤ pay k (fun _ => 1) (m + N) (s₁ + s₂) ω := by
      rw [pay_eq_sum, pay_eq_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left N m)) ?_
      intro t _ _; by_cases h0 : remaining k t (s₁ + s₂) (initialWord t ω) = 0 <;> simp [alive, h0]
    have hsplit : pay k (fun _ => 1) (m + N) (s₁ + s₂) ω =
        (m : ℝ) + pay k (fun _ => 1) N s₂ (shift m ω) := by
      rw [pay_add_time, remaining_add_of_pos k m s₁ s₂ ω h1.2, h1.1, zero_add]
      congr 1
      rw [pay_eq_partialSum_of_pos k (fun _ => 1) m (s₁ + s₂) ω (fun t ht => by
        rw [remaining_add_of_pos k t s₁ s₂ ω (fun u hu => h1.2 u (lt_trans hu ht))]
        have := h1.2 t ht; omega)]
      simp [partialSum]
    calc
      ENNReal.ofReal (pay k (fun _ => 1) N (s₁ + s₂) ω)
          ≤ ENNReal.ofReal ((m : ℝ) + pay k (fun _ => 1) N s₂ (shift m ω)) := by
            rw [← hsplit]; exact ENNReal.ofReal_le_ofReal hmono_N
      _ ≤ (m : ℝ≥0∞) + ENNReal.ofReal (pay k (fun _ => 1) N s₂ (shift m ω)) := by
            simpa using ENNReal.ofReal_add_le (p := (m : ℝ))
      _ ≤ (m : ℝ≥0∞) + ⨆ r, ENNReal.ofReal (pay k (fun _ => 1) r s₂ (shift m ω)) := by
            gcongr; exact le_iSup (fun r => ENNReal.ofReal (pay k (fun _ => 1) r s₂ (shift m ω))) N
  · rw [ENNReal.add_iSup]
    refine iSup_le (fun r => ?_)
    refine le_iSup_of_le (m + r) ?_
    have hsplit : pay k (fun _ => 1) (m + r) (s₁ + s₂) ω =
        (m : ℝ) + pay k (fun _ => 1) r s₂ (shift m ω) := by
      rw [pay_add_time, remaining_add_of_pos k m s₁ s₂ ω h1.2, h1.1, zero_add]
      congr 1
      rw [pay_eq_partialSum_of_pos k (fun _ => 1) m (s₁ + s₂) ω (fun t ht => by
        rw [remaining_add_of_pos k t s₁ s₂ ω (fun u hu => h1.2 u (lt_trans hu ht))]
        have := h1.2 t ht; omega)]
      simp [partialSum]
    have hnonneg : 0 ≤ pay k (fun _ => 1) r s₂ (shift m ω) := by
      rw [pay_eq_sum]
      refine Finset.sum_nonneg (fun t _ => ?_)
      by_cases h0 : remaining k t s₂ (initialWord t (shift m ω)) = 0 <;> simp [alive, h0]
    rw [hsplit, ENNReal.ofReal_add (Nat.cast_nonneg m) hnonneg]
    simp

/-- First-step equation for `lifetime k 1`. -/
lemma lifetime_one_step {n : ℕ} (k : ℕ) (ω : ℕ → Fin n) :
    lifetime k 1 ω = 1 + lifetime k (children k ((ω 0).val + 1)) (shift 1 ω) := by
  unfold lifetime
  refine le_antisymm ?_ ?_
  · refine iSup_le (fun N => ?_)
    cases N with
    | zero => simp [pay, pathPay]
    | succ N =>
      have hpay : pay k (fun _ => 1) (N + 1) 1 ω =
          1 + pay k (fun _ => 1) N (children k ((ω 0).val + 1)) (shift 1 ω) := by
        rw [pay, pathPay, initialWord_tail]
        have h0 : initialWord (N + 1) ω 0 = ω 0 := rfl
        rw [h0]
        simp [alive, move, pay]
      rw [hpay]
      calc
        ENNReal.ofReal (1 + pay k (fun _ => 1) N (children k ((ω 0).val + 1)) (shift 1 ω))
            ≤ 1 + ENNReal.ofReal (pay k (fun _ => 1) N (children k ((ω 0).val + 1)) (shift 1 ω)) := by
              simpa using ENNReal.ofReal_add_le (p := (1 : ℝ))
        _ ≤ 1 + ⨆ r, ENNReal.ofReal (pay k (fun _ => 1) r (children k ((ω 0).val + 1)) (shift 1 ω)) := by
              gcongr
              exact le_iSup (fun r => ENNReal.ofReal (pay k (fun _ => 1) r (children k ((ω 0).val + 1)) (shift 1 ω))) N
  · rw [ENNReal.add_iSup]
    refine iSup_le (fun r => ?_)
    refine le_iSup_of_le (r + 1) ?_
    have hpay : pay k (fun _ => 1) (r + 1) 1 ω =
        1 + pay k (fun _ => 1) r (children k ((ω 0).val + 1)) (shift 1 ω) := by
      rw [pay, pathPay, initialWord_tail]
      have h0 : initialWord (r + 1) ω 0 = ω 0 := rfl
      rw [h0]
      simp [alive, move, pay]
    have hnonneg : 0 ≤ pay k (fun _ => 1) r (children k ((ω 0).val + 1)) (shift 1 ω) := by
      rw [pay_eq_sum]
      refine Finset.sum_nonneg (fun t _ => ?_)
      by_cases h0 : remaining k t (children k ((ω 0).val + 1)) (initialWord t (shift 1 ω)) = 0 <;>
        simp [alive, h0]
    rw [hpay, ENNReal.ofReal_add zero_le_one hnonneg]
    simp

/-- Expected lifetime is additive in the initial counter when `law n (terminates k 1) = 1`. -/
lemma lintegral_lifetime_add {n : ℕ} (hn : 0 < n) (k s₁ s₂ : ℕ)
    (hterm : law n (terminates k 1) = 1) :
    ∫⁻ ω, lifetime k (s₁ + s₂) ω ∂law n =
      (∫⁻ ω, lifetime k s₁ ω ∂law n) + ∫⁻ ω, lifetime k s₂ ω ∂law n := by
  classical
  have := law_isProbabilityMeasure hn
  have hterm1 : law n (terminates k s₁) = 1 := by
    rw [law_terminates_pow hn k s₁, hterm, one_pow]
  have hcompl : law n (terminates k s₁)ᶜ = 0 := by
    rw [measure_compl (measurableSet_terminates k s₁) (measure_ne_top _ _), measure_univ, hterm1,
      tsub_self]
  have hrestrict : ∀ {g : (ℕ → Fin n) → ℝ≥0∞},
      ∫⁻ ω, g ω ∂law n = ∫⁻ ω in terminates k s₁, g ω ∂law n := fun {g} => by
    have h := lintegral_add_compl (μ := law n) g (measurableSet_terminates k s₁)
    rw [setLIntegral_measure_zero _ _ hcompl, add_zero] at h
    exact h.symm
  rw [hrestrict (g := lifetime k (s₁ + s₂)), hrestrict (g := lifetime k s₁),
    terminates_eq_iUnion_hitAt, lintegral_iUnion (fun m => measurableSet_hitAt k m s₁)
      (hitAt_pairwise_disjoint k s₁),
    lintegral_iUnion (fun m => measurableSet_hitAt k m s₁) (hitAt_pairwise_disjoint k s₁)]
  have hterm_m : ∀ m : ℕ,
      ∫⁻ ω in hitAt k m s₁, lifetime k (s₁ + s₂) ω ∂law n =
        (∫⁻ ω in hitAt k m s₁, lifetime k s₁ ω ∂law n) +
          law n (hitAt k m s₁) * ∫⁻ ω, lifetime k s₂ ω ∂law n := fun m => by
    have hcongr1 : Set.EqOn (lifetime (n := n) k (s₁ + s₂))
        (fun ω => (m : ℝ≥0∞) + lifetime k s₂ (shift m ω)) (hitAt k m s₁) :=
      fun _ hω => lifetime_add_of_hitAt hω
    have hcongr2 : Set.EqOn (lifetime (n := n) k s₁) (fun _ => (m : ℝ≥0∞)) (hitAt k m s₁) :=
      fun _ hω => lifetime_eq_of_hitAt hω
    rw [setLIntegral_congr_fun (measurableSet_hitAt k m s₁) hcongr1,
      setLIntegral_congr_fun (measurableSet_hitAt k m s₁) hcongr2,
      lintegral_add_left measurable_const]
    congr 1
    -- Split `hitAt k m s₁` into finite union of prefix cylinders `{ω | initialWord m ω = w}`
    have hdecomp : hitAt (n := n) k m s₁ =
        ⋃ w ∈ (Finset.univ.filter (fun w : Word n m => w ∈ hitAtWord k m s₁)),
          {ω | initialWord m ω = w} := by
      ext ω; simp [mem_hitAt_iff]
    rw [hdecomp, lintegral_biUnion_finset, measure_biUnion_finset]
    · simp_rw [setLIntegral_prefix_shift hn m _ (measurable_lifetime k s₂),
        law_prefix_eq hn m, ← Finset.sum_mul]
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    · intro w _; exact measurableSet_initialWord_eq m w
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    · intro w _; exact measurableSet_initialWord_eq m w
  simp_rw [hterm_m, ENNReal.tsum_add, ENNReal.tsum_mul_right]
  congr 1
  have hsum_meas : ∑' m : ℕ, law n (hitAt k m s₁) = 1 := by
    rw [← measure_iUnion (hitAt_pairwise_disjoint k s₁) (fun m => measurableSet_hitAt k m s₁),
      ← terminates_eq_iUnion_hitAt, hterm1]
  rw [hsum_meas, one_mul]

lemma lintegral_lifetime_mul {n : ℕ} (hn : 0 < n) (k s : ℕ)
    (hterm : law n (terminates k 1) = 1) :
    ∫⁻ ω, lifetime k s ω ∂law n = (s : ℝ≥0∞) * ∫⁻ ω, lifetime k 1 ω ∂law n := by
  induction s with
  | zero =>
    have h0 : ∀ ω : ℕ → Fin n, lifetime k 0 ω = 0 := fun ω => by
      simp [lifetime, pay, pathPay_zero]
    simp [h0]
  | succ s ih =>
    rw [lintegral_lifetime_add hn k s 1 hterm, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Theorem (1e): Expected lifetime is `⊤` whenever `1 ≤ k < n`. -/
lemma lintegral_lifetime_eq_top {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∫⁻ ω, lifetime k 1 ω ∂law n = ⊤ := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn.le
  have := law_isProbabilityMeasure hn
  by_cases hcrit : k = n - 1
  · -- Critical case `k = n - 1`: `L(1) = 1 + (1/n) L(n) = 1 + L(1)`, hence `L(1) = ⊤`.
    have hterm_real : (law n).real (terminates k 1) = 1 :=
      (real_terminates_eq_one_iff hk hkn.le).2 (by omega)
    have hterm : law n (terminates k 1) = 1 := by
      have hne := measure_ne_top (law n) (terminates k 1)
      rw [Measure.real] at hterm_real
      simpa using (ENNReal.toReal_eq_one_iff _).1 hterm_real
    have hL_eq : ∫⁻ ω, lifetime k 1 ω ∂law n = 1 + ∫⁻ ω, lifetime k 1 ω ∂law n := by
      have huniv : (Set.univ : Set (ℕ → Fin n)) = ⋃ w : Word n 1, {ω | initialWord 1 ω = w} := by
        ext ω; simp
      calc
        ∫⁻ ω, lifetime k 1 ω ∂law n
            = ∫⁻ ω, (1 + lifetime k (children k ((ω 0).val + 1)) (shift 1 ω)) ∂law n := by
              congr 1; funext ω; exact lifetime_one_step k ω
        _ = 1 + ∫⁻ ω, lifetime k (children k ((ω 0).val + 1)) (shift 1 ω) ∂law n := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = 1 + ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ *
              ∫⁻ ω, lifetime k (children k ((w 0).val + 1)) ω ∂law n := by
              congr 1
              rw [← setLIntegral_univ, huniv, lintegral_iUnion]
              · simp_rw [tsum_fintype]
                refine Finset.sum_congr rfl (fun w _ => ?_)
                have hcongr : Set.EqOn
                    (fun ω => lifetime k (children k ((ω 0).val + 1)) (shift 1 ω))
                    (fun ω => lifetime k (children k ((w 0).val + 1)) (shift 1 ω))
                    {ω | initialWord 1 ω = w} := by
                  intro ω hω; change initialWord 1 ω = w at hω; dsimp only
                  have h0 : ω 0 = w 0 := congrFun hω 0
                  rw [h0]
                rw [setLIntegral_congr_fun (measurableSet_initialWord_eq 1 w) hcongr,
                  setLIntegral_prefix_shift hn 1 w (measurable_lifetime k _), pow_one]
              · intro w; exact measurableSet_initialWord_eq 1 w
              · intro w₁ w₂ hne
                rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
        _ = 1 + ∫⁻ ω, lifetime k 1 ω ∂law n := by
              congr 1
              have hmul : ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ *
                    ∫⁻ ω, lifetime k (children k ((w 0).val + 1)) ω ∂law n =
                  ∑ w : Word n 1, (n : ℝ≥0∞)⁻¹ *
                    ((children k ((w 0).val + 1) : ℝ≥0∞) * ∫⁻ ω, lifetime k 1 ω ∂law n) := by
                refine Finset.sum_congr rfl (fun w _ => ?_)
                rw [lintegral_lifetime_mul hn k _ hterm]
              rw [hmul]
              let wmax : Word n 1 := fun _ => ⟨n - 1, by omega⟩
              rw [Finset.sum_eq_single wmax]
              · have hchild : children k ((wmax 0).val + 1) = n := by
                  have hval : (wmax 0).val + 1 = n := by
                    change n - 1 + 1 = n
                    omega
                  rw [hval, children, if_neg (by omega)]
                rw [hchild, ← mul_assoc,
                  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n),
                  one_mul]
              · intro w _ hne
                have hlt : (w 0).val < n - 1 := by
                  by_contra hge
                  apply hne
                  funext i; fin_cases i
                  apply Fin.ext
                  change (w 0).val = n - 1
                  omega
                have hchild : children k ((w 0).val + 1) = 0 := by
                  simp [children, hcrit]; omega
                simp [hchild]
              · intro hnot; exact absurd (Finset.mem_univ wmax) hnot
    by_contra hne_top
    have htoReal := congrArg ENNReal.toReal hL_eq
    rw [ENNReal.toReal_add ENNReal.one_ne_top hne_top, ENNReal.toReal_one] at htoReal
    linarith
  · -- Supercritical case `k < n - 1`: `(terminates k 1)ᶜ` has positive measure where `lifetime = ⊤`.
    have hlt1 : (law n).real (terminates k 1) < 1 := by
      have hle : (law n).real (terminates k 1) ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [measure_univ] using prob_le_one)
      have hne : (law n).real (terminates k 1) ≠ 1 := by
        intro h1; have := (real_terminates_eq_one_iff hk hkn.le).1 h1; omega
      exact lt_of_le_of_ne hle hne
    have hpos_compl : 0 < law n (terminates k 1)ᶜ := by
      rw [measure_compl (measurableSet_terminates k 1) (measure_ne_top _ _), measure_univ]
      apply tsub_pos_of_lt
      have hne_top := measure_ne_top (law n) (terminates k 1)
      rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hlt1
    have hle : ⊤ ≤ ∫⁻ ω, lifetime k 1 ω ∂law n := by
      calc
        ⊤ = ⊤ * law n (terminates k 1)ᶜ := (ENNReal.top_mul hpos_compl.ne').symm
        _ = ∫⁻ _ in (terminates k 1)ᶜ, (⊤ : ℝ≥0∞) ∂law n := by rw [setLIntegral_const]
        _ = ∫⁻ ω in (terminates k 1)ᶜ, lifetime k 1 ω ∂law n := by
              refine setLIntegral_congr_fun (measurableSet_terminates k 1).compl (fun ω hω => ?_)
              exact (lifetime_eq_top_of_not_terminates hω).symm
        _ ≤ ∫⁻ ω, lifetime k 1 ω ∂law n := setLIntegral_le_lintegral _ _
    exact le_antisymm le_top hle

/-! ### Section 4: Finite-Horizon Expectation, Drift, and Threshold -/

lemma sum_score_eq {n k : ℕ} (hkn : k ≤ n) :
    ∑ x : Fin n, score k x = (2 * (k : ℝ) * (k + 1) - (n : ℝ) * (n + 1)) / 2 := by
  have h1 : ∑ x : Fin n, score k x = ∑ j ∈ Finset.Icc 1 n, gain k j := by
    refine Finset.sum_nbij (fun x => x.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x₁ _ x₂ _ h; dsimp only at h; ext; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  rw [h1]
  have hunion : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Ioc k n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k n) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj1 hj2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hsum_Icc : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast; ring
  have hleft : ∑ j ∈ Finset.Icc 1 k, gain k j = (k : ℝ) * (k + 1) / 2 := by
    rw [← hsum_Icc k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_Icc] at hj
    simp [gain, hj.2]
  have hright : ∑ j ∈ Finset.Ioc k n, gain k j =
      -((n : ℝ) * (n + 1) / 2 - (k : ℝ) * (k + 1) / 2) := by
    have hpos_right : ∑ j ∈ Finset.Ioc k n, (j : ℝ) =
        (n : ℝ) * (n + 1) / 2 - (k : ℝ) * (k + 1) / 2 := by
      have htot := hsum_Icc n
      rw [hunion, Finset.sum_union hdisj, hsum_Icc k] at htot
      linarith
    rw [← hpos_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_Ioc] at hj
    have hnot : ¬ j ≤ k := by omega
    simp [gain, hnot]
  rw [hleft, hright]; ring

lemma integral_score {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∫ ω, score k (ω 0) ∂law n = drift n k := by
  rw [integral_eval_fin hn (score k), sum_score_eq hkn, drift]
  ring

lemma abs_score_le {n : ℕ} (k : ℕ) (x : Fin n) : |score k x| ≤ (n : ℝ) := by
  have hpos : (0 : ℝ) ≤ (x.val : ℝ) + 1 := by positivity
  have hle : (x.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast x.isLt
  by_cases h : x.val + 1 ≤ k
  · simp only [score, gain, if_pos h, Nat.cast_add, Nat.cast_one, abs_of_nonneg hpos]; exact hle
  · simp only [score, gain, if_neg h, Nat.cast_add, Nat.cast_one, abs_neg, abs_of_nonneg hpos]
    exact hle

lemma integrable_score {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Integrable (fun ω : ℕ → Fin n => score k (ω 0)) (law n) := by
  have := law_isProbabilityMeasure hn
  refine Integrable.of_bound
    (show Measurable (fun ω : ℕ → Fin n => score k (ω 0)) from
      (measurable_of_countable (score k)).comp (measurable_pi_apply 0)).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall (fun ω => ?_))
  simpa [Real.norm_eq_abs] using abs_score_le k (ω 0)

lemma integral_pay_eq {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (N : ℕ) :
    ∫ ω, pay k (gain k) N 1 ω ∂law n =
      (∑ t ∈ Finset.range N, (law n).real (emptyAt k t 1)ᶜ) * drift n k := by
  have := law_isProbabilityMeasure hn
  have hpay : (fun ω : ℕ → Fin n => pay k (gain k) N 1 ω) =
      fun ω => ∑ t ∈ Finset.range N,
        alive (remaining k t 1 (initialWord t ω)) * score k ((shift t ω) 0) := by
    funext ω; rw [pay_eq_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [score, shift]
  rw [hpay, integral_finsetSum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [integral_prefix_mul_shift hn t (fun w => alive (remaining k t 1 w))
      (integrable_score hn k), integral_score hn hkn]
    congr 1
    -- Identify `((n : ℝ)⁻¹ ^ t) • ∑ w, alive (remaining k t 1 w)` with `(law n).real (emptyAt k t 1)ᶜ`
    rw [← integral_initialWord hn t (fun w => alive (remaining k t 1 w))]
    have hind : (fun ω : ℕ → Fin n => alive (remaining k t 1 (initialWord t ω))) =
        (emptyAt k t 1)ᶜ.indicator (1 : (ℕ → Fin n) → ℝ) := by
      funext ω
      by_cases h0 : remaining k t 1 (initialWord t ω) = 0
      · have hm : ω ∉ (emptyAt k t 1)ᶜ := by simp [emptyAt, h0]
        simp [alive, h0, hm]
      · have hm : ω ∈ (emptyAt k t 1)ᶜ := by simp [emptyAt, h0]
        simp [alive, h0, hm]
    rw [hind, integral_indicator_one (measurableSet_emptyAt k t 1).compl]
  · intro t _
    refine Integrable.of_bound ?_ (n : ℝ) (Eventually.of_forall (fun ω => ?_))
    · have hm1 : Measurable (fun ω : ℕ → Fin n => alive (remaining k t 1 (initialWord t ω))) :=
        (measurable_of_countable (fun w : Word n t => alive (remaining k t 1 w))).comp
          (measurable_initialWord t)
      have hm2 : Measurable (fun ω : ℕ → Fin n => score k (shift t ω 0)) :=
        (measurable_of_countable (score k)).comp ((measurable_pi_apply 0).comp (measurable_shift t))
      exact (hm1.mul hm2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have ha : |alive (remaining k t 1 (initialWord t ω))| ≤ 1 := by
        by_cases h0 : remaining k t 1 (initialWord t ω) = 0 <;> simp [alive, h0]
      have hs : |score k (shift t ω 0)| ≤ (n : ℝ) := abs_score_le k (shift t ω 0)
      nlinarith [abs_nonneg (score k (shift t ω 0))]

lemma drift_pos_iff_threshold_le {n k : ℕ} (hn : 0 < n) :
    0 < drift n k ↔ threshold n ≤ k := by
  have hnR : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [drift, div_pos_iff_of_pos_right hnR, sub_pos]
  have hnat : (n : ℝ) * ((n : ℝ) + 1) < 2 * (k : ℝ) * ((k : ℝ) + 1) ↔
      n * (n + 1) < 2 * k * (k + 1) := by
    exact_mod_cast Iff.rfl
  rw [hnat]
  unfold threshold
  set m := Nat.sqrt (2 * n * (n + 1) + 1)
  have hm1 : m * m ≤ 2 * n * (n + 1) + 1 := Nat.sqrt_le _
  have hm2 : 2 * n * (n + 1) + 1 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
  have hsq : n * (n + 1) < 2 * k * (k + 1) ↔ 2 * n * (n + 1) + 1 < (2 * k + 1) * (2 * k + 1) := by
    constructor <;> intro h <;> nlinarith
  rw [hsq]
  constructor
  · intro hlt
    have : m < 2 * k + 1 := by nlinarith
    omega
  · intro hle
    have : m + 1 ≤ 2 * k + 1 := by omega
    nlinarith

lemma threshold_bounds {n : ℕ} (hn : 0 < n) : 1 ≤ threshold n ∧ threshold n ≤ n := by
  unfold threshold
  set m := Nat.sqrt (2 * n * (n + 1) + 1)
  have hm1 : m * m ≤ 2 * n * (n + 1) + 1 := Nat.sqrt_le _
  have hm2 : 2 * n * (n + 1) + 1 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
  constructor
  · have : 2 ≤ m := by nlinarith
    omega
  · have : m ≤ 2 * n := by nlinarith
    omega

/-- Theorem (1d): Positive finite-horizon expected payoff iff `threshold n ≤ k`. -/
lemma integral_pay_pos_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) :
    0 < ∫ ω, pay k (gain k) (N + 1) 1 ω ∂law n ↔ threshold n ≤ k := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have := law_isProbabilityMeasure hn
  rw [integral_pay_eq hn hkn (N + 1)]
  have hsum_pos : 0 < ∑ t ∈ Finset.range (N + 1), (law n).real (emptyAt k t 1)ᶜ := by
    have h0_mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.zero_lt_succ N)
    have h0_val : (law n).real (emptyAt k 0 1)ᶜ = 1 := by
      have : emptyAt (n := n) k 0 1 = ∅ := by ext ω; simp [emptyAt, remaining]
      simp [this, Measure.real, measure_univ]
    have hle : (law n).real (emptyAt k 0 1)ᶜ ≤
        ∑ t ∈ Finset.range (N + 1), (law n).real (emptyAt k t 1)ᶜ :=
      Finset.single_le_sum (f := fun t => (law n).real (emptyAt k t 1)ᶜ)
        (fun _ _ => ENNReal.toReal_nonneg) h0_mem
    linarith
  rw [mul_pos_iff_of_pos_left hsum_pos, drift_pos_iff_threshold_le hn]

/-- Part (2) third clause: When `k = n`, the expected payoff is `(n + 1) / 2`. -/
lemma integral_pay_top {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∫ ω, pay n (gain n) (N + 1) 1 ω ∂law n = ((n : ℝ) + 1) / 2 := by
  have := law_isProbabilityMeasure hn
  rw [integral_pay_eq hn le_rfl (N + 1)]
  have hsum : ∑ t ∈ Finset.range (N + 1), (law n).real (emptyAt n t 1)ᶜ = 1 := by
    rw [Finset.sum_eq_single 0]
    · have : emptyAt (n := n) n 0 1 = ∅ := by ext ω; simp [emptyAt, remaining]
      simp [this, Measure.real, measure_univ]
    · intro t _ ht0
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      have : emptyAt (n := n) n (t' + 1) 1 = Set.univ := by
        ext ω
        simp only [emptyAt, Set.mem_ofPred_eq, Set.mem_univ, iff_true, remaining, move, zero_add]
        have hle : (initialWord (t' + 1) ω 0).val + 1 ≤ n := (initialWord (t' + 1) ω 0).isLt
        simp [children, hle, remaining_zero]
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ N)) hnot
  rw [hsum, one_mul, drift]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp
  ring

/-! ### Section 5: Signed Extended Expectation (`1f`) -/

lemma partialSum_zero {n : ℕ} (w : Fin n → ℝ) (ω : ℕ → Fin n) :
    partialSum w 0 ω = 0 := by
  simp [partialSum]

lemma partialSum_succ {n : ℕ} (w : Fin n → ℝ) (N : ℕ) (ω : ℕ → Fin n) :
    partialSum w (N + 1) ω = partialSum w N ω + w (shift N ω 0) := by
  simp only [partialSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, shift, add_zero]

lemma partialSum_add {n : ℕ} (w : Fin n → ℝ) (m r : ℕ) (ω : ℕ → Fin n) :
    partialSum w (m + r) ω = partialSum w m ω + partialSum w r (shift m ω) := by
  induction r with
  | zero => simp [partialSum]
  | succ r ih =>
    rw [← Nat.add_assoc, partialSum_succ, partialSum_succ, ih, add_assoc]
    simp [shift]

lemma partialSum_const_mul {n : ℕ} (c : ℝ) (w : Fin n → ℝ) (N : ℕ) (ω : ℕ → Fin n) :
    partialSum (fun x => c * w x) N ω = c * partialSum w N ω := by
  simp only [partialSum, ← Finset.mul_sum]

lemma abs_partialSum_le {n : ℕ} {w : Fin n → ℝ} {M : ℝ} (hM : ∀ x, |w x| ≤ M)
    (N : ℕ) (ω : ℕ → Fin n) :
    |partialSum w N ω| ≤ M * (N : ℝ) := by
  calc
    |partialSum w N ω|
        ≤ ∑ i : Fin N, |w (ω i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum (fun i _ => hM (ω i))
    _ = M * (N : ℝ) := by simp [mul_comm]

lemma measurableSet_partialSum_le_zero {n : ℕ} (w : Fin n → ℝ) (N : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | partialSum w N ω ≤ 0} := by
  have hmeas : Measurable (fun ω : ℕ → Fin n => partialSum w N ω) := by
    have hfun : (fun ω : ℕ → Fin n => partialSum w N ω) =
        (fun u : Word n N => ∑ i : Fin N, w (u i)) ∘ initialWord N := rfl
    rw [hfun]
    exact (measurable_of_countable _).comp (measurable_initialWord N)
  exact measurableSet_le hmeas measurable_const

/-- Cramér exponential tail bound: if `w : Fin n → ℝ` has strictly positive mean, then there exists
`ρ ∈ (0, 1)` such that `law n {ω | partialSum w N ω ≤ 0} ≤ ENNReal.ofReal (ρ ^ N)` for all `N`. -/
lemma exists_cramer_decay {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hmean : 0 < (n : ℝ)⁻¹ * ∑ x : Fin n, w x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ N : ℕ, law n {ω | partialSum w N ω ≤ 0} ≤ ENNReal.ofReal (ρ ^ N) := by
  have := law_isProbabilityMeasure hn
  let φ : ℝ → ℝ := fun t => (n : ℝ)⁻¹ * ∑ x : Fin n, Real.exp (-t * w x)
  have hφ0 : φ 0 = 1 := by
    simp only [φ, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')
  have hderiv : HasDerivAt φ (-((n : ℝ)⁻¹ * ∑ x : Fin n, w x)) 0 := by
    have hterm : ∀ x : Fin n, HasDerivAt (fun t : ℝ => Real.exp (-t * w x)) (-w x) 0 := fun x => by
      have hlin : HasDerivAt (fun t : ℝ => -t * w x) (-w x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const (w x)
      simpa using hlin.exp
    have hsum : HasDerivAt (fun t : ℝ => ∑ x : Fin n, Real.exp (-t * w x))
        (∑ x : Fin n, -w x) 0 :=
      HasDerivAt.fun_sum (fun x _ => hterm x)
    have hmul := hsum.const_mul (n : ℝ)⁻¹
    simpa [φ, Finset.sum_neg_distrib, mul_neg] using hmul
  have hslope := hderiv.tendsto_slope_zero_right
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ t - φ 0) < 0 := by
    simpa [smul_eq_mul] using hslope.eventually (Iio_mem_nhds (neg_lt_zero.2 hmean))
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨lam, hlam1, hlam_pos⟩ := (hev1.and hev2).exists
  rw [hφ0] at hlam1
  have hρ_lt1 : φ lam < 1 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ lam⁻¹ * (φ lam - 1) := mul_nonneg (inv_nonneg.2 hlam_pos.le) (by linarith)
    linarith
  have hρ_pos : 0 < φ lam := by
    refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) ?_
    refine Finset.sum_pos (fun x _ => Real.exp_pos _) ?_
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨φ lam, hρ_pos, hρ_lt1, fun N => ?_⟩
  -- Prove `∫ ω, exp (-lam * partialSum w N ω) ∂law n = (φ lam) ^ N` by induction on `N`.
  have hexp_int : ∀ m : ℕ, ∫ ω, Real.exp (-lam * partialSum w m ω) ∂law n = (φ lam) ^ m := by
    intro m
    induction m with
    | zero =>
      simp [partialSum_zero]
    | succ m ih =>
      have hsplit : (fun ω : ℕ → Fin n => Real.exp (-lam * partialSum w (m + 1) ω)) =
          fun ω => (fun u : Word n m => Real.exp (-lam * ∑ i : Fin m, w (u i))) (initialWord m ω) *
            (fun v : ℕ → Fin n => Real.exp (-lam * w (v 0))) (shift m ω) := by
        funext ω
        rw [partialSum_succ, mul_add, Real.exp_add]
        rfl
      have hg_int : Integrable (fun ω : ℕ → Fin n => Real.exp (-lam * w (ω 0))) (law n) := by
        let B := ∑ x : Fin n, Real.exp (-lam * w x)
        refine Integrable.of_bound
          (show Measurable (fun ω : ℕ → Fin n => Real.exp (-lam * w (ω 0))) from
            (measurable_of_countable (fun x : Fin n => Real.exp (-lam * w x))).comp
              (measurable_pi_apply 0)).aestronglyMeasurable
          B (Eventually.of_forall (fun ω => ?_))
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Finset.single_le_sum (f := fun x : Fin n => Real.exp (-lam * w x))
          (fun x _ => (Real.exp_pos _).le) (Finset.mem_univ (ω 0))
      rw [hsplit, integral_prefix_mul_shift hn m
        (fun u : Word n m => Real.exp (-lam * ∑ i : Fin m, w (u i))) hg_int,
        ← integral_initialWord hn m,
        integral_eval_fin hn (fun x => Real.exp (-lam * w x))]
      change (∫ ω, Real.exp (-lam * partialSum w m ω) ∂law n) * φ lam = (φ lam) ^ (m + 1)
      rw [ih, pow_succ]
  -- Markov's inequality on `S_N ≤ 0`
  let A : Set (ℕ → Fin n) := {ω | partialSum w N ω ≤ 0}
  have hA_meas : MeasurableSet A := measurableSet_partialSum_le_zero w N
  have hexp_int_N : Integrable (fun ω : ℕ → Fin n => Real.exp (-lam * partialSum w N ω)) (law n) := by
    let B := ∑ u : Word n N, Real.exp (-lam * ∑ i : Fin N, w (u i))
    refine Integrable.of_bound
      (show Measurable (fun ω : ℕ → Fin n => Real.exp (-lam * partialSum w N ω)) from
        (measurable_of_countable (fun u : Word n N => Real.exp (-lam * ∑ i : Fin N, w (u i)))).comp
          (measurable_initialWord N)).aestronglyMeasurable
      B (Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Finset.single_le_sum (f := fun u : Word n N => Real.exp (-lam * ∑ i : Fin N, w (u i)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (initialWord N ω))
  have hle_ind : ∀ ω, A.indicator (1 : (ℕ → Fin n) → ℝ) ω ≤ Real.exp (-lam * partialSum w N ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply]
      have harg : 0 ≤ -lam * partialSum w N ω :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) hω
      exact Real.one_le_exp harg
    · simp only [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hreal_le : (law n).real A ≤ (φ lam) ^ N := by
    rw [← integral_indicator_one hA_meas, ← hexp_int N]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator hA_meas) hexp_int_N hle_ind
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law n) A)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Helper: `∑' m : ℕ, ENNReal.ofReal (M * m * ρ ^ m) < ⊤` for `0 ≤ M` and `0 < ρ < 1`. -/
lemma tsum_mul_geometric_lt_top {M ρ : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' m : ℕ, ENNReal.ofReal (M * (m : ℝ) * ρ ^ m)) < ⊤ := by
  have hsum_base : Summable (fun m : ℕ => (m : ℝ) * ρ ^ m) := by
    have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hsum : Summable (fun m : ℕ => M * (m : ℝ) * ρ ^ m) := by
    simpa [mul_assoc] using hsum_base.mul_left M
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
  exact ENNReal.ofReal_lt_top

/-- Payoff of the stopped game after `firstHit` equals `pay` at `firstHit`, which equals `partialSum` at `firstHit`. -/
lemma pay_eq_partialSum_firstHit_of_hitAt {n : ℕ} {k m : ℕ} {ω : ℕ → Fin n}
    (hω : ω ∈ hitAt k m 1) :
    pay k (gain k) (firstHit k 1 ω) 1 ω = partialSum (score k) m ω := by
  rw [firstHit_eq_of_hitAt hω, pay_eq_partialSum_of_pos k (gain k) m 1 ω hω.2]
  rfl

lemma pay_eq_partialSum_min_firstHit {n : ℕ} {k m : ℕ} {ω : ℕ → Fin n}
    (hω : ω ∈ hitAt k m 1) (N : ℕ) :
    pay k (gain k) N 1 ω = partialSum (score k) (min N m) ω := by
  by_cases hle : N ≤ m
  · rw [min_eq_left hle]
    exact pay_eq_partialSum_of_pos k (gain k) N 1 ω (fun r hr => hω.2 r (lt_of_lt_of_le hr hle))
  · have hmlt : m ≤ N := le_of_not_ge hle
    rw [min_eq_right hmlt]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmlt
    rw [pay_add_time, hω.1]
    have hzero : pay k (gain k) r 0 (shift m ω) = 0 := pathPay_zero k (gain k) r _
    rw [hzero, add_zero]
    exact pay_eq_partialSum_of_pos k (gain k) m 1 ω hω.2

/-- Theorem (1f): Signed extended expectation for `1 ≤ k < n` and `0 < sgn * drift n k`. -/
lemma terminalPart_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {sgn : ℝ}
    (hsgn : 0 < sgn * drift n k) :
    (∫⁻ ω, terminalPart (n := n) k (-sgn) 0 ω ∂law n) < ⊤ ∧
      (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) = ⊤ := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn.le
  have := law_isProbabilityMeasure hn
  let Y : Fin n → ℝ := fun x => sgn * score k x
  let M : ℝ := |sgn| * (n : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hY_bound : ∀ x : Fin n, |Y x| ≤ M := fun x => by
    simp only [Y, M, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_score_le k x) (abs_nonneg sgn)
  have hY_mean : 0 < (n : ℝ)⁻¹ * ∑ x : Fin n, Y x := by
    have heq : (n : ℝ)⁻¹ * ∑ x : Fin n, Y x = sgn * drift n k := by
      simp only [Y, ← Finset.mul_sum]
      rw [sum_score_eq hkn.le, drift]
      ring
    rwa [heq]
  obtain ⟨ρ, hρ0, hρ1, hdecay⟩ := exists_cramer_decay hn hY_mean
  -- Common summable upper bound `C = ∑' m, ENNReal.ofReal (M * m) * law n {partialSum Y m ≤ 0} < ⊤`
  let tailFun : (ℕ → Fin n) → ℝ≥0∞ := fun v =>
    ∑' m : ℕ, ({u : ℕ → Fin n | partialSum Y m u ≤ 0}).indicator
      (fun _ => ENNReal.ofReal (M * (m : ℝ))) v
  have htail_lintegral : ∫⁻ v, tailFun v ∂law n < ⊤ := by
    have hmeas_m : ∀ m : ℕ, Measurable (({u : ℕ → Fin n | partialSum Y m u ≤ 0}).indicator
        (fun _ => ENNReal.ofReal (M * (m : ℝ)))) := fun m =>
      measurable_const.indicator (measurableSet_partialSum_le_zero Y m)
    have heq : ∫⁻ v, tailFun v ∂law n =
        ∑' m : ℕ, ENNReal.ofReal (M * (m : ℝ)) * law n {u | partialSum Y m u ≤ 0} := by
      unfold tailFun
      rw [lintegral_tsum (fun m => (hmeas_m m).aemeasurable)]
      refine tsum_congr (fun m => ?_)
      rw [lintegral_indicator (measurableSet_partialSum_le_zero Y m), setLIntegral_const]
    rw [heq]
    have hle : ∑' m : ℕ, ENNReal.ofReal (M * (m : ℝ)) * law n {u | partialSum Y m u ≤ 0} ≤
        ∑' m : ℕ, ENNReal.ofReal (M * (m : ℝ) * ρ ^ m) := by
      refine ENNReal.tsum_le_tsum (fun m => ?_)
      calc
        ENNReal.ofReal (M * (m : ℝ)) * law n {u | partialSum Y m u ≤ 0}
            ≤ ENNReal.ofReal (M * (m : ℝ)) * ENNReal.ofReal (ρ ^ m) := by
              gcongr; exact hdecay m
        _ = ENNReal.ofReal (M * (m : ℝ) * ρ ^ m) :=
              (ENNReal.ofReal_mul (by positivity)).symm
    exact lt_of_le_of_lt hle (tsum_mul_geometric_lt_top hM_nonneg hρ0.le hρ1)
  constructor
  · -- Part 1: `∫⁻ ω, terminalPart k (-sgn) 0 ω ∂law n < ⊤`
    have hpt : ∀ ω : ℕ → Fin n, terminalPart (n := n) k (-sgn) 0 ω ≤ tailFun ω := fun ω => by
      unfold terminalPart onInfinite
      by_cases hterm : ω ∈ terminates k 1
      · have hnot : ω ∉ (terminates k 1)ᶜ := by simp [hterm]
        rw [if_neg hnot]
        dsimp only
        set m := firstHit k 1 ω
        have hYeq : (-sgn) * partialSum (score k) m ω = -partialSum Y m ω := by
          rw [partialSum_const_mul]; ring
        rw [hYeq]
        by_cases hle0 : partialSum Y m ω ≤ 0
        · have hbound : -partialSum Y m ω ≤ M * (m : ℝ) := by
            have := abs_partialSum_le hY_bound m ω
            linarith [neg_le_abs (partialSum Y m ω)]
          calc
            ENNReal.ofReal (-partialSum Y m ω)
                ≤ ENNReal.ofReal (M * (m : ℝ)) := ENNReal.ofReal_le_ofReal hbound
            _ = ({u : ℕ → Fin n | partialSum Y m u ≤ 0}).indicator
                  (fun _ => ENNReal.ofReal (M * (m : ℝ))) ω := by
                    symm; exact Set.indicator_of_mem (show ω ∈ {u | partialSum Y m u ≤ 0} from hle0) _
            _ ≤ tailFun ω := ENNReal.le_tsum m
        · have hneg : -partialSum Y m ω ≤ 0 := by linarith
          rw [ENNReal.ofReal_of_nonpos hneg]
          exact bot_le
      · have hmem : ω ∈ (terminates k 1)ᶜ := hterm
        rw [if_pos hmem]
        exact bot_le
    exact lt_of_le_of_lt (lintegral_mono hpt) htail_lintegral
  · -- Part 2: `∫⁻ ω, terminalPart k sgn ⊤ ω ∂law n = ⊤`
    by_cases hcrit : k = n - 1
    · -- Critical case: `law n (terminates k 1) = 1`
      have hterm_real : (law n).real (terminates k 1) = 1 :=
        (real_terminates_eq_one_iff hk hkn.le).2 (by omega)
      have hterm : law n (terminates k 1) = 1 := by
        rw [Measure.real] at hterm_real
        simpa using (ENNReal.toReal_eq_one_iff _).1 hterm_real
      have hcompl : law n (terminates k 1)ᶜ = 0 := by
        rw [measure_compl (measurableSet_terminates k 1) (measure_ne_top _ _), measure_univ,
          hterm, tsub_self]
      -- Suppose for contradiction `∫⁻ ω, terminalPart k sgn ⊤ ω ∂law n < ⊤`
      by_contra hne_top
      have hlt_top : ∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n < ⊤ :=
        lt_top_iff_ne_top.2 hne_top
      have hbound_N : ∀ N : ℕ,
          (∫⁻ ω, ENNReal.ofReal (pay k (fun _ => 1) N 1 ω) ∂law n) *
              ENNReal.ofReal (sgn * drift n k) ≤
            (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) + ∫⁻ v, tailFun v ∂law n := by
        intro N
        -- Pointwise inequality on `terminates k 1`:
        have hpt_N : ∀ ω ∈ terminates k 1,
            ENNReal.ofReal (sgn * pay k (gain k) N 1 ω) ≤
              terminalPart (n := n) k sgn ⊤ ω + tailFun (shift N ω) := by
          intro ω hω
          rw [terminates_eq_iUnion_hitAt] at hω
          rcases Set.mem_iUnion.1 hω with ⟨m, hm⟩
          have hfh : firstHit k 1 ω = m := firstHit_eq_of_hitAt hm
          have hnotc : ω ∉ (terminates k 1)ᶜ := by
            simp [terminates_eq_iUnion_hitAt]; exact ⟨m, hm⟩
          have htp : terminalPart (n := n) k sgn ⊤ ω = ENNReal.ofReal (partialSum Y m ω) := by
            unfold terminalPart onInfinite
            rw [if_neg hnotc]
            dsimp only
            rw [hfh, ← partialSum_const_mul]
          rw [htp, pay_eq_partialSum_min_firstHit hm N, ← partialSum_const_mul]
          by_cases hNm : m ≤ N
          · rw [min_eq_right hNm]
            exact le_self_add
          · have hlt : N ≤ m := le_of_not_ge hNm
            rw [min_eq_left hlt]
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
            rw [partialSum_add Y N d ω]
            by_cases hd0 : partialSum Y d (shift N ω) ≤ 0
            · have hbd : -(partialSum Y d (shift N ω)) ≤ M * (d : ℝ) := by
                have := abs_partialSum_le hY_bound d (shift N ω)
                linarith [neg_le_abs (partialSum Y d (shift N ω))]
              have hsplit_le : partialSum Y N ω ≤
                  (partialSum Y N ω + partialSum Y d (shift N ω)) + M * (d : ℝ) := by linarith
              calc
                ENNReal.ofReal (partialSum Y N ω)
                    ≤ ENNReal.ofReal ((partialSum Y N ω + partialSum Y d (shift N ω)) +
                        M * (d : ℝ)) := ENNReal.ofReal_le_ofReal hsplit_le
                _ ≤ ENNReal.ofReal (partialSum Y N ω + partialSum Y d (shift N ω)) +
                      ENNReal.ofReal (M * (d : ℝ)) := ENNReal.ofReal_add_le
                _ ≤ ENNReal.ofReal (partialSum Y N ω + partialSum Y d (shift N ω)) +
                      tailFun (shift N ω) := by
                    gcongr
                    calc
                      ENNReal.ofReal (M * (d : ℝ))
                          = ({u : ℕ → Fin n | partialSum Y d u ≤ 0}).indicator
                              (fun _ => ENNReal.ofReal (M * (d : ℝ))) (shift N ω) := by
                              symm
                              exact Set.indicator_of_mem
                                (show shift N ω ∈ {u | partialSum Y d u ≤ 0} from hd0) _
                      _ ≤ tailFun (shift N ω) := ENNReal.le_tsum d
            · have hle : partialSum Y N ω ≤ partialSum Y N ω + partialSum Y d (shift N ω) := by
                linarith
              exact (ENNReal.ofReal_le_ofReal hle).trans le_self_add
        -- Integrate `hpt_N` over `law n` (remembering `(terminates k 1)ᶜ` has measure 0)
        have htail_shift : ∫⁻ ω, tailFun (shift N ω) ∂law n = ∫⁻ v, tailFun v ∂law n := by
          have hmeas_tail : Measurable tailFun :=
            Measurable.tsum (fun m =>
              measurable_const.indicator (measurableSet_partialSum_le_zero Y m))
          rw [← lintegral_map hmeas_tail (measurable_shift N), law_map_shift hn N]
        have hlint_pay_le : ∫⁻ ω, ENNReal.ofReal (sgn * pay k (gain k) N 1 ω) ∂law n ≤
            (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) + ∫⁻ v, tailFun v ∂law n := by
          have hae : (fun ω => ENNReal.ofReal (sgn * pay k (gain k) N 1 ω)) ≤ᵐ[law n]
              fun ω => terminalPart (n := n) k sgn ⊤ ω + tailFun (shift N ω) := by
            rw [Filter.EventuallyLE, ae_iff]
            refine measure_mono_null (fun ω hω => ?_) hcompl
            simp only [Set.mem_ofPred_eq, not_le] at hω
            intro hmem
            exact (not_le_of_gt hω) (hpt_N ω hmem)
          calc
            ∫⁻ ω, ENNReal.ofReal (sgn * pay k (gain k) N 1 ω) ∂law n
                ≤ ∫⁻ ω, (terminalPart (n := n) k sgn ⊤ ω + tailFun (shift N ω)) ∂law n :=
                  lintegral_mono_ae hae
            _ = (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) +
                  ∫⁻ ω, tailFun (shift N ω) ∂law n := by
                    have hmeas_tail : Measurable tailFun :=
                      Measurable.tsum (fun m =>
                        measurable_const.indicator (measurableSet_partialSum_le_zero Y m))
                    exact lintegral_add_right _ (hmeas_tail.comp (measurable_shift N))
            _ = (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) + ∫⁻ v, tailFun v ∂law n := by
                  rw [htail_shift]
        -- Relate LHS to `∫ ω, sgn * pay k (gain k) N 1 ω ∂law n`
        have hint_pay : Integrable (fun ω => sgn * pay k (gain k) N 1 ω) (law n) := by
          refine Integrable.of_bound
            ((measurable_pay k (gain k) N 1).const_mul sgn).aestronglyMeasurable
            (M * (N : ℝ)) (Eventually.of_forall (fun ω => ?_))
          rw [Real.norm_eq_abs, abs_mul, pay_eq_sum]
          have hsum_le : |∑ t ∈ Finset.range N,
              alive (remaining k t 1 (initialWord t ω)) * gain k ((ω t).val + 1)| ≤
              (n : ℝ) * (N : ℝ) := by
            calc
              |∑ t ∈ Finset.range N,
                  alive (remaining k t 1 (initialWord t ω)) * gain k ((ω t).val + 1)|
                  ≤ ∑ t ∈ Finset.range N,
                      |alive (remaining k t 1 (initialWord t ω)) * gain k ((ω t).val + 1)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t ∈ Finset.range N, (n : ℝ) := by
                    refine Finset.sum_le_sum (fun t _ => ?_)
                    rw [abs_mul]
                    have ha : |alive (remaining k t 1 (initialWord t ω))| ≤ 1 := by
                      by_cases h0 : remaining k t 1 (initialWord t ω) = 0 <;> simp [alive, h0]
                    have hg : |gain k ((ω t).val + 1)| ≤ (n : ℝ) := abs_score_le k (ω t)
                    nlinarith [abs_nonneg (gain k ((ω t).val + 1))]
              _ = (n : ℝ) * (N : ℝ) := by simp [mul_comm]
          have : |sgn| * |∑ t ∈ Finset.range N,
              alive (remaining k t 1 (initialWord t ω)) * gain k ((ω t).val + 1)| ≤
              |sgn| * ((n : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg sgn)
          simpa [M, mul_assoc] using this
        have hint_max : Integrable (fun ω => max (sgn * pay k (gain k) N 1 ω) 0) (law n) :=
          hint_pay.sup (integrable_const 0)
        have hboch_le : ENNReal.ofReal (∫ ω, sgn * pay k (gain k) N 1 ω ∂law n) ≤
            ∫⁻ ω, ENNReal.ofReal (sgn * pay k (gain k) N 1 ω) ∂law n := by
          have hle_max : ∫ ω, sgn * pay k (gain k) N 1 ω ∂law n ≤
              ∫ ω, max (sgn * pay k (gain k) N 1 ω) 0 ∂law n :=
            integral_mono hint_pay hint_max (fun ω => le_max_left _ _)
          calc
            ENNReal.ofReal (∫ ω, sgn * pay k (gain k) N 1 ω ∂law n)
                ≤ ENNReal.ofReal (∫ ω, max (sgn * pay k (gain k) N 1 ω) 0 ∂law n) :=
                  ENNReal.ofReal_le_ofReal hle_max
            _ = ∫⁻ ω, ENNReal.ofReal (max (sgn * pay k (gain k) N 1 ω) 0) ∂law n :=
                  ofReal_integral_eq_lintegral_ofReal hint_max
                    (Eventually.of_forall (fun _ => le_max_right _ _))
            _ = ∫⁻ ω, ENNReal.ofReal (sgn * pay k (gain k) N 1 ω) ∂law n := by
                  congr 1; funext ω; simp
        -- Compute `∫ ω, pay k (fun _ => 1) N 1 ω` and relate to `∫⁻`
        have hpay1_nonneg : ∀ ω : ℕ → Fin n, 0 ≤ pay k (fun _ => 1) N 1 ω := fun ω => by
          rw [pay_eq_sum]
          refine Finset.sum_nonneg (fun t _ => ?_)
          by_cases h0 : remaining k t 1 (initialWord t ω) = 0 <;> simp [alive, h0]
        have hint_pay1 : Integrable (fun ω : ℕ → Fin n => pay k (fun _ => 1) N 1 ω) (law n) := by
          refine Integrable.of_bound (measurable_pay k (fun _ => 1) N 1).aestronglyMeasurable
            (N : ℝ) (Eventually.of_forall (fun ω => ?_))
          rw [Real.norm_eq_abs, abs_of_nonneg (hpay1_nonneg ω), pay_eq_sum]
          calc
            ∑ t ∈ Finset.range N, alive (remaining k t 1 (initialWord t ω)) * 1
                ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun t _ => by
                  by_cases h0 : remaining k t 1 (initialWord t ω) = 0 <;> simp [alive, h0])
            _ = (N : ℝ) := by simp
        have hpay1_eq : ∫ ω, pay k (fun _ => 1) N 1 ω ∂law n =
            ∑ t ∈ Finset.range N, (law n).real (emptyAt k t 1)ᶜ := by
          have hfun : (fun ω : ℕ → Fin n => pay k (fun _ => 1) N 1 ω) =
              fun ω => ∑ t ∈ Finset.range N, (emptyAt k t 1)ᶜ.indicator (1 : (ℕ → Fin n) → ℝ) ω := by
            funext ω; rw [pay_eq_sum]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            by_cases h0 : remaining k t 1 (initialWord t ω) = 0
            · have hm : ω ∉ (emptyAt k t 1)ᶜ := by simp [emptyAt, h0]
              simp [alive, h0, hm]
            · have hm : ω ∈ (emptyAt k t 1)ᶜ := by simp [emptyAt, h0]
              simp [alive, h0, hm]
          have hind_int : ∀ t ∈ Finset.range N,
              Integrable ((emptyAt (n := n) k t 1)ᶜ.indicator (1 : (ℕ → Fin n) → ℝ)) (law n) :=
            fun t _ => (integrable_const (1 : ℝ)).indicator (measurableSet_emptyAt k t 1).compl
          rw [hfun, integral_finsetSum (Finset.range N) hind_int]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          exact integral_indicator_one (measurableSet_emptyAt k t 1).compl
        have hboch_eq : ∫ ω, sgn * pay k (gain k) N 1 ω ∂law n =
            (∫ ω, pay k (fun _ => 1) N 1 ω ∂law n) * (sgn * drift n k) := by
          rw [integral_const_mul, integral_pay_eq hn hkn.le N, hpay1_eq]
          ring
        have hlint_pay1 : ∫⁻ ω, ENNReal.ofReal (pay k (fun _ => 1) N 1 ω) ∂law n =
            ENNReal.ofReal (∫ ω, pay k (fun _ => 1) N 1 ω ∂law n) :=
          (ofReal_integral_eq_lintegral_ofReal hint_pay1 (Eventually.of_forall hpay1_nonneg)).symm
        calc
          (∫⁻ ω, ENNReal.ofReal (pay k (fun _ => 1) N 1 ω) ∂law n) *
              ENNReal.ofReal (sgn * drift n k)
              = ENNReal.ofReal ((∫ ω, pay k (fun _ => 1) N 1 ω ∂law n) * (sgn * drift n k)) := by
                rw [hlint_pay1, ← ENNReal.ofReal_mul (integral_nonneg hpay1_nonneg)]
          _ = ENNReal.ofReal (∫ ω, sgn * pay k (gain k) N 1 ω ∂law n) := by rw [← hboch_eq]
          _ ≤ ∫⁻ ω, ENNReal.ofReal (sgn * pay k (gain k) N 1 ω) ∂law n := hboch_le
          _ ≤ (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) + ∫⁻ v, tailFun v ∂law n := hlint_pay_le
      -- Take `⨆ N` and apply monotone convergence to contradict `∫⁻ lifetime = ⊤`
      have hmono_pay1 : Monotone (fun N (ω : ℕ → Fin n) => ENNReal.ofReal (pay k (fun _ => 1) N 1 ω)) := by
        intro N₁ N₂ hN ω
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pay_eq_sum, pay_eq_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun t _ _ => ?_)
        by_cases h0 : remaining k t 1 (initialWord t ω) = 0 <;> simp [alive, h0]
      have hsup_eq : (⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (pay k (fun _ => 1) N 1 ω) ∂law n) = ⊤ := by
        rw [← lintegral_iSup (fun N => (measurable_pay k (fun _ => 1) N 1).ennreal_ofReal) hmono_pay1]
        exact lintegral_lifetime_eq_top hk hkn
      have hsup_le : (⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (pay k (fun _ => 1) N 1 ω) ∂law n) *
          ENNReal.ofReal (sgn * drift n k) ≤
          (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) + ∫⁻ v, tailFun v ∂law n := by
        rw [ENNReal.iSup_mul]
        exact iSup_le hbound_N
      rw [hsup_eq, ENNReal.top_mul (ENNReal.ofReal_pos.2 hsgn).ne'] at hsup_le
      have hfin_rhs : (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) + ∫⁻ v, tailFun v ∂law n < ⊤ :=
        ENNReal.add_lt_top.2 ⟨hlt_top, htail_lintegral⟩
      exact not_lt_of_ge hsup_le hfin_rhs
    · -- Supercritical case `k < n - 1`: `(terminates k 1)ᶜ` has positive measure where `terminalPart = ⊤`.
      have hlt1 : (law n).real (terminates k 1) < 1 := by
        have hle : (law n).real (terminates k 1) ≤ 1 := by
          rw [Measure.real]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [measure_univ] using prob_le_one)
        have hne : (law n).real (terminates k 1) ≠ 1 := by
          intro h1; have := (real_terminates_eq_one_iff hk hkn.le).1 h1; omega
        exact lt_of_le_of_ne hle hne
      have hpos_compl : 0 < law n (terminates k 1)ᶜ := by
        rw [measure_compl (measurableSet_terminates k 1) (measure_ne_top _ _), measure_univ]
        apply tsub_pos_of_lt
        have hne_top := measure_ne_top (law n) (terminates k 1)
        rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hlt1
      have hle : ⊤ ≤ ∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n := by
        calc
          ⊤ = ⊤ * law n (terminates k 1)ᶜ := (ENNReal.top_mul hpos_compl.ne').symm
          _ = ∫⁻ _ in (terminates k 1)ᶜ, (⊤ : ℝ≥0∞) ∂law n := by rw [setLIntegral_const]
          _ = ∫⁻ ω in (terminates k 1)ᶜ, terminalPart (n := n) k sgn ⊤ ω ∂law n := by
                refine setLIntegral_congr_fun (measurableSet_terminates k 1).compl (fun ω hω => ?_)
                simp [terminalPart, onInfinite, hω]
          _ ≤ ∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n := setLIntegral_le_lintegral _ _
      exact le_antisymm le_top hle

/-! ### Section 6: Zero-Drift Random Walk Oscillations (`1g`) -/

/-- Integrability of any polynomial power of `partialSum w N` (bounded measurable on finite words). -/
lemma integrable_partialSum_pow {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (N p : ℕ) :
    Integrable (fun ω : ℕ → Fin n => (partialSum w N ω) ^ p) (law n) := by
  have := law_isProbabilityMeasure hn
  let f : Word n N → ℝ := fun u => (∑ i : Fin N, w (u i)) ^ p
  let B : ℝ := ∑ u : Word n N, |f u|
  refine Integrable.of_bound
    (show Measurable (fun ω : ℕ → Fin n => (partialSum w N ω) ^ p) from
      (measurable_of_countable f).comp (measurable_initialWord N)).aestronglyMeasurable
    B (Eventually.of_forall (fun ω => ?_))
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun u => |f u|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (initialWord N ω))

lemma integrable_eval_pow {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (p : ℕ) :
    Integrable (fun ω : ℕ → Fin n => (w (ω 0)) ^ p) (law n) := by
  have := law_isProbabilityMeasure hn
  let B : ℝ := ∑ x : Fin n, |(w x) ^ p|
  refine Integrable.of_bound
    (show Measurable (fun ω : ℕ → Fin n => (w (ω 0)) ^ p) from
      (measurable_of_countable (fun x : Fin n => (w x) ^ p)).comp
        (measurable_pi_apply 0)).aestronglyMeasurable
    B (Eventually.of_forall (fun ω => ?_))
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun x => |(w x) ^ p|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (ω 0))

lemma integral_partialSum_zero_mean {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw0 : ∑ x : Fin n, w x = 0) (L : ℕ) :
    ∫ ω, partialSum w L ω ∂law n = 0 := by
  induction L with
  | zero => simp [partialSum_zero]
  | succ L ih =>
    have hsplit : (fun ω : ℕ → Fin n => partialSum w (L + 1) ω) =
        fun ω => partialSum w L ω + w (shift L ω 0) := by
      funext ω; exact partialSum_succ w L ω
    have h1 := integrable_partialSum_pow hn w L 1
    simp only [pow_one] at h1
    have h2 : Integrable (fun ω : ℕ → Fin n => w (shift L ω 0)) (law n) := by
      have hg := integrable_eval_pow hn w 1
      simp only [pow_one] at hg
      exact (integrable_map_measure (by rw [law_map_shift hn L]; exact hg.aestronglyMeasurable)
        (measurable_shift L).aemeasurable).1 (by rwa [law_map_shift hn L])
    rw [hsplit, integral_add h1 h2, ih, zero_add]
    have hshift : ∫ ω, w (shift L ω 0) ∂law n = ∫ ω, w (ω 0) ∂law n := by
      have hmeas : Measurable (fun ω : ℕ → Fin n => w (ω 0)) :=
        (measurable_of_countable w).comp (measurable_pi_apply 0)
      have hmap := integral_map (f := fun ω : ℕ → Fin n => w (ω 0))
        (measurable_shift L).aemeasurable
        (by rw [law_map_shift hn L]; exact hmeas.aestronglyMeasurable)
      rw [law_map_shift hn L] at hmap
      exact hmap.symm
    rw [hshift, integral_eval_fin hn w, hw0, mul_zero]

lemma integral_partialSum_sq {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw0 : ∑ x : Fin n, w x = 0) (L : ℕ) :
    ∫ ω, (partialSum w L ω) ^ 2 ∂law n = (L : ℝ) * ((n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2) := by
  induction L with
  | zero => simp [partialSum_zero]
  | succ L ih =>
    have hsplit : (fun ω : ℕ → Fin n => (partialSum w (L + 1) ω) ^ 2) =
        fun ω => (partialSum w L ω) ^ 2 +
          (2 * partialSum w L ω * w (shift L ω 0) + (w (shift L ω 0)) ^ 2) := by
      funext ω; rw [partialSum_succ]; ring
    have h_s2 := integrable_partialSum_pow hn w L 2
    have h_w2 : Integrable (fun ω : ℕ → Fin n => (w (shift L ω 0)) ^ 2) (law n) := by
      have hg := integrable_eval_pow hn w 2
      exact (integrable_map_measure (by rw [law_map_shift hn L]; exact hg.aestronglyMeasurable)
        (measurable_shift L).aemeasurable).1 (by rwa [law_map_shift hn L])
    have h_cross : Integrable (fun ω : ℕ → Fin n => 2 * partialSum w L ω * w (shift L ω 0)) (law n) := by
      have hB : ∃ B : ℝ, ∀ x : Fin n, |w x| ≤ B := ⟨∑ x : Fin n, |w x|, fun x =>
        Finset.single_le_sum (f := fun y => |w y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
      rcases hB with ⟨B, hB⟩
      have hmeas : Measurable (fun ω : ℕ → Fin n => 2 * partialSum w L ω * w (shift L ω 0)) := by
        have hm1 : Measurable (fun ω : ℕ → Fin n => partialSum w L ω) :=
          (measurable_of_countable (fun u : Word n L => ∑ i : Fin L, w (u i))).comp
            (measurable_initialWord L)
        have hm2 : Measurable (fun ω : ℕ → Fin n => w (shift L ω 0)) :=
          (measurable_of_countable w).comp ((measurable_pi_apply 0).comp (measurable_shift L))
        exact (hm1.const_mul 2).mul hm2
      have := law_isProbabilityMeasure hn
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * (B * (L : ℝ)) * B)
        (Eventually.of_forall (fun ω => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := abs_partialSum_le hB L ω
      have h2 := hB (shift L ω 0)
      nlinarith [abs_nonneg (partialSum w L ω), abs_nonneg (w (shift L ω 0))]
    have h_tail : Integrable (fun ω : ℕ → Fin n =>
        2 * partialSum w L ω * w (shift L ω 0) + (w (shift L ω 0)) ^ 2) (law n) := h_cross.add h_w2
    rw [hsplit, integral_add h_s2 h_tail, integral_add h_cross h_w2, ih]
    have hcross_eq : ∫ ω, 2 * partialSum w L ω * w (shift L ω 0) ∂law n = 0 := by
      have hg := integrable_eval_pow hn w 1
      simp only [pow_one] at hg
      have heq := integral_prefix_mul_shift hn L
        (fun u : Word n L => 2 * ∑ i : Fin L, w (u i)) hg
      rw [integral_eval_fin hn w, hw0, mul_zero, mul_zero] at heq
      exact heq
    have hw2_eq : ∫ ω, (w (shift L ω 0)) ^ 2 ∂law n = (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2 := by
      have hmeas : Measurable (fun ω : ℕ → Fin n => (w (ω 0)) ^ 2) :=
        (measurable_of_countable (fun x => (w x) ^ 2)).comp (measurable_pi_apply 0)
      have hmap := integral_map (f := fun ω : ℕ → Fin n => (w (ω 0)) ^ 2)
        (measurable_shift L).aemeasurable
        (by rw [law_map_shift hn L]; exact hmeas.aestronglyMeasurable)
      rw [law_map_shift hn L] at hmap
      rw [← hmap, integral_eval_fin hn (fun x => (w x) ^ 2)]
    rw [hcross_eq, hw2_eq]
    push_cast; ring

lemma integral_partialSum_pow_four_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw0 : ∑ x : Fin n, w x = 0) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |w x| ≤ B) (L : ℕ) :
    ∫ ω, (partialSum w L ω) ^ 4 ∂law n ≤ 3 * B ^ 4 * (L : ℝ) ^ 2 := by
  have := law_isProbabilityMeasure hn
  have hσ2_le : (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2 ≤ B ^ 2 := by
    have hsum : ∑ x : Fin n, (w x) ^ 2 ≤ (n : ℝ) * B ^ 2 := by
      calc
        ∑ x : Fin n, (w x) ^ 2 ≤ ∑ _x : Fin n, B ^ 2 := Finset.sum_le_sum (fun x _ => by
          rw [← sq_abs (w x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
        _ = (n : ℝ) * B ^ 2 := by simp
    calc
      (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * B ^ 2) := by
        gcongr
      _ = B ^ 2 := by field_simp [Nat.cast_ne_zero.2 hn.ne']
  have hw4_le : (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 4 ≤ B ^ 4 := by
    have hsum : ∑ x : Fin n, (w x) ^ 4 ≤ (n : ℝ) * B ^ 4 := by
      calc
        ∑ x : Fin n, (w x) ^ 4 ≤ ∑ _x : Fin n, B ^ 4 := Finset.sum_le_sum (fun x _ => by
          have : (w x) ^ 4 = |w x| ^ 4 := by rw [← Even.pow_abs (by decide : Even 4)]
          rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 4)
        _ = (n : ℝ) * B ^ 4 := by simp
    calc
      (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 4 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * B ^ 4) := by gcongr
      _ = B ^ 4 := by field_simp [Nat.cast_ne_zero.2 hn.ne']
  induction L with
  | zero => simp [partialSum_zero]
  | succ L ih =>
    have hsplit : (fun ω : ℕ → Fin n => (partialSum w (L + 1) ω) ^ 4) =
        fun ω => (partialSum w L ω) ^ 4 +
          (4 * (partialSum w L ω) ^ 3 * w (shift L ω 0) +
          (6 * (partialSum w L ω) ^ 2 * (w (shift L ω 0)) ^ 2 +
          (4 * partialSum w L ω * (w (shift L ω 0)) ^ 3 + (w (shift L ω 0)) ^ 4))) := by
      funext ω; rw [partialSum_succ]; ring
    have hprod_int : ∀ (c : ℝ) (p q : ℕ),
        Integrable (fun ω : ℕ → Fin n => c * (partialSum w L ω) ^ p * (w (shift L ω 0)) ^ q)
          (law n) := fun c p q => by
      have hm1 : Measurable (fun ω : ℕ → Fin n => (partialSum w L ω) ^ p) :=
        (measurable_of_countable (fun u : Word n L => (∑ i : Fin L, w (u i)) ^ p)).comp
          (measurable_initialWord L)
      have hm2 : Measurable (fun ω : ℕ → Fin n => (w (shift L ω 0)) ^ q) :=
        (measurable_of_countable (fun x : Fin n => (w x) ^ q)).comp
          ((measurable_pi_apply 0).comp (measurable_shift L))
      refine Integrable.of_bound ((hm1.const_mul c).mul hm2).aestronglyMeasurable
        (|c| * (B * (L : ℝ)) ^ p * B ^ q) (Eventually.of_forall (fun ω => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
      have h1 : |partialSum w L ω| ^ p ≤ (B * (L : ℝ)) ^ p :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_partialSum_le hB L ω) p
      have h2 : |w (shift L ω 0)| ^ q ≤ B ^ q :=
        pow_le_pow_left₀ (abs_nonneg _) (hB (shift L ω 0)) q
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) h2
        (pow_nonneg (abs_nonneg _) q) (by positivity)
    have h_s4 := integrable_partialSum_pow hn w L 4
    have h_31 : Integrable (fun ω : ℕ → Fin n => 4 * (partialSum w L ω) ^ 3 * w (shift L ω 0)) (law n) := by
      simpa using hprod_int 4 3 1
    have h_22 := hprod_int 6 2 2
    have h_13 : Integrable (fun ω : ℕ → Fin n => 4 * partialSum w L ω * (w (shift L ω 0)) ^ 3) (law n) := by
      simpa using hprod_int 4 1 3
    have h_w4 : Integrable (fun ω : ℕ → Fin n => (w (shift L ω 0)) ^ 4) (law n) := by
      have hg := integrable_eval_pow hn w 4
      exact (integrable_map_measure (by rw [law_map_shift hn L]; exact hg.aestronglyMeasurable)
        (measurable_shift L).aemeasurable).1 (by rwa [law_map_shift hn L])
    have h_13_w4 : Integrable (fun ω : ℕ → Fin n =>
        4 * partialSum w L ω * (w (shift L ω 0)) ^ 3 + (w (shift L ω 0)) ^ 4) (law n) := h_13.add h_w4
    have h_22_rest : Integrable (fun ω : ℕ → Fin n =>
        6 * (partialSum w L ω) ^ 2 * (w (shift L ω 0)) ^ 2 +
          (4 * partialSum w L ω * (w (shift L ω 0)) ^ 3 + (w (shift L ω 0)) ^ 4)) (law n) :=
      h_22.add h_13_w4
    have h_31_rest : Integrable (fun ω : ℕ → Fin n =>
        4 * (partialSum w L ω) ^ 3 * w (shift L ω 0) +
          (6 * (partialSum w L ω) ^ 2 * (w (shift L ω 0)) ^ 2 +
            (4 * partialSum w L ω * (w (shift L ω 0)) ^ 3 + (w (shift L ω 0)) ^ 4))) (law n) :=
      h_31.add h_22_rest
    rw [hsplit, integral_add h_s4 h_31_rest, integral_add h_31 h_22_rest,
      integral_add h_22 h_13_w4, integral_add h_13 h_w4]
    -- Term 3-1 vanishes because `E[w] = 0`
    have hI31 : ∫ ω, 4 * (partialSum w L ω) ^ 3 * w (shift L ω 0) ∂law n = 0 := by
      have hg := integrable_eval_pow hn w 1
      simp only [pow_one] at hg
      have heq := integral_prefix_mul_shift hn L
        (fun u : Word n L => 4 * (∑ i : Fin L, w (u i)) ^ 3) hg
      rw [integral_eval_fin hn w, hw0, mul_zero, mul_zero] at heq
      exact heq
    -- Term 1-3 vanishes because `E[S_L] = 0`
    have hI13 : ∫ ω, 4 * partialSum w L ω * (w (shift L ω 0)) ^ 3 ∂law n = 0 := by
      have heq := integral_prefix_mul_shift hn L
        (fun u : Word n L => 4 * ∑ i : Fin L, w (u i)) (integrable_eval_pow hn w 3)
      rw [← integral_initialWord hn L] at heq
      have h0 : ∫ ω, (4 : ℝ) * partialSum w L ω ∂law n = 0 := by
        rw [integral_const_mul, integral_partialSum_zero_mean hn hw0 L, mul_zero]
      change ∫ ω, 4 * partialSum w L ω * (w (shift L ω 0)) ^ 3 ∂law n =
        (∫ ω, (4 : ℝ) * partialSum w L ω ∂law n) * ∫ ω, (w (ω 0)) ^ 3 ∂law n at heq
      rw [h0, zero_mul] at heq
      exact heq
    -- Term 2-2 equals `6 * L * σ2^2 ≤ 6 * L * B^4`
    have hI22 : ∫ ω, 6 * (partialSum w L ω) ^ 2 * (w (shift L ω 0)) ^ 2 ∂law n ≤
        6 * B ^ 4 * (L : ℝ) := by
      have heq := integral_prefix_mul_shift hn L
        (fun u : Word n L => 6 * (∑ i : Fin L, w (u i)) ^ 2) (integrable_eval_pow hn w 2)
      rw [← integral_initialWord hn L, integral_eval_fin hn (fun x => (w x) ^ 2)] at heq
      change ∫ ω, 6 * (partialSum w L ω) ^ 2 * (w (shift L ω 0)) ^ 2 ∂law n =
        (∫ ω, (6 : ℝ) * (partialSum w L ω) ^ 2 ∂law n) * ((n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2) at heq
      rw [heq, integral_const_mul, integral_partialSum_sq hn hw0 L]
      have hσ2_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2 := by
        exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hsq : ((n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2) * ((n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2) ≤
          B ^ 4 := by
        have := mul_le_mul hσ2_le hσ2_le hσ2_nn (sq_nonneg B)
        linarith [show B ^ 2 * B ^ 2 = B ^ 4 by ring]
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    -- Term 0-4 is `≤ B^4`
    have hIw4 : ∫ ω, (w (shift L ω 0)) ^ 4 ∂law n ≤ B ^ 4 := by
      have hmeas : Measurable (fun ω : ℕ → Fin n => (w (ω 0)) ^ 4) :=
        (measurable_of_countable (fun x => (w x) ^ 4)).comp (measurable_pi_apply 0)
      have hmap := integral_map (f := fun ω : ℕ → Fin n => (w (ω 0)) ^ 4)
        (measurable_shift L).aemeasurable
        (by rw [law_map_shift hn L]; exact hmeas.aestronglyMeasurable)
      rw [law_map_shift hn L] at hmap
      rw [← hmap, integral_eval_fin hn (fun x => (w x) ^ 4)]
      exact hw4_le
    rw [hI31, hI13]
    push_cast
    nlinarith [pow_nonneg hB0 4]

/-- Uniform positive tail probability for zero-mean non-degenerate i.i.d. sums:
`∃ α > 0, ∃ δ > 0, ∀ L ≥ 1, δ ≤ (law n).real {ω | α * √L ≤ partialSum w L ω}`. -/
lemma exists_uniform_sqrt_tail {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw0 : ∑ x : Fin n, w x = 0) (hw2 : 0 < ∑ x : Fin n, (w x) ^ 2) :
    ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧
      ∀ L : ℕ, 1 ≤ L → δ ≤ (law n).real {ω | α * Real.sqrt (L : ℝ) ≤ partialSum w L ω} := by
  have := law_isProbabilityMeasure hn
  let σ2 : ℝ := (n : ℝ)⁻¹ * ∑ x : Fin n, (w x) ^ 2
  have hσ2 : 0 < σ2 := mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) hw2
  let B : ℝ := 1 + ∑ x : Fin n, |w x|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ x : Fin n, |w x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hB : ∀ x : Fin n, |w x| ≤ B := fun x => by
    have : |w x| ≤ ∑ y : Fin n, |w y| :=
      Finset.single_le_sum (f := fun y => |w y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  let C4 : ℝ := 3 * B ^ 4
  have hC4 : 0 < C4 := by positivity
  let c : ℝ := Real.sqrt (2 * C4 / σ2)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  let α : ℝ := σ2 / (8 * c)
  have hα : 0 < α := by positivity
  let δ : ℝ := α ^ 2 / σ2
  have hδ : 0 < δ := by positivity
  refine ⟨α, δ, hα, hδ, fun L hL => ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hLpos
  let t : ℝ := c * Real.sqrt (L : ℝ)
  have ht : 0 < t := mul_pos hc hsqrtL
  have ht_sq : t ^ 2 = (2 * C4 / σ2) * (L : ℝ) := by
    simp only [t, mul_pow, c]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hLpos.le]
  -- Step 1: `x^2 ≤ t * |x| + x^4 / t^2` gives `E[|S_L|] ≥ 4 * α * √L`.
  have hscalar : ∀ x : ℝ, x ^ 2 ≤ t * |x| + x ^ 4 / t ^ 2 := fun x => by
    by_cases hxt : |x| ≤ t
    · have h1 : x ^ 2 ≤ t * |x| := by
        rw [← sq_abs x, sq]
        exact mul_le_mul_of_nonneg_right hxt (abs_nonneg x)
      have h2 : 0 ≤ x ^ 4 / t ^ 2 := by positivity
      linarith
    · push Not at hxt
      have ht2 : t ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ ht.le hxt.le 2
      have h1 : x ^ 2 ≤ x ^ 4 / t ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ht)]
        have : x ^ 2 * t ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg x)
        linarith [show x ^ 2 * x ^ 2 = x ^ 4 by ring]
      have h2 : 0 ≤ t * |x| := by positivity
      linarith
  have hS1 := integrable_partialSum_pow hn w L 1
  simp only [pow_one] at hS1
  have hS2 := integrable_partialSum_pow hn w L 2
  have hS4 := integrable_partialSum_pow hn w L 4
  have hint_abs : Integrable (fun ω => |partialSum w L ω|) (law n) := hS1.abs
  have hE_sq_le : (L : ℝ) * σ2 ≤
      t * (∫ ω, |partialSum w L ω| ∂law n) + (∫ ω, (partialSum w L ω) ^ 4 ∂law n) / t ^ 2 := by
    rw [← integral_partialSum_sq hn hw0 L, ← integral_const_mul, ← integral_div,
      ← integral_add (hint_abs.const_mul t) (hS4.div_const (t ^ 2))]
    exact integral_mono hS2 ((hint_abs.const_mul t).add (hS4.div_const (t ^ 2)))
      (fun ω => hscalar (partialSum w L ω))
  have hE4_div : (∫ ω, (partialSum w L ω) ^ 4 ∂law n) / t ^ 2 ≤ (L : ℝ) * σ2 / 2 := by
    have h4 := integral_partialSum_pow_four_le hn hw0 hB_pos.le hB L
    calc
      (∫ ω, (partialSum w L ω) ^ 4 ∂law n) / t ^ 2
          ≤ (C4 * (L : ℝ) ^ 2) / ((2 * C4 / σ2) * (L : ℝ)) := by
            rw [ht_sq]; exact div_le_div_of_nonneg_right h4 (by positivity)
      _ = (L : ℝ) * σ2 / 2 := by field_simp [hC4.ne', hσ2.ne', hLpos.ne']
  have hEabs_ge : 4 * α * Real.sqrt (L : ℝ) ≤ ∫ ω, |partialSum w L ω| ∂law n := by
    have h1 : (L : ℝ) * σ2 / 2 ≤ t * ∫ ω, |partialSum w L ω| ∂law n := by linarith
    have h2 : 4 * α * Real.sqrt (L : ℝ) * t = (L : ℝ) * σ2 / 2 := by
      simp only [α, t]
      have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
      field_simp [hc.ne']
      nlinarith [hsq]
    nlinarith [ht]
  -- Step 2: `max x 0 = (|x| + x) / 2` gives `E[max S_L 0] ≥ 2 * α * √L`.
  have hpos_part : ∫ ω, max (partialSum w L ω) 0 ∂law n =
      (∫ ω, |partialSum w L ω| ∂law n) / 2 := by
    have hfun : (fun ω : ℕ → Fin n => max (partialSum w L ω) 0) =
        fun ω => (|partialSum w L ω| + partialSum w L ω) / 2 := by
      funext ω
      by_cases h : 0 ≤ partialSum w L ω
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · push Not at h
        rw [max_eq_right h.le, abs_of_neg h]; ring
    rw [hfun, integral_div, integral_add hint_abs hS1, integral_partialSum_zero_mean hn hw0 L, add_zero]
  have hEpos_ge : 2 * α * Real.sqrt (L : ℝ) ≤ ∫ ω, max (partialSum w L ω) 0 ∂law n := by
    rw [hpos_part]; linarith
  -- Step 3: Split at `A = {ω | α * √L ≤ partialSum w L ω}` and apply elementary AM-GM (`2xy ≤ s x^2 + y^2 / s`).
  let A : Set (ℕ → Fin n) := {ω | α * Real.sqrt (L : ℝ) ≤ partialSum w L ω}
  have hA_meas : MeasurableSet A := by
    have hm : Measurable (fun ω : ℕ → Fin n => partialSum w L ω) :=
      (measurable_of_countable (fun u : Word n L => ∑ i : Fin L, w (u i))).comp
        (measurable_initialWord L)
    exact measurableSet_le measurable_const hm
  have hpos_int : Integrable (fun ω => max (partialSum w L ω) 0) (law n) :=
    hS1.sup (integrable_const 0)
  have hcut_le : ∀ ω, max (partialSum w L ω) 0 ≤
      α * Real.sqrt (L : ℝ) + A.indicator (fun ω => max (partialSum w L ω) 0) ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]; linarith [mul_pos hα hsqrtL]
    · simp only [Set.indicator_of_notMem hω, add_zero]
      have hlt : partialSum w L ω < α * Real.sqrt (L : ℝ) := lt_of_not_ge hω
      exact max_le hlt.le (mul_nonneg hα.le hsqrtL.le)
  have hIntA_ge : α * Real.sqrt (L : ℝ) ≤
      ∫ ω, A.indicator (fun ω => max (partialSum w L ω) 0) ω ∂law n := by
    have hint_rhs : Integrable (fun ω => α * Real.sqrt (L : ℝ) +
        A.indicator (fun ω => max (partialSum w L ω) 0) ω) (law n) :=
      (integrable_const (α * Real.sqrt (L : ℝ))).add (hpos_int.indicator hA_meas)
    have hle := integral_mono hpos_int hint_rhs hcut_le
    rw [integral_add (integrable_const _) (hpos_int.indicator hA_meas), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
    linarith
  let s : ℝ := (L : ℝ) * σ2 / (α * Real.sqrt (L : ℝ))
  have hs : 0 < s := by positivity
  have hAMGM : ∀ ω, 2 * A.indicator (fun ω => max (partialSum w L ω) 0) ω ≤
      s * A.indicator (1 : (ℕ → Fin n) → ℝ) ω + (partialSum w L ω) ^ 2 / s := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hsq_le : (max (partialSum w L ω) 0) ^ 2 ≤ (partialSum w L ω) ^ 2 := by
        by_cases h0 : 0 ≤ partialSum w L ω
        · rw [max_eq_left h0]
        · rw [max_eq_right (le_of_not_ge h0)]; simp [sq_nonneg]
      have hnonneg : 0 ≤ (s - max (partialSum w L ω) 0) ^ 2 := sq_nonneg _
      have hcs : 2 * max (partialSum w L ω) 0 ≤ s + (max (partialSum w L ω) 0) ^ 2 / s := by
        rw [← mul_le_mul_iff_left₀ hs]
        field_simp [hs.ne']
        nlinarith [hnonneg]
      have hdiv : (max (partialSum w L ω) 0) ^ 2 / s ≤ (partialSum w L ω) ^ 2 / s :=
        div_le_div_of_nonneg_right hsq_le hs.le
      linarith
    · simp only [Set.indicator_of_notMem hω, mul_zero, zero_add]
      positivity
  have hint_lhs_amgm : Integrable (fun ω => 2 * A.indicator (fun ω => max (partialSum w L ω) 0) ω) (law n) :=
    (hpos_int.indicator hA_meas).const_mul 2
  have hint_rhs_amgm1 : Integrable (fun ω => s * A.indicator (1 : (ℕ → Fin n) → ℝ) ω) (law n) :=
    ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul s
  have hint_rhs_amgm2 : Integrable (fun ω => (partialSum w L ω) ^ 2 / s) (law n) :=
    hS2.div_const s
  have hint_rhs_amgm : Integrable (fun ω => s * A.indicator (1 : (ℕ → Fin n) → ℝ) ω +
      (partialSum w L ω) ^ 2 / s) (law n) :=
    hint_rhs_amgm1.add hint_rhs_amgm2
  have hAMGM_int := integral_mono hint_lhs_amgm hint_rhs_amgm hAMGM
  rw [integral_const_mul, integral_add hint_rhs_amgm1 hint_rhs_amgm2, integral_const_mul,
    integral_indicator_one hA_meas, integral_div, integral_partialSum_sq hn hw0 L] at hAMGM_int
  have hdiv_s : (L : ℝ) * σ2 / s = α * Real.sqrt (L : ℝ) := by
    simp only [s]; field_simp [hLpos.ne', hσ2.ne', hα.ne', hsqrtL.ne']
  rw [hdiv_s] at hAMGM_int
  have hmul_ge : α * Real.sqrt (L : ℝ) ≤ s * (law n).real A := by linarith
  have hδ_eq : α * Real.sqrt (L : ℝ) / s = δ := by
    simp only [s, δ]
    have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
    field_simp [hLpos.ne', hσ2.ne', hα.ne', hsqrtL.ne']
    nlinarith [hsq]
  rw [← hδ_eq, div_le_iff₀ hs]
  linarith

/-- Factorization of disjoint block events under `law n`. -/
lemma law_block_inter_eq {n : ℕ} (hn : 0 < n) (L : ℕ → ℕ) (S : ℕ → ℕ)
    (_hS0 : S 0 = 0) (hSsucc : ∀ j, S (j + 1) = S j + L j)
    (W : ∀ j, Set (Word n (L j))) (m r : ℕ) :
    law n (⋂ j ∈ Finset.range r, {ω | initialWord (L (m + j)) (shift (S (m + j)) ω) ∈ W (m + j)}) =
      ∏ j ∈ Finset.range r, law n {ω | initialWord (L (m + j)) ω ∈ W (m + j)} := by
  classical
  have := law_isProbabilityMeasure hn
  have hS_mono : ∀ a d, S a ≤ S (a + d) := fun a d => by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hSsucc (a + d)]
      omega
  -- First shift everything left by `S m` using `law_map_shift`.
  suffices hgen : ∀ (m r : ℕ),
      law n (⋂ j ∈ Finset.range r,
          {ω | initialWord (L (m + j)) (shift (S (m + j) - S m) ω) ∈ W (m + j)}) =
        ∏ j ∈ Finset.range r, law n {ω | initialWord (L (m + j)) ω ∈ W (m + j)} by
    have hshift_eq : (⋂ j ∈ Finset.range r,
          {ω : ℕ → Fin n | initialWord (L (m + j)) (shift (S (m + j)) ω) ∈ W (m + j)}) =
        (shift (S m)) ⁻¹' (⋂ j ∈ Finset.range r,
          {ω : ℕ → Fin n | initialWord (L (m + j)) (shift (S (m + j) - S m) ω) ∈ W (m + j)}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, shift_add]
      refine forall₂_congr (fun j _ => ?_)
      rw [Nat.add_sub_of_le (hS_mono m j)]
    have hmeas_inner : MeasurableSet (⋂ j ∈ Finset.range r,
        {ω : ℕ → Fin n | initialWord (L (m + j)) (shift (S (m + j) - S m) ω) ∈ W (m + j)}) := by
      refine MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ => ?_)
      exact ((measurable_initialWord (L (m + j))).comp (measurable_shift _)) MeasurableSet.of_discrete
    rw [hshift_eq, ← Measure.map_apply (measurable_shift (S m)) hmeas_inner, law_map_shift hn (S m)]
    exact hgen m r
  intro m r
  induction r generalizing m with
  | zero => simp [measure_univ]
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have hW_congr : ∀ {a b : ℕ} (hab : a = b) (ω : ℕ → Fin n) (k : ℕ),
        initialWord (L a) (shift k ω) ∈ W a ↔ initialWord (L b) (shift k ω) ∈ W b := by
      rintro a b rfl _ _; exact Iff.rfl
    have hsplit : (⋂ j ∈ Finset.range (r + 1),
          {ω : ℕ → Fin n | initialWord (L (m + j)) (shift (S (m + j) - S m) ω) ∈ W (m + j)}) =
        {ω | initialWord (L m) ω ∈ W m} ∩
          (shift (L m)) ⁻¹' (⋂ j ∈ Finset.range r,
            {ω | initialWord (L ((m + 1) + j)) (shift (S ((m + 1) + j) - S (m + 1)) ω) ∈
              W ((m + 1) + j)}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Finset.mem_range,
        Set.mem_ofPred_eq, shift_add]
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · simpa [Nat.sub_self, shift_zero] using h 0 (Nat.zero_lt_succ r)
        · have hj' := h (j + 1) (Nat.succ_lt_succ hj)
          have hadd : m + (j + 1) = (m + 1) + j := by omega
          have hm1 : S (m + 1) ≤ S ((m + 1) + j) := hS_mono (m + 1) j
          have hm1' : S m + L m ≤ S ((m + 1) + j) := by rwa [hSsucc m] at hm1
          have hsub : L m + (S ((m + 1) + j) - S (m + 1)) = S (m + (j + 1)) - S m := by
            rw [hadd, hSsucc m]; omega
          rw [hsub]
          exact (hW_congr hadd ω _).1 hj'
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa [Nat.sub_self, shift_zero] using h0
        | succ j =>
          have hj' := hrest j (Nat.lt_of_succ_lt_succ hj)
          have hadd : m + (j + 1) = (m + 1) + j := by omega
          have hm1 : S (m + 1) ≤ S ((m + 1) + j) := hS_mono (m + 1) j
          have hm1' : S m + L m ≤ S ((m + 1) + j) := by rwa [hSsucc m] at hm1
          have hsub : L m + (S ((m + 1) + j) - S (m + 1)) = S (m + (j + 1)) - S m := by
            rw [hadd, hSsucc m]; omega
          rw [hsub] at hj'
          exact (hW_congr hadd ω _).2 hj'
    let B : Set (ℕ → Fin n) := ⋂ j ∈ Finset.range r,
      {ω | initialWord (L ((m + 1) + j)) (shift (S ((m + 1) + j) - S (m + 1)) ω) ∈ W ((m + 1) + j)}
    have hB : MeasurableSet B := by
      refine MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ => ?_)
      exact ((measurable_initialWord _).comp (measurable_shift _)) MeasurableSet.of_discrete
    have hdecomp : {ω : ℕ → Fin n | initialWord (L m) ω ∈ W m} ∩ (shift (L m)) ⁻¹' B =
        ⋃ w ∈ (Finset.univ.filter (fun w : Word n (L m) => w ∈ W m)),
          {ω | initialWord (L m) ω = w ∧ shift (L m) ω ∈ B} := by
      ext ω; simp
    have hdecomp1 : {ω : ℕ → Fin n | initialWord (L m) ω ∈ W m} =
        ⋃ w ∈ (Finset.univ.filter (fun w : Word n (L m) => w ∈ W m)),
          {ω | initialWord (L m) ω = w} := by
      ext ω; simp
    rw [hsplit, hdecomp, measure_biUnion_finset]
    · simp_rw [law_prefix_and_shift hn (L m) _ hB, ← Finset.sum_mul]
      have h1 : ∑ w ∈ Finset.univ.filter (fun w : Word n (L m) => w ∈ W m),
            ((n : ℝ≥0∞)⁻¹) ^ (L m) =
          law n {ω | initialWord (L m) ω ∈ W m} := by
        rw [hdecomp1, measure_biUnion_finset]
        · simp_rw [law_prefix_eq hn (L m)]
        · intro w₁ _ w₂ _ hne
          rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
        · intro w _; exact measurableSet_initialWord_eq (L m) w
      rw [h1, ih (m + 1), mul_comm]
      simp only [Nat.add_zero]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hmeas_congr : ∀ {a b : ℕ}, a = b →
          law n {ω | initialWord (L a) ω ∈ W a} = law n {ω | initialWord (L b) ω ∈ W b} := by
        rintro a b rfl; rfl
      exact hmeas_congr (by omega)
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
    · intro w _; exact (measurableSet_initialWord_eq (L m) w).inter ((measurable_shift (L m)) hB)

private noncomputable def blockStart (B α : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockStart B α j + (Nat.ceil (((B * (blockStart B α j : ℝ) + (j : ℝ)) / α) ^ 2) + 1)

/-- Almost surely, a non-degenerate zero-mean i.i.d. random walk exceeds every real bound infinitely often. -/
lemma ae_frequently_ge_of_zero_mean {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw0 : ∑ x : Fin n, w x = 0) (hw2 : 0 < ∑ x : Fin n, (w x) ^ 2) :
    ∀ᵐ ω ∂law n, ∀ M : ℕ, ∃ᶠ N in atTop, (M : ℝ) ≤ partialSum w N ω := by
  have := law_isProbabilityMeasure hn
  obtain ⟨α, δ, hα, hδ, htail⟩ := exists_uniform_sqrt_tail hn hw0 hw2
  let B : ℝ := 1 + ∑ x : Fin n, |w x|
  have hB : ∀ x : Fin n, |w x| ≤ B := fun x => by
    have : |w x| ≤ ∑ y : Fin n, |w y| :=
      Finset.single_le_sum (f := fun y => |w y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  let S : ℕ → ℕ := blockStart B α
  let L : ℕ → ℕ := fun j => Nat.ceil (((B * (S j : ℝ) + (j : ℝ)) / α) ^ 2) + 1
  have hS0 : S 0 = 0 := rfl
  have hSsucc : ∀ j, S (j + 1) = S j + L j := fun _ => rfl
  have hL_ge1 : ∀ j, 1 ≤ L j := fun j => Nat.le_add_left 1 _
  have hS_ge : ∀ j, j ≤ S j := fun j => by
    induction j with
    | zero => simp [S]
    | succ j ih => rw [hSsucc]; have := hL_ge1 j; omega
  have hblock_big : ∀ j, B * (S j : ℝ) + (j : ℝ) ≤ α * Real.sqrt (L j : ℝ) := fun j => by
    have hnn : 0 ≤ (B * (S j : ℝ) + (j : ℝ)) / α := by
      have hB0 : 0 ≤ B := by
        have : 0 ≤ ∑ x : Fin n, |w x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      positivity
    have hceil : ((B * (S j : ℝ) + (j : ℝ)) / α) ^ 2 ≤ (L j : ℝ) := by
      have h1 : ((B * (S j : ℝ) + (j : ℝ)) / α) ^ 2 ≤
          (Nat.ceil (((B * (S j : ℝ) + (j : ℝ)) / α) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (((B * (S j : ℝ) + (j : ℝ)) / α) ^ 2) : ℝ) ≤ (L j : ℝ) := by
        simp only [L, Nat.cast_add, Nat.cast_one]; linarith
      exact h1.trans h2
    have hsqrt := Real.sqrt_le_sqrt hceil
    rw [Real.sqrt_sq hnn] at hsqrt
    rw [div_le_iff₀ hα] at hsqrt
    linarith
  let W : ∀ j, Set (Word n (L j)) := fun j =>
    {u | ∑ i : Fin (L j), w (u i) < α * Real.sqrt (L j : ℝ)}
  let E_compl : ℕ → Set (ℕ → Fin n) := fun j =>
    {ω | initialWord (L j) (shift (S j) ω) ∈ W j}
  -- Each `law n {initialWord (L j) ω ∈ W j} ≤ ENNReal.ofReal (1 - δ)`.
  have h1mδ_lt1 : 1 - δ < 1 := by linarith
  have hW_le : ∀ j, law n {ω | initialWord (L j) ω ∈ W j} ≤ ENNReal.ofReal (1 - δ) := fun j => by
    have hcompl_set : {ω : ℕ → Fin n | initialWord (L j) ω ∈ W j} =
        {ω : ℕ → Fin n | α * Real.sqrt (L j : ℝ) ≤ partialSum w (L j) ω}ᶜ := by
      ext ω; simp [W, partialSum, initialWord]
    have hmeasA : MeasurableSet {ω : ℕ → Fin n | α * Real.sqrt (L j : ℝ) ≤ partialSum w (L j) ω} := by
      have hm : Measurable (fun ω : ℕ → Fin n => partialSum w (L j) ω) :=
        (measurable_of_countable (fun u : Word n (L j) => ∑ i : Fin (L j), w (u i))).comp
          (measurable_initialWord (L j))
      exact measurableSet_le measurable_const hm
    have hreal_compl : (law n).real {ω | initialWord (L j) ω ∈ W j} ≤ 1 - δ := by
      rw [hcompl_set, Measure.real, measure_compl hmeasA (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le (by simpa [measure_univ] using prob_le_one) ENNReal.one_ne_top,
        ENNReal.toReal_one]
      have hge := htail (L j) (hL_ge1 j)
      rw [Measure.real] at hge
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (law n) _)]
    exact ENNReal.ofReal_le_ofReal hreal_compl
  have h1mδ_nn : 0 ≤ 1 - δ := by
    have h0 := hW_le 0
    by_contra hlt
    push Not at hlt
    have hδ1 : δ ≤ 1 := by
      have h := htail (L 0) (hL_ge1 0)
      have hle1 : (law n).real {ω | α * Real.sqrt (L 0 : ℝ) ≤ partialSum w (L 0) ω} ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [measure_univ] using prob_le_one)
      linarith
    linarith
  -- For every `m`, `law n (⋂ j ≥ m, E_compl j) = 0`.
  have hnull_m : ∀ m : ℕ, law n (⋂ j : ℕ, E_compl (m + j)) = 0 := fun m => by
    have hle_r : ∀ r : ℕ, law n (⋂ j : ℕ, E_compl (m + j)) ≤ ENNReal.ofReal ((1 - δ) ^ r) := fun r => by
      have hsub : (⋂ j : ℕ, E_compl (m + j)) ⊆ ⋂ j ∈ Finset.range r, E_compl (m + j) :=
        fun _ hω => Set.mem_biInter (fun j _ => Set.mem_iInter.1 hω j)
      calc
        law n (⋂ j : ℕ, E_compl (m + j))
            ≤ law n (⋂ j ∈ Finset.range r, E_compl (m + j)) := measure_mono hsub
        _ = ∏ j ∈ Finset.range r, law n {ω | initialWord (L (m + j)) ω ∈ W (m + j)} :=
              law_block_inter_eq hn L S hS0 hSsucc W m r
        _ ≤ ∏ _j ∈ Finset.range r, ENNReal.ofReal (1 - δ) :=
              Finset.prod_le_prod' (fun j _ => hW_le (m + j))
        _ = (ENNReal.ofReal (1 - δ)) ^ r := by simp
        _ = ENNReal.ofReal ((1 - δ) ^ r) := (ENNReal.ofReal_pow h1mδ_nn r).symm
    have htend : Tendsto (fun r : ℕ => ENNReal.ofReal ((1 - δ) ^ r)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1mδ_nn h1mδ_lt1)
    exact le_antisymm (ge_of_tendsto' htend hle_r) bot_le
  -- Hence a.e. `ω` avoids `⋃ m, ⋂ j, E_compl (m + j)`, so hits `(E_compl j)ᶜ` for arbitrarily large `j`.
  have hnull_union : law n (⋃ m : ℕ, ⋂ j : ℕ, E_compl (m + j)) = 0 :=
    measure_iUnion_null hnull_m
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hnull_union
  simp only [Set.mem_ofPred_eq, not_forall] at hω
  rcases hω with ⟨M, hnot_freq⟩
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
  rcases hnot_freq with ⟨N0, hN0⟩
  let m := max M N0
  refine Set.mem_iUnion.2 ⟨m, Set.mem_iInter.2 (fun j => ?_)⟩
  by_contra hnot
  simp only [E_compl, W, Set.mem_ofPred_eq, not_lt] at hnot
  have hpartial : (m + j : ℝ) ≤ partialSum w (S (m + j + 1)) ω := by
    rw [hSsucc (m + j), partialSum_add w (S (m + j)) (L (m + j)) ω]
    have hlow : -(B * (S (m + j) : ℝ)) ≤ partialSum w (S (m + j)) ω := by
      linarith [neg_abs_le (partialSum w (S (m + j)) ω), abs_partialSum_le hB (S (m + j)) ω]
    have hbig := hblock_big (m + j)
    have hnot' : α * Real.sqrt (L (m + j) : ℝ) ≤ partialSum w (L (m + j)) (shift (S (m + j)) ω) :=
      hnot
    push_cast at hbig ⊢
    linarith
  have hge_N0 : N0 ≤ S (m + j + 1) := by
    have := hS_ge (m + j + 1)
    omega
  have hge_M : (M : ℝ) ≤ partialSum w (S (m + j + 1)) ω := by
    have hM_le : (M : ℝ) ≤ (m + j : ℝ) := by exact_mod_cast (by omega : M ≤ m + j)
    linarith
  exact hN0 (S (m + j + 1)) hge_N0 hge_M

/-- Theorem (1g): When `drift n k = 0`, `partialSum (score k)` oscillates between `⊥` and `⊤` a.s. -/
lemma zero_drift_oscillates {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hdrift : drift n k = 0) :
    ∀ᵐ ω ∂law n,
      let S := fun N => (partialSum (score k) N ω : EReal)
      limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ ¬ ∃ y : EReal, Tendsto S atTop (𝓝 y) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hsum0 : ∑ x : Fin n, score k x = 0 := by
    have h := sum_score_eq hkn
    have hd : 2 * (k : ℝ) * (k + 1) - (n : ℝ) * (n + 1) = 0 := by
      unfold drift at hdrift
      have hnR : (2 : ℝ) * (n : ℝ) ≠ 0 := by positivity
      exact (div_eq_zero_iff.1 hdrift).resolve_right hnR
    linarith
  have hsum2 : 0 < ∑ x : Fin n, (score k x) ^ 2 := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    have h0 : score k ⟨0, hn⟩ = 1 := by simp [score, gain, hk]
    rw [h0]; norm_num
  have hneg0 : ∑ x : Fin n, (-score k x) = 0 := by
    rw [Finset.sum_neg_distrib, hsum0, neg_zero]
  have hneg2 : 0 < ∑ x : Fin n, (-score k x) ^ 2 := by
    simpa [neg_sq] using hsum2
  have hae_pos := ae_frequently_ge_of_zero_mean hn hsum0 hsum2
  have hae_neg := ae_frequently_ge_of_zero_mean hn hneg0 hneg2
  filter_upwards [hae_pos, hae_neg] with ω hpos hneg
  dsimp only
  set S : ℕ → EReal := fun N => (partialSum (score k) N ω : EReal)
  have hlimsup : limsup S atTop = ⊤ := by
    refine eq_top_iff.2 (le_of_forall_lt_imp_le_of_dense (fun a ha => ?_))
    induction a using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      let M : ℕ := Nat.ceil (max r 0)
      have hrM : (r : EReal) ≤ ((M : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 ((le_max_left r 0).trans (Nat.le_ceil (max r 0)))
      have hfreq : ∃ᶠ N in atTop, ((M : ℝ) : EReal) ≤ S N :=
        (hpos M).mono (fun N hN => EReal.coe_le_coe_iff.2 hN)
      exact hrM.trans (le_limsup_of_frequently_le hfreq)
    | top => exact absurd ha (lt_irrefl ⊤)
  have hliminf : liminf S atTop = ⊥ := by
    refine eq_bot_iff.2 (le_of_forall_gt_imp_ge_of_dense (fun a ha => ?_))
    induction a using EReal.rec with
    | bot => exact absurd ha (lt_irrefl ⊥)
    | coe r =>
      let M : ℕ := Nat.ceil (max (-r) 0)
      have hMr : ((-(M : ℝ) : ℝ) : EReal) ≤ (r : EReal) := by
        have h1 : -r ≤ (M : ℝ) := (le_max_left (-r) 0).trans (Nat.le_ceil (max (-r) 0))
        exact EReal.coe_le_coe_iff.2 (by linarith)
      have hfreq : ∃ᶠ N in atTop, S N ≤ ((-(M : ℝ) : ℝ) : EReal) := by
        refine (hneg M).mono (fun N hN => ?_)
        have hneg_sum : partialSum (fun x => -score k x) N ω = -partialSum (score k) N ω := by
          simp [partialSum, Finset.sum_neg_distrib]
        rw [hneg_sum] at hN
        exact EReal.coe_le_coe_iff.2 (by linarith)
      exact (liminf_le_of_frequently_le hfreq).trans hMr
    | top => exact le_top
  refine ⟨hlimsup, hliminf, ?_⟩
  rintro ⟨y, hy⟩
  have h1 : y = ⊤ := hy.limsup_eq.symm.trans hlimsup
  have h2 : y = ⊥ := hy.liminf_eq.symm.trans hliminf
  have : (⊤ : EReal) = ⊥ := h1.symm.trans h2
  exact top_ne_bot this

/-! ### Section 7: Three-Sided Critical Distribution, Divergence, and `finitePositive ↔ k = n` -/

lemma measurable_firstHit {n : ℕ} (k s : ℕ) : Measurable (firstHit (n := n) k s) := by
  unfold firstHit
  exact Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (measurable_lifetime k s))

/-- Stopped payoff for the three-sided critical game (`n = 3, k = 2`) starting from counter `s`. -/
noncomputable def cashS (s : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  pay 2 (gain 2) (firstHit 2 s ω) s ω

lemma cashS_one : cashS 1 = cash (n := 3) 2 := rfl

lemma cashS_zero (ω : ℕ → Fin 3) : cashS 0 ω = 0 := by
  simp [cashS, pay, pathPay_zero]

lemma measurable_cashS (s : ℕ) : Measurable (cashS s) := by
  intro B hB
  have hpre : cashS s ⁻¹' B =
      ⋃ N : ℕ, ({ω : ℕ → Fin 3 | firstHit 2 s ω = N} ∩ {ω | pay 2 (gain 2) N s ω ∈ B}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, cashS]
    constructor
    · intro h; exact ⟨firstHit 2 s ω, rfl, h⟩
    · rintro ⟨N, rfl, h⟩; exact h
  rw [hpre]
  refine MeasurableSet.iUnion (fun N => ?_)
  exact ((measurable_firstHit 2 s) (MeasurableSet.singleton N)).inter
    ((measurable_pay 2 (gain 2) N s) hB)

lemma measurableSet_cash3_eq (r : ℝ) : MeasurableSet {ω : ℕ → Fin 3 | cash (n := 3) 2 ω = r} :=
  (measurable_cashS 1) (MeasurableSet.singleton r)

lemma law3_terminates (s : ℕ) : law 3 (terminates 2 s) = 1 := by
  have h1_real : (law 3).real (terminates 2 1) = 1 :=
    (real_terminates_eq_one_iff (n := 3) (k := 2) (by decide) (by decide)).2 (by decide)
  have h1 : law 3 (terminates 2 1) = 1 := by
    rw [Measure.real] at h1_real
    simpa using (ENNReal.toReal_eq_one_iff _).1 h1_real
  rw [law_terminates_pow (by decide : 0 < 3) 2 s, h1, one_pow]

/-- Face involution on `Fin 3` swapping faces `0 ↔ 1` (payoffs `+1 ↔ +2`) and fixing face `2` (`-3`). -/
def swapFace (x : Fin 3) : Fin 3 :=
  match x with
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

lemma swapFace_invol (x : Fin 3) : swapFace (swapFace x) = x := by
  fin_cases x <;> rfl

lemma swapFace_bijective : Function.Bijective swapFace :=
  Function.Involutive.bijective swapFace_invol

/-- Coordinatewise swap on infinite streams of `Fin 3` rolls. -/
def swapStream (ω : ℕ → Fin 3) : ℕ → Fin 3 := fun i => swapFace (ω i)

lemma measurable_swapStream : Measurable swapStream :=
  measurable_pi_lambda _ (fun i => (measurable_of_countable swapFace).comp (measurable_pi_apply i))

lemma atom3_map_swapFace (t : Set (Fin 3)) : atom 3 (swapFace ⁻¹' t) = atom 3 t := by
  simp only [atom, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  have hbij : Set.BijOn swapFace (swapFace ⁻¹' t) t := by
    refine ⟨fun x hx => hx, fun x _ y _ h => ?_, fun y hy => ⟨swapFace y, ?_, swapFace_invol y⟩⟩
    · exact swapFace_bijective.1 h
    · simpa [Set.mem_preimage, swapFace_invol] using hy
  rw [Set.encard_congr hbij.equiv]

lemma law3_map_swapStream : (law 3).map swapStream = law 3 := by
  refine @Measure.eq_infinitePi ℕ (fun _ => Fin 3) _ (fun _ : ℕ => atom 3)
    (fun _ => atom_isProbabilityMeasure (by decide : 0 < 3)) _ (fun s t ht => ?_)
  have hpi : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply measurable_swapStream hpi]
  have hpre : swapStream ⁻¹' ((s : Set ℕ).pi t) = (s : Set ℕ).pi (fun i => swapFace ⁻¹' t i) := by
    ext ω; simp [swapStream, Set.mem_pi]
  rw [hpre, law, @Measure.infinitePi_pi ℕ (fun _ => Fin 3) _ (fun _ => atom 3)
    (fun _ => atom_isProbabilityMeasure (by decide : 0 < 3))]
  · refine Finset.prod_congr rfl (fun i _ => atom3_map_swapFace (t i))
  · intro i _; exact MeasurableSet.of_discrete

lemma children_swapFace (x : Fin 3) :
    children 2 ((swapFace x).val + 1) = children 2 (x.val + 1) := by
  fin_cases x <;> decide

lemma gain_swapFace_add (x : Fin 3) :
    gain 2 ((swapFace x).val + 1) + gain 2 (x.val + 1) =
      3 * (1 - (children 2 (x.val + 1) : ℝ)) := by
  fin_cases x <;> norm_num [swapFace, gain, children]

lemma remaining_swapStream (N s : ℕ) (ω : ℕ → Fin 3) :
    remaining 2 N s (initialWord N (swapStream ω)) = remaining 2 N s (initialWord N ω) := by
  induction N generalizing s ω with
  | zero => rfl
  | succ N ih =>
    rw [remaining, remaining, initialWord_tail, initialWord_tail]
    have h0a : initialWord (N + 1) (swapStream ω) 0 = swapFace (ω 0) := rfl
    have h0b : initialWord (N + 1) ω 0 = ω 0 := rfl
    rw [h0a, h0b]
    have hmove : move 2 s ((swapFace (ω 0)).val + 1) = move 2 s ((ω 0).val + 1) := by
      cases s with
      | zero => rfl
      | succ s' => simp [move, children_swapFace]
    rw [hmove]
    have hsh : shift 1 (swapStream ω) = swapStream (shift 1 ω) := rfl
    rw [hsh]
    exact ih _ (shift 1 ω)

lemma hitAt_swapStream (m s : ℕ) (ω : ℕ → Fin 3) :
    swapStream ω ∈ hitAt 2 m s ↔ ω ∈ hitAt 2 m s := by
  simp [hitAt, remaining_swapStream]

lemma firstHit_swapStream (s : ℕ) (ω : ℕ → Fin 3) :
    firstHit 2 s (swapStream ω) = firstHit 2 s ω := by
  by_cases hterm : ω ∈ terminates 2 s
  · rw [terminates_eq_iUnion_hitAt] at hterm
    rcases Set.mem_iUnion.1 hterm with ⟨m, hm⟩
    have hm' : swapStream ω ∈ hitAt 2 m s := (hitAt_swapStream m s ω).2 hm
    rw [firstHit_eq_of_hitAt hm', firstHit_eq_of_hitAt hm]
  · have hterm' : swapStream ω ∉ terminates 2 s := by
      intro h; apply hterm
      rw [terminates_eq_iUnion_hitAt] at h ⊢
      rcases Set.mem_iUnion.1 h with ⟨m, hm⟩
      exact Set.mem_iUnion.2 ⟨m, (hitAt_swapStream m s ω).1 hm⟩
    simp [firstHit, lifetime_eq_top_of_not_terminates hterm, lifetime_eq_top_of_not_terminates hterm']

/-- Exact telescoping identity: `pay(swap ω) + pay(ω) = 3 * (s - remaining)`. -/
lemma pay_swapStream_add (N s : ℕ) (ω : ℕ → Fin 3) :
    pay 2 (gain 2) N s (swapStream ω) + pay 2 (gain 2) N s ω =
      3 * ((s : ℝ) - (remaining 2 N s (initialWord N ω) : ℝ)) := by
  induction N generalizing s ω with
  | zero => simp [pay, pathPay, remaining]
  | succ N ih =>
    rw [pay, pay, pathPay, pathPay, remaining, initialWord_tail, initialWord_tail]
    have h0a : initialWord (N + 1) (swapStream ω) 0 = swapFace (ω 0) := rfl
    have h0b : initialWord (N + 1) ω 0 = ω 0 := rfl
    rw [h0a, h0b]
    have hmove : move 2 s ((swapFace (ω 0)).val + 1) = move 2 s ((ω 0).val + 1) := by
      cases s with
      | zero => rfl
      | succ s' => simp [move, children_swapFace]
    rw [hmove]
    have hsh : shift 1 (swapStream ω) = swapStream (shift 1 ω) := rfl
    rw [hsh]
    have hrec := ih (move 2 s ((ω 0).val + 1)) (shift 1 ω)
    simp only [pay] at hrec
    cases s with
    | zero =>
      simp only [alive, ↓reduceIte, zero_mul, zero_add, move, Nat.cast_zero, remaining_zero] at hrec ⊢
      exact hrec
    | succ s' =>
      have halive : alive (s' + 1) = 1 := by simp [alive]
      have hmv : (move 2 (s' + 1) ((ω 0).val + 1) : ℝ) =
          (s' : ℝ) + (children 2 ((ω 0).val + 1) : ℝ) := by
        simp [move]
      rw [halive, one_mul, one_mul]
      have hg := gain_swapFace_add (ω 0)
      push_cast at hmv ⊢
      linarith [hrec, hg, hmv]

lemma cash_swapStream_of_terminates {ω : ℕ → Fin 3} (hω : ω ∈ terminates 2 1) :
    cash (n := 3) 2 (swapStream ω) = 3 - cash (n := 3) 2 ω := by
  rw [terminates_eq_iUnion_hitAt] at hω
  rcases Set.mem_iUnion.1 hω with ⟨m, hm⟩
  have hfh : firstHit 2 1 ω = m := firstHit_eq_of_hitAt hm
  have hfh' : firstHit 2 1 (swapStream ω) = m := by rw [firstHit_swapStream, hfh]
  have hadd := pay_swapStream_add m 1 ω
  rw [hm.1] at hadd
  unfold cash
  rw [hfh, hfh']
  push_cast at hadd
  linarith

lemma real_cash_symm (z : ℤ) :
    (law 3).real {ω | cash (n := 3) 2 ω = ((3 - z : ℤ) : ℝ)} =
      (law 3).real {ω | cash (n := 3) 2 ω = (z : ℝ)} := by
  have h3 : 0 < 3 := by decide
  have := law_isProbabilityMeasure h3
  have hmeas_z : MeasurableSet {ω : ℕ → Fin 3 | cash (n := 3) 2 ω = (z : ℝ)} :=
    measurableSet_cash3_eq (z : ℝ)
  have hcompl : law 3 (terminates 2 1)ᶜ = 0 := by
    rw [measure_compl (measurableSet_terminates 2 1) (measure_ne_top _ _), measure_univ,
      law3_terminates 1, tsub_self]
  have hae : ({ω : ℕ → Fin 3 | cash (n := 3) 2 ω = ((3 - z : ℤ) : ℝ)} : Set (ℕ → Fin 3)) =ᵐ[law 3]
      swapStream ⁻¹' {ω | cash (n := 3) 2 ω = (z : ℝ)} := by
    change ∀ᵐ ω ∂law 3, (ω ∈ {ω | cash (n := 3) 2 ω = ((3 - z : ℤ) : ℝ)}) =
      (ω ∈ swapStream ⁻¹' {ω | cash (n := 3) 2 ω = (z : ℝ)})
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hcompl
    intro hterm
    apply hω
    have hsw := cash_swapStream_of_terminates hterm
    change (cash (n := 3) 2 ω = ((3 - z : ℤ) : ℝ)) = (cash (n := 3) 2 (swapStream ω) = (z : ℝ))
    rw [hsw, propext_iff]
    push_cast
    constructor <;> intro h <;> linarith
  have hmeas_eq : law 3 {ω | cash (n := 3) 2 ω = ((3 - z : ℤ) : ℝ)} =
      law 3 {ω | cash (n := 3) 2 ω = (z : ℝ)} := by
    calc
      law 3 {ω | cash (n := 3) 2 ω = ((3 - z : ℤ) : ℝ)}
          = law 3 (swapStream ⁻¹' {ω | cash (n := 3) 2 ω = (z : ℝ)}) := measure_congr hae
      _ = ((law 3).map swapStream) {ω | cash (n := 3) 2 ω = (z : ℝ)} :=
            (Measure.map_apply measurable_swapStream hmeas_z).symm
      _ = law 3 {ω | cash (n := 3) 2 ω = (z : ℝ)} := by rw [law3_map_swapStream]
  simp only [Measure.real, hmeas_eq]

/-- Complex characteristic function of `cashS s` at angle `θ`. -/
noncomputable def charFunS (s : ℕ) (θ : ℝ) : ℂ :=
  ∫ ω, Complex.exp (((θ * cashS s ω : ℝ) : ℂ) * Complex.I) ∂law 3

lemma integrable_exp_cashS (s : ℕ) (θ : ℝ) :
    Integrable (fun ω : ℕ → Fin 3 => Complex.exp (((θ * cashS s ω : ℝ) : ℂ) * Complex.I)) (law 3) := by
  have := law_isProbabilityMeasure (by decide : 0 < 3)
  have hmeas : Measurable (fun ω : ℕ → Fin 3 =>
      Complex.exp (((θ * cashS s ω : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ((measurable_cashS s).const_mul θ)).mul_const _)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall (fun ω => ?_))
  rw [Complex.norm_exp_ofReal_mul_I]

lemma charFunS_add (s₁ s₂ : ℕ) (θ : ℝ) :
    charFunS (s₁ + s₂) θ = charFunS s₁ θ * charFunS s₂ θ := by
  classical
  have h3 : 0 < 3 := by decide
  have := law_isProbabilityMeasure h3
  have hcompl1 : law 3 (terminates 2 s₁)ᶜ = 0 := by
    rw [measure_compl (measurableSet_terminates 2 s₁) (measure_ne_top _ _), measure_univ,
      law3_terminates s₁, tsub_self]
  have hcompl2 : law 3 (terminates 2 s₂)ᶜ = 0 := by
    rw [measure_compl (measurableSet_terminates 2 s₂) (measure_ne_top _ _), measure_univ,
      law3_terminates s₂, tsub_self]
  let f : ℕ → (ℕ → Fin 3) → ℂ := fun s ω =>
    Complex.exp (((θ * cashS s ω : ℝ) : ℂ) * Complex.I)
  have hrestrict : ∀ (s : ℕ),
      ∫ ω, f s ω ∂law 3 = ∫ ω in terminates 2 s₁, f s ω ∂law 3 := fun s => by
    have h := integral_add_compl (measurableSet_terminates 2 s₁) (integrable_exp_cashS s θ)
    rw [setIntegral_measure_zero _ hcompl1, add_zero] at h
    exact h.symm
  have hterm_m : ∀ m : ℕ,
      ∫ ω in hitAt 2 m s₁, f (s₁ + s₂) ω ∂law 3 =
        (∫ ω in hitAt 2 m s₁, f s₁ ω ∂law 3) * charFunS s₂ θ := fun m => by
    -- Up to a null set (`(shift m)⁻¹ (terminates 2 s₂)ᶜ`), on `hitAt 2 m s₁`,
    -- `cashS (s₁ + s₂) ω = pathPay 2 (gain 2) m s₁ (initialWord m ω) + cashS s₂ (shift m ω)`.
    have hnull_shift : law 3 ((shift m) ⁻¹' (terminates 2 s₂)ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_shift m) (measurableSet_terminates 2 s₂).compl,
        law_map_shift h3 m, hcompl2]
    have hae_m : ∀ᵐ ω ∂(law 3).restrict (hitAt 2 m s₁),
        f (s₁ + s₂) ω =
          Complex.exp (((θ * pathPay 2 (gain 2) m s₁ (initialWord m ω) : ℝ) : ℂ) * Complex.I) *
            f s₂ (shift m ω) := by
      rw [ae_restrict_iff' (measurableSet_hitAt 2 m s₁)]
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) hnull_shift
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
      rcases hω with ⟨hm1, hne⟩
      by_contra hterm2
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hterm2
      apply hne
      rw [terminates_eq_iUnion_hitAt] at hterm2
      rcases Set.mem_iUnion.1 hterm2 with ⟨r, hr⟩
      have hadd_hit : ω ∈ hitAt 2 (m + r) (s₁ + s₂) := hitAt_add_of_mem hm1 hr
      have hcash_eq : cashS (s₁ + s₂) ω =
          pathPay 2 (gain 2) m s₁ (initialWord m ω) + cashS s₂ (shift m ω) := by
        unfold cashS
        rw [firstHit_eq_of_hitAt hadd_hit, firstHit_eq_of_hitAt hr, pay_hitAt_add (gain 2) hm1 hr]
        rfl
      simp only [f, hcash_eq, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [integral_congr_ae hae_m]
    -- Split `hitAt 2 m s₁` into finite prefix cylinders `{ω | initialWord m ω = w}`
    have hdecomp : hitAt (n := 3) 2 m s₁ =
        ⋃ w ∈ (Finset.univ.filter (fun w : Word 3 m => w ∈ hitAtWord 2 m s₁)),
          {ω | initialWord m ω = w} := by
      ext ω; simp [mem_hitAt_iff]
    let g₁ : (ℕ → Fin 3) → ℂ := fun ω =>
      Complex.exp (((θ * pathPay 2 (gain 2) m s₁ (initialWord m ω) : ℝ) : ℂ) * Complex.I)
    have hint_g1 : Integrable (fun ω => g₁ ω * f s₂ (shift m ω)) (law 3) := by
      have hm1 : Measurable g₁ :=
        (measurable_of_countable (fun w : Word 3 m =>
          Complex.exp (((θ * pathPay 2 (gain 2) m s₁ w : ℝ) : ℂ) * Complex.I))).comp
          (measurable_initialWord m)
      have hm2 : Measurable (fun ω => f s₂ (shift m ω)) :=
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp ((measurable_cashS s₂).const_mul θ)).mul_const _)).comp
          (measurable_shift m)
      refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1 (Eventually.of_forall (fun ω => ?_))
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hdecomp, integral_biUnion_finset, integral_biUnion_finset]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have hw_hit : w ∈ hitAtWord 2 m s₁ := (Finset.mem_filter.1 hw).2
      have hcongr_lhs : Set.EqOn (fun ω => g₁ ω * f s₂ (shift m ω))
          (fun ω => Complex.exp (((θ * pathPay 2 (gain 2) m s₁ w : ℝ) : ℂ) * Complex.I) *
            f s₂ (shift m ω)) {ω | initialWord m ω = w} := by
        intro ω hω; change initialWord m ω = w at hω; dsimp only [g₁]; rw [hω]
      have hcongr_rhs : Set.EqOn (f s₁)
          (fun _ => Complex.exp (((θ * pathPay 2 (gain 2) m s₁ w : ℝ) : ℂ) * Complex.I))
          {ω | initialWord m ω = w} := by
        intro ω hω
        change initialWord m ω = w at hω
        have hmem : ω ∈ hitAt 2 m s₁ := by rw [mem_hitAt_iff, hω]; exact hw_hit
        dsimp only [f]
        unfold cashS
        rw [firstHit_eq_of_hitAt hmem, pay, hω]
      rw [setIntegral_congr_fun (measurableSet_initialWord_eq m w) hcongr_lhs,
        setIntegral_congr_fun (measurableSet_initialWord_eq m w) hcongr_rhs,
        integral_const_mul, setIntegral_prefix_shift h3 m w (integrable_exp_cashS s₂ θ).aestronglyMeasurable,
        setIntegral_const, Measure.real, law_prefix_eq h3 m w, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rfl
    · intro w _; exact measurableSet_initialWord_eq m w
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    · intro w _; exact (integrable_exp_cashS s₁ θ).integrableOn
    · intro w _; exact measurableSet_initialWord_eq m w
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    · intro w _; exact hint_g1.integrableOn
  unfold charFunS
  change ∫ ω, f (s₁ + s₂) ω ∂law 3 = (∫ ω, f s₁ ω ∂law 3) * charFunS s₂ θ
  rw [hrestrict (s₁ + s₂), hrestrict s₁, terminates_eq_iUnion_hitAt,
    integral_iUnion (fun m => measurableSet_hitAt 2 m s₁) (hitAt_pairwise_disjoint 2 s₁)
      (integrable_exp_cashS (s₁ + s₂) θ).integrableOn,
    integral_iUnion (fun m => measurableSet_hitAt 2 m s₁) (hitAt_pairwise_disjoint 2 s₁)
      (integrable_exp_cashS s₁ θ).integrableOn]
  rw [tsum_congr hterm_m, tsum_mul_right]

lemma charFunS_three (θ : ℝ) : charFunS 3 θ = (charFunS 1 θ) ^ 3 := by
  have h2 := charFunS_add 1 1 θ
  have h3 := charFunS_add 2 1 θ
  rw [h3, h2]; ring

/-- First-step cubic identity for `charFunS 1 θ`:
`charFunS 1 θ = (1 / 3) * (e^{i θ} + e^{2 i θ} + e^{-3 i θ} * (charFunS 1 θ)^3)`. -/
lemma charFunS_one_cubic (θ : ℝ) :
    3 * charFunS 1 θ =
      Complex.exp (((θ : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-3 * θ : ℝ) : ℂ) * Complex.I) * (charFunS 1 θ) ^ 3 := by
  have h3 : 0 < 3 := by decide
  have := law_isProbabilityMeasure h3
  let f : (ℕ → Fin 3) → ℂ := fun ω => Complex.exp (((θ * cashS 1 ω : ℝ) : ℂ) * Complex.I)
  have huniv : (Set.univ : Set (ℕ → Fin 3)) =
      ⋃ w ∈ (Finset.univ : Finset (Word 3 1)), {ω | initialWord 1 ω = w} := by
    ext ω; simp
  have hsplit : charFunS 1 θ = ∑ w : Word 3 1, ∫ ω in {ω | initialWord 1 ω = w}, f ω ∂law 3 := by
    unfold charFunS
    rw [← setIntegral_univ, huniv, integral_biUnion_finset]
    · intro w _; exact measurableSet_initialWord_eq 1 w
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    · intro w _; exact (integrable_exp_cashS 1 θ).integrableOn
  -- Evaluate the integral on each of the 3 cylinders `w 0 = 0, 1, 2`.
  let w0 : Word 3 1 := fun _ => ⟨0, by decide⟩
  let w1 : Word 3 1 := fun _ => ⟨1, by decide⟩
  let w2 : Word 3 1 := fun _ => ⟨2, by decide⟩
  have hcard : (Finset.univ : Finset (Word 3 1)) = {w0, w1, w2} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    match h0 : w 0 with
    | ⟨0, _⟩ => left; funext i; fin_cases i; exact h0
    | ⟨1, _⟩ => right; left; funext i; fin_cases i; exact h0
    | ⟨2, _⟩ => right; right; funext i; fin_cases i; exact h0
  have hI0 : ∫ ω in {ω | initialWord 1 ω = w0}, f ω ∂law 3 =
      ((3 : ℝ)⁻¹ : ℝ) • Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
    have hcongr : Set.EqOn f (fun _ => Complex.exp (((θ : ℝ) : ℂ) * Complex.I))
        {ω | initialWord 1 ω = w0} := by
      intro ω hω
      change initialWord 1 ω = w0 at hω
      have h0 : ω 0 = ⟨0, by decide⟩ := congrFun hω 0
      have hhit : ω ∈ hitAt 2 1 1 := by
        refine ⟨?_, fun r hr => ?_⟩
        · simp [remaining, initialWord, h0, move, children]
        · have hr0 : r = 0 := by omega
          subst hr0; simp [remaining]
      dsimp only [f]
      have hcash : cashS 1 ω = 1 := by
        unfold cashS
        rw [firstHit_eq_of_hitAt hhit, pay, pathPay]
        simp [initialWord, h0, alive, gain, pathPay]
      rw [hcash, mul_one]
    rw [setIntegral_congr_fun (measurableSet_initialWord_eq 1 w0) hcongr, setIntegral_const,
      Measure.real, law_prefix_eq h3 1 w0, pow_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hI1 : ∫ ω in {ω | initialWord 1 ω = w1}, f ω ∂law 3 =
      ((3 : ℝ)⁻¹ : ℝ) • Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    have hcongr : Set.EqOn f (fun _ => Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
        {ω | initialWord 1 ω = w1} := by
      intro ω hω
      change initialWord 1 ω = w1 at hω
      have h0 : ω 0 = ⟨1, by decide⟩ := congrFun hω 0
      have hhit : ω ∈ hitAt 2 1 1 := by
        refine ⟨?_, fun r hr => ?_⟩
        · simp [remaining, initialWord, h0, move, children]
        · have hr0 : r = 0 := by omega
          subst hr0; simp [remaining]
      dsimp only [f]
      have hcash : cashS 1 ω = 2 := by
        unfold cashS
        rw [firstHit_eq_of_hitAt hhit, pay, pathPay]
        simp [initialWord, h0, alive, gain, pathPay]
      rw [hcash]
      congr 2; push_cast; ring
    rw [setIntegral_congr_fun (measurableSet_initialWord_eq 1 w1) hcongr, setIntegral_const,
      Measure.real, law_prefix_eq h3 1 w1, pow_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hI2 : ∫ ω in {ω | initialWord 1 ω = w2}, f ω ∂law 3 =
      ((3 : ℝ)⁻¹ : ℝ) • (Complex.exp (((-3 * θ : ℝ) : ℂ) * Complex.I) * charFunS 3 θ) := by
    have hcompl3 : law 3 ((shift 1) ⁻¹' (terminates 2 3)ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_shift 1) (measurableSet_terminates 2 3).compl,
        law_map_shift h3 1, measure_compl (measurableSet_terminates 2 3) (measure_ne_top _ _),
        measure_univ, law3_terminates 3, tsub_self]
    have hae2 : ∀ᵐ ω ∂(law 3).restrict {ω | initialWord 1 ω = w2},
        f ω = Complex.exp (((-3 * θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ * cashS 3 (shift 1 ω) : ℝ) : ℂ) * Complex.I) := by
      rw [ae_restrict_iff' (measurableSet_initialWord_eq 1 w2), ae_iff]
      refine measure_mono_null (fun ω hω => ?_) hcompl3
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
      rcases hω with ⟨hw2, hne⟩
      by_contra hterm3
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hterm3
      apply hne
      have h0 : ω 0 = ⟨2, by decide⟩ := congrFun hw2 0
      rw [terminates_eq_iUnion_hitAt] at hterm3
      rcases Set.mem_iUnion.1 hterm3 with ⟨r, hr⟩
      have hhit1 : ω ∈ hitAt 2 (r + 1) 1 := by
        refine ⟨?_, fun t ht => ?_⟩
        · rw [remaining, initialWord_tail]
          have h0' : initialWord (r + 1) ω 0 = ω 0 := rfl
          rw [h0', h0]
          simpa [move, children] using hr.1
        · cases t with
          | zero => simp [remaining]
          | succ t' =>
            rw [remaining, initialWord_tail]
            have h0' : initialWord (t' + 1) ω 0 = ω 0 := rfl
            rw [h0', h0]
            simpa [move, children] using hr.2 t' (Nat.lt_of_succ_lt_succ ht)
      have hcash_eq : cashS 1 ω = -3 + cashS 3 (shift 1 ω) := by
        unfold cashS
        rw [firstHit_eq_of_hitAt hhit1, firstHit_eq_of_hitAt hr, pay, pathPay, initialWord_tail]
        have h0' : initialWord (r + 1) ω 0 = ω 0 := rfl
        rw [h0', h0]
        simp [alive, gain, move, children, pay]
      dsimp only [f]
      rw [hcash_eq, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [integral_congr_ae hae2, integral_const_mul,
      setIntegral_prefix_shift h3 1 w2 (integrable_exp_cashS 3 θ).aestronglyMeasurable,
      pow_one, mul_smul_comm]
    have h3cast : ((3 : ℕ) : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by norm_num
    rw [h3cast]
    rfl
  rw [hcard] at hsplit
  have hne01 : w0 ≠ w1 := by intro h; have := congrFun h 0; simp [w0, w1] at this
  have hne02 : w0 ≠ w2 := by intro h; have := congrFun h 0; simp [w0, w2] at this
  have hne12 : w1 ≠ w2 := by intro h; have := congrFun h 0; simp [w1, w2] at this
  rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12, hI0, hI1, hI2,
    charFunS_three] at hsplit
  conv_lhs => rw [hsplit]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Centered cosine characteristic function `h θ = E[cos(θ (cash 2 - 3/2))]`. -/
noncomputable def cosCharFun (θ : ℝ) : ℝ :=
  ∫ ω, Real.cos (θ * (cash (n := 3) 2 ω - 3 / 2)) ∂law 3

lemma integrable_cos_cash (θ : ℝ) :
    Integrable (fun ω : ℕ → Fin 3 => Real.cos (θ * (cash (n := 3) 2 ω - 3 / 2))) (law 3) := by
  have := law_isProbabilityMeasure (by decide : 0 < 3)
  have hmeas : Measurable (fun ω : ℕ → Fin 3 => Real.cos (θ * (cash (n := 3) 2 ω - 3 / 2))) :=
    Real.continuous_cos.measurable.comp
      (((measurable_cashS 1).sub measurable_const).const_mul θ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall (fun ω => ?_))
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Symmetry via `swapStream` shows `e^{-3iθ/2} charFunS 1 θ = (cosCharFun θ : ℂ)` is real! -/
lemma centered_charFun_eq_cos (θ : ℝ) :
    Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * charFunS 1 θ =
      (cosCharFun θ : ℂ) := by
  have h3 : 0 < 3 := by decide
  have := law_isProbabilityMeasure h3
  have hcompl : law 3 (terminates 2 1)ᶜ = 0 := by
    rw [measure_compl (measurableSet_terminates 2 1) (measure_ne_top _ _), measure_univ,
      law3_terminates 1, tsub_self]
  let gPos : (ℕ → Fin 3) → ℂ := fun ω =>
    Complex.exp (((θ * (cash (n := 3) 2 ω - 3 / 2) : ℝ) : ℂ) * Complex.I)
  let gNeg : (ℕ → Fin 3) → ℂ := fun ω =>
    Complex.exp (((-(θ * (cash (n := 3) 2 ω - 3 / 2)) : ℝ) : ℂ) * Complex.I)
  have hLHS : Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * charFunS 1 θ =
      ∫ ω, gPos ω ∂law 3 := by
    unfold charFunS
    rw [← integral_const_mul]
    congr 1; funext ω
    rw [← Complex.exp_add, cashS_one]
    congr 1; push_cast; ring
  have hswap : ∫ ω, gPos ω ∂law 3 = ∫ ω, gNeg ω ∂law 3 := by
    have hmeas_pos : Measurable gPos :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (((measurable_cashS 1).sub measurable_const).const_mul θ)).mul_const _)
    have hmap := integral_map (f := gPos) measurable_swapStream.aemeasurable
      (by rw [law3_map_swapStream]; exact hmeas_pos.aestronglyMeasurable)
    rw [law3_map_swapStream] at hmap
    rw [hmap]
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hcompl
    intro hterm
    apply hω
    dsimp only [gPos, gNeg]
    rw [cash_swapStream_of_terminates hterm]
    congr 2; push_cast; ring
  have hint_pos : Integrable gPos (law 3) := by
    have hmeas : Measurable gPos :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (((measurable_cashS 1).sub measurable_const).const_mul θ)).mul_const _)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall (fun ω => ?_))
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint_neg : Integrable gNeg (law 3) := by
    have hmeas : Measurable gNeg :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          ((((measurable_cashS 1).sub measurable_const).const_mul θ).neg)).mul_const _)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall (fun ω => ?_))
    rw [Complex.norm_exp_ofReal_mul_I]
  have havg : (2 : ℂ) * (∫ ω, gPos ω ∂law 3) = (2 : ℂ) * (cosCharFun θ : ℂ) := by
    have hsum : (∫ ω, gPos ω ∂law 3) + (∫ ω, gNeg ω ∂law 3) =
        ∫ ω, (2 : ℂ) * ((Real.cos (θ * (cash (n := 3) 2 ω - 3 / 2)) : ℝ) : ℂ) ∂law 3 := by
      rw [← integral_add hint_pos hint_neg]
      congr 1; funext ω
      dsimp only [gPos, gNeg]
      set t : ℝ := θ * (cash (n := 3) 2 ω - 3 / 2)
      rw [Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      have hcos : Complex.cos (t : ℂ) = (Real.cos t : ℂ) := (Complex.ofReal_cos t).symm
      rw [hcos]; ring
    rw [hswap] at hsum ⊢
    have h2 : (2 : ℂ) * ∫ ω, gNeg ω ∂law 3 = (∫ ω, gNeg ω ∂law 3) + ∫ ω, gNeg ω ∂law 3 := by ring
    rw [h2, hsum, integral_const_mul]
    congr 1
    unfold cosCharFun
    exact integral_ofReal
  rw [hLHS]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) havg

lemma cosCharFun_mem_Icc (θ : ℝ) : -1 ≤ cosCharFun θ ∧ cosCharFun θ ≤ 1 := by
  have := law_isProbabilityMeasure (by decide : 0 < 3)
  have hle : |cosCharFun θ| ≤ 1 := by
    calc
      |cosCharFun θ|
          ≤ ∫ ω, |Real.cos (θ * (cash (n := 3) 2 ω - 3 / 2))| ∂law 3 :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ω : ℕ → Fin 3, (1 : ℝ) ∂law 3 :=
            integral_mono (integrable_cos_cash θ).abs (integrable_const 1)
              (fun ω => Real.abs_cos_le_one _)
      _ = 1 := by simp
  exact abs_le.1 hle

lemma cubic_inj_on_Icc {a b : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (heq : 3 * a - a ^ 3 = 3 * b - b ^ 3) : a = b := by
  by_contra hne
  have hfac : (a - b) * ((1 - a ^ 2) + (1 - b ^ 2) + (1 - a * b)) = 0 := by linarith
  have h0 : (1 - a ^ 2) + (1 - b ^ 2) + (1 - a * b) = 0 :=
    (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hne)
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h3 : 0 ≤ 1 - a * b := by nlinarith
  have ha2 : a ^ 2 = 1 := by linarith
  have hb2 : b ^ 2 = 1 := by linarith
  have hab : a * b = 1 := by linarith
  have hsq : (a - b) ^ 2 = 0 := by linarith
  exact hne (sub_eq_zero.1 (sq_eq_zero_iff.1 hsq))

/-- Exact closed form of the centered characteristic function on `[0, π]`:
`cosCharFun θ = 2 * sin (π / 6 - θ / 6)`. -/
lemma cosCharFun_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    cosCharFun θ = 2 * Real.sin (Real.pi / 6 - θ / 6) := by
  -- From `charFunS_one_cubic`, `3 * cosCharFun θ - (cosCharFun θ)^3 = 2 * cos (θ / 2)`.
  have hcub_C : 3 * (cosCharFun θ : ℂ) - (cosCharFun θ : ℂ) ^ 3 =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    rw [← centered_charFun_eq_cos θ]
    have hc := charFunS_one_cubic θ
    have hmul := congrArg (fun z => Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * z) hc
    have h1 : Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((θ : ℝ) : ℂ) * Complex.I) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) =
        ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have ha : (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I + ((θ : ℝ) : ℂ) * Complex.I) =
          ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I + ((2 * θ : ℝ) : ℂ) * Complex.I) =
          ((θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg]
      have hcos : Complex.cos ((θ / 2 : ℝ) : ℂ) = (Real.cos (θ / 2) : ℂ) :=
        (Complex.ofReal_cos (θ / 2)).symm
      rw [hcos]; push_cast; ring
    have h2 : Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-3 * θ : ℝ) : ℂ) * Complex.I) * (charFunS 1 θ) ^ 3) =
        (Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * charFunS 1 θ) ^ 3 := by
      rw [mul_pow, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have h3 : Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * (3 * charFunS 1 θ) =
        3 * (Complex.exp (((-(3 / 2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * charFunS 1 θ) := by ring
    rw [h3, mul_add, h1, h2] at hmul
    linear_combination hmul
  have hcub : 3 * cosCharFun θ - (cosCharFun θ) ^ 3 = 2 * Real.cos (θ / 2) := by
    have := congrArg Complex.re hcub_C
    norm_cast at this
  let u : ℝ := 2 * Real.sin (Real.pi / 6 - θ / 6)
  have hu_cub : 3 * u - u ^ 3 = 2 * Real.cos (θ / 2) := by
    have h3s := Real.sin_three_mul (Real.pi / 6 - θ / 6)
    have harg : 3 * (Real.pi / 6 - θ / 6) = Real.pi / 2 - θ / 2 := by ring
    rw [harg, Real.sin_pi_div_two_sub] at h3s
    dsimp only [u]; linarith
  have hu_Icc : -1 ≤ u ∧ u ≤ 1 := by
    have h0 : 0 ≤ Real.pi / 6 - θ / 6 := by linarith
    have hle : Real.pi / 6 - θ / 6 ≤ Real.pi / 6 := by linarith
    have hsin0 : 0 ≤ Real.sin (Real.pi / 6 - θ / 6) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hsin_le : Real.sin (Real.pi / 6 - θ / 6) ≤ 1 / 2 := by
      calc
        Real.sin (Real.pi / 6 - θ / 6) ≤ Real.sin (Real.pi / 6) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hle
        _ = 1 / 2 := Real.sin_pi_div_six
    dsimp only [u]; constructor <;> linarith
  exact cubic_inj_on_Icc (cosCharFun_mem_Icc θ) hu_Icc (hcub.trans hu_cub.symm)

/-- Every value of `cash (n := 3) 2 ω` is an integer. -/
lemma cash3_exists_int (ω : ℕ → Fin 3) : ∃ z : ℤ, cash (n := 3) 2 ω = (z : ℝ) := by
  have hgen : ∀ (N s : ℕ) (w : Word 3 N), ∃ z : ℤ, pathPay 2 (gain 2) N s w = (z : ℝ) := by
    intro N
    induction N with
    | zero => intro s w; exact ⟨0, by simp [pathPay]⟩
    | succ N ih =>
      intro s w
      obtain ⟨z', hz'⟩ := ih (move 2 s ((w 0).val + 1)) (Fin.tail w)
      rw [pathPay, hz']
      by_cases hs : s = 0
      · subst hs; exact ⟨z', by simp [alive]⟩
      · have halive : alive s = 1 := by simp [alive, hs]
        rw [halive, one_mul]
        have hx : ∃ a : ℤ, gain 2 ((w 0).val + 1) = (a : ℝ) := by
          match hw0 : w 0 with
          | ⟨0, _⟩ => exact ⟨1, by simp [gain]⟩
          | ⟨1, _⟩ => exact ⟨2, by simp [gain]⟩
          | ⟨2, _⟩ => exact ⟨-3, by simp [gain]⟩
        rcases hx with ⟨a, ha⟩
        exact ⟨a + z', by rw [ha]; push_cast; ring⟩
  exact hgen (firstHit 2 1 ω) 1 (initialWord (firstHit 2 1 ω) ω)

/-- `cosCharFun θ` expands as a `tsum` over integer payoffs `m : ℤ`. -/
lemma cosCharFun_eq_tsum (θ : ℝ) :
    cosCharFun θ =
      ∑' m : ℤ, (law 3).real {ω | cash (n := 3) 2 ω = (m : ℝ)} *
        Real.cos (θ * ((m : ℝ) - 3 / 2)) := by
  have huniv : (Set.univ : Set (ℕ → Fin 3)) =
      ⋃ m : ℤ, {ω | cash (n := 3) 2 ω = (m : ℝ)} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact cash3_exists_int ω
  unfold cosCharFun
  rw [← setIntegral_univ, huniv, integral_iUnion]
  · refine tsum_congr (fun m => ?_)
    have hcongr : Set.EqOn (fun ω : ℕ → Fin 3 => Real.cos (θ * (cash (n := 3) 2 ω - 3 / 2)))
        (fun _ => Real.cos (θ * ((m : ℝ) - 3 / 2))) {ω | cash (n := 3) 2 ω = (m : ℝ)} := by
      intro ω hω; change cash (n := 3) 2 ω = (m : ℝ) at hω; dsimp only; rw [hω]
    rw [setIntegral_congr_fun (measurableSet_cash3_eq (m : ℝ)) hcongr,
      setIntegral_const, smul_eq_mul]
  · intro m; exact measurableSet_cash3_eq (m : ℝ)
  · intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have heq : (m₁ : ℝ) = (m₂ : ℝ) := h1.symm.trans h2
    exact hne (Int.cast_injective heq)
  · exact (integrable_cos_cash θ).integrableOn

/-- Orthogonality of `cos ((z - 3/2) θ)` and `cos ((m - 3/2) θ)` on `[0, π]`. -/
lemma integral_cos_half_int_mul (z m : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (((z : ℝ) - 3 / 2) * θ) * Real.cos (((m : ℝ) - 3 / 2) * θ) =
      if m = z ∨ m = 3 - z then Real.pi / 2 else 0 := by
  have hcos_int : ∀ k : ℤ, ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) =
      if k = 0 then Real.pi else 0 := fun k => by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk]
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ))
            (Real.cos ((k : ℝ) * x)) x := fun x _ => by
        have hlin : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (k : ℝ)
        have hs := (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x hlin
        have hd := hs.div_const (k : ℝ)
        simpa [mul_div_cancel_right₀ _ hkR] using hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
      simp [hsin]
  have hprod : (fun θ : ℝ => Real.cos (((z : ℝ) - 3 / 2) * θ) * Real.cos (((m : ℝ) - 3 / 2) * θ)) =
      fun θ => (Real.cos (((m - z : ℤ) : ℝ) * θ) + Real.cos (((m + z - 3 : ℤ) : ℝ) * θ)) / 2 := by
    funext θ
    have hadd := Real.cos_add (((m : ℝ) - 3 / 2) * θ) (((z : ℝ) - 3 / 2) * θ)
    have hsub := Real.cos_sub (((m : ℝ) - 3 / 2) * θ) (((z : ℝ) - 3 / 2) * θ)
    have h1 : ((m : ℝ) - 3 / 2) * θ - ((z : ℝ) - 3 / 2) * θ = ((m - z : ℤ) : ℝ) * θ := by
      push_cast; ring
    have h2 : ((m : ℝ) - 3 / 2) * θ + ((z : ℝ) - 3 / 2) * θ = ((m + z - 3 : ℤ) : ℝ) * θ := by
      push_cast; ring
    rw [h1] at hsub
    rw [h2] at hadd
    linarith
  have hi1 : IntervalIntegrable (fun θ : ℝ => Real.cos (((m - z : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  have hi2 : IntervalIntegrable (fun θ : ℝ => Real.cos (((m + z - 3 : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    hcos_int (m - z), hcos_int (m + z - 3)]
  by_cases h1 : m = z
  · subst h1
    have hne : m + m - 3 ≠ 0 := by omega
    simp [hne]
  · by_cases h2 : m = 3 - z
    · subst h2
      have hne : 3 - z - z ≠ 0 := by omega
      simp [h1, hne]
    · have h1' : m - z ≠ 0 := by omega
      have h2' : m + z - 3 ≠ 0 := by omega
      simp [h1, h2, h1', h2']

/-- Exact trigonometric integral for the RHS of Fourier inversion. -/
lemma integral_sin_sixth_mul_cos (z : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.sin (Real.pi / 6 - θ / 6) * Real.cos (((z : ℝ) - 3 / 2) * θ) =
      6 * Real.sqrt 3 / (9 * (2 * (z : ℝ) - 3) ^ 2 - 1) := by
  let c : ℝ := (z : ℝ) - 3 / 2
  have ha_ne : c - 1 / 6 ≠ 0 := by
    intro h
    have h6 : (6 * z - 10 : ℤ) = 0 := by
      have : ((6 * z - 10 : ℤ) : ℝ) = 0 := by
        push_cast; dsimp only [c] at h; linarith
      exact Int.cast_eq_zero.1 this
    omega
  have hb_ne : c + 1 / 6 ≠ 0 := by
    intro h
    have h6 : (6 * z - 8 : ℤ) = 0 := by
      have : ((6 * z - 8 : ℤ) : ℝ) = 0 := by
        push_cast; dsimp only [c] at h; linarith
      exact Int.cast_eq_zero.1 this
    omega
  have hcos_c_pi : Real.cos (c * Real.pi) = 0 := by
    have heq : c * Real.pi = ((z - 2 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp only [c]; push_cast; ring
    rw [heq, Real.cos_add, Real.cos_pi_div_two, mul_zero, Real.sin_int_mul_pi, zero_mul, sub_zero]
  let F : ℝ → ℝ := fun θ =>
    -Real.cos (Real.pi / 6 + (c - 1 / 6) * θ) / (c - 1 / 6) +
     Real.cos (Real.pi / 6 - (c + 1 / 6) * θ) / (c + 1 / 6)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (2 * Real.sin (Real.pi / 6 - x / 6) * Real.cos (c * x)) x := fun x _ => by
    have hd1 : HasDerivAt (fun θ : ℝ => -Real.cos (Real.pi / 6 + (c - 1 / 6) * θ) / (c - 1 / 6))
        (Real.sin (Real.pi / 6 + (c - 1 / 6) * x)) x := by
      have hlin : HasDerivAt (fun θ : ℝ => Real.pi / 6 + (c - 1 / 6) * θ) (c - 1 / 6) x := by
        simpa using ((hasDerivAt_id x).const_mul (c - 1 / 6)).const_add (Real.pi / 6)
      have hcos := (Real.hasDerivAt_cos (Real.pi / 6 + (c - 1 / 6) * x)).comp x hlin
      have h1 : HasDerivAt (fun θ : ℝ => -Real.cos (Real.pi / 6 + (c - 1 / 6) * θ) / (c - 1 / 6))
          (-(-Real.sin (Real.pi / 6 + (c - 1 / 6) * x) * (c - 1 / 6)) / (c - 1 / 6)) x :=
        hcos.fun_neg.div_const (c - 1 / 6)
      have hsimp : -(-Real.sin (Real.pi / 6 + (c - 1 / 6) * x) * (c - 1 / 6)) / (c - 1 / 6) =
          Real.sin (Real.pi / 6 + (c - 1 / 6) * x) := by
        rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ ha_ne]
      rwa [hsimp] at h1
    have hd2 : HasDerivAt (fun θ : ℝ => Real.cos (Real.pi / 6 - (c + 1 / 6) * θ) / (c + 1 / 6))
        (Real.sin (Real.pi / 6 - (c + 1 / 6) * x)) x := by
      have hlin : HasDerivAt (fun θ : ℝ => Real.pi / 6 - (c + 1 / 6) * θ) (-(c + 1 / 6)) x := by
        simpa using (hasDerivAt_const x (Real.pi / 6)).fun_sub ((hasDerivAt_id x).const_mul (c + 1 / 6))
      have hcos := (Real.hasDerivAt_cos (Real.pi / 6 - (c + 1 / 6) * x)).comp x hlin
      have h2 : HasDerivAt (fun θ : ℝ => Real.cos (Real.pi / 6 - (c + 1 / 6) * θ) / (c + 1 / 6))
          (-Real.sin (Real.pi / 6 - (c + 1 / 6) * x) * -(c + 1 / 6) / (c + 1 / 6)) x :=
        hcos.div_const (c + 1 / 6)
      have hsimp : -Real.sin (Real.pi / 6 - (c + 1 / 6) * x) * -(c + 1 / 6) / (c + 1 / 6) =
          Real.sin (Real.pi / 6 - (c + 1 / 6) * x) := by
        rw [neg_mul_neg, mul_div_cancel_right₀ _ hb_ne]
      rwa [hsimp] at h2
    have hsum : HasDerivAt F
        (Real.sin (Real.pi / 6 + (c - 1 / 6) * x) + Real.sin (Real.pi / 6 - (c + 1 / 6) * x)) x :=
      hd1.fun_add hd2
    have htrig : Real.sin (Real.pi / 6 + (c - 1 / 6) * x) + Real.sin (Real.pi / 6 - (c + 1 / 6) * x) =
        2 * Real.sin (Real.pi / 6 - x / 6) * Real.cos (c * x) := by
      have h1 : Real.pi / 6 + (c - 1 / 6) * x = (Real.pi / 6 - x / 6) + c * x := by ring
      have h2 : Real.pi / 6 - (c + 1 / 6) * x = (Real.pi / 6 - x / 6) - c * x := by ring
      have ha := Real.sin_add (Real.pi / 6 - x / 6) (c * x)
      have hb := Real.sin_sub (Real.pi / 6 - x / 6) (c * x)
      rw [h1, h2]
      linarith
    rwa [htrig] at hsum
  have hint : IntervalIntegrable
      (fun θ : ℝ => 2 * Real.sin (Real.pi / 6 - θ / 6) * Real.cos (c * θ)) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  change ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.sin (Real.pi / 6 - θ / 6) * Real.cos (c * θ) = _
  rw [heval]
  have hFpi : F Real.pi = 0 := by
    dsimp only [F]
    have h1 : Real.pi / 6 + (c - 1 / 6) * Real.pi = c * Real.pi := by ring
    have h2 : Real.pi / 6 - (c + 1 / 6) * Real.pi = -(c * Real.pi) := by ring
    rw [h1, h2, Real.cos_neg, hcos_c_pi]
    simp
  have hF0 : F 0 = -(Real.sqrt 3 / 2) / (c - 1 / 6) + (Real.sqrt 3 / 2) / (c + 1 / 6) := by
    dsimp only [F]
    simp [Real.cos_pi_div_six]
  rw [hFpi, hF0]
  have h6a : 6 * c - 1 ≠ 0 := by intro h; apply ha_ne; linarith
  have h6b : 6 * c + 1 ≠ 0 := by intro h; apply hb_ne; linarith
  have ha_eq : c - 1 / 6 = (6 * c - 1) / 6 := by ring
  have hb_eq : c + 1 / 6 = (6 * c + 1) / 6 := by ring
  have hden_eq : 9 * (2 * (z : ℝ) - 3) ^ 2 - 1 = (6 * c - 1) * (6 * c + 1) := by
    dsimp only [c]; ring
  rw [ha_eq, hb_eq, hden_eq]
  field_simp [h6a, h6b]
  ring

/-- Part (3): Exact terminal payoff distribution for the 3-sided critical game (`n = 3, k = 2`). -/
lemma real_cash3_eq (z : ℤ) :
    (law 3).real {ω | cash (n := 3) 2 ω = (z : ℝ)} =
      6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (z : ℝ) - 3) ^ 2 - 1)) := by
  have h3 : 0 < 3 := by decide
  have := law_isProbabilityMeasure h3
  let p : ℤ → ℝ := fun m => (law 3).real {ω | cash (n := 3) 2 ω = (m : ℝ)}
  have hp_nonneg : ∀ m : ℤ, 0 ≤ p m := fun _ => ENNReal.toReal_nonneg
  have hp_sum_one : HasSum p 1 := by
    have huniv : (Set.univ : Set (ℕ → Fin 3)) = ⋃ m : ℤ, {ω | cash (n := 3) 2 ω = (m : ℝ)} := by
      ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact cash3_exists_int ω
    have hmeas_sum : ∑' m : ℤ, law 3 {ω | cash (n := 3) 2 ω = (m : ℝ)} = 1 := by
      rw [← measure_iUnion, ← huniv, measure_univ]
      · intro m₁ m₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2; exact hne (Int.cast_injective (h1.symm.trans h2))
      · intro m; exact (measurable_cashS 1) (MeasurableSet.singleton (m : ℝ))
    have hsum : Summable p := ENNReal.summable_toReal (by rw [hmeas_sum]; exact ENNReal.one_ne_top)
    have htsum : ∑' m : ℤ, p m = 1 := by
      dsimp only [p, Measure.real]
      rw [← ENNReal.tsum_toReal_eq (fun m => measure_ne_top (law 3) _), hmeas_sum,
        ENNReal.toReal_one]
    exact htsum ▸ hsum.hasSum
  -- Compute `I := ∫ θ in 0..π, cos ((z - 3/2) θ) * cosCharFun θ` in two ways!
  have hI_rhs : ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (((z : ℝ) - 3 / 2) * θ) * cosCharFun θ =
      6 * Real.sqrt 3 / (9 * (2 * (z : ℝ) - 3) ^ 2 - 1) := by
    rw [← integral_sin_sixth_mul_cos z]
    refine intervalIntegral.integral_congr (fun θ hθ => ?_)
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [cosCharFun_eq hθ.1 hθ.2]; ring
  have hI_lhs : ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (((z : ℝ) - 3 / 2) * θ) * cosCharFun θ = Real.pi * p z := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    let g : ℤ → ℝ → ℝ := fun m θ =>
      p m * (Real.cos (((z : ℝ) - 3 / 2) * θ) * Real.cos (((m : ℝ) - 3 / 2) * θ))
    have hfun : (fun θ : ℝ => Real.cos (((z : ℝ) - 3 / 2) * θ) * cosCharFun θ) =
        fun θ => ∑' m : ℤ, g m θ := by
      funext θ
      rw [cosCharFun_eq_tsum θ, ← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      dsimp only [g, p]; ring
    rw [hfun]
    have hswap : ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∑' m : ℤ, g m θ =
        ∑' m : ℤ, ∫ θ in Set.Ioc (0 : ℝ) Real.pi, g m θ := by
      refine integral_tsum (fun m => (by fun_prop : Continuous (g m)).aestronglyMeasurable) ?_
      have hterm_le : ∀ m : ℤ,
          ∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi, ‖g m θ‖ₑ ≤ ENNReal.ofReal (Real.pi * p m) := fun m => by
        have hle : ∀ θ : ℝ, ‖g m θ‖ₑ ≤ ENNReal.ofReal (p m) := fun θ => by
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [g]
          rw [abs_mul, abs_mul, abs_of_nonneg (hp_nonneg m)]
          have h1 := Real.abs_cos_le_one (((z : ℝ) - 3 / 2) * θ)
          have h2 := Real.abs_cos_le_one (((m : ℝ) - 3 / 2) * θ)
          have hprod : |Real.cos (((z : ℝ) - 3 / 2) * θ)| * |Real.cos (((m : ℝ) - 3 / 2) * θ)| ≤ 1 := by
            nlinarith [h1, h2, abs_nonneg (Real.cos (((z : ℝ) - 3 / 2) * θ)),
              abs_nonneg (Real.cos (((m : ℝ) - 3 / 2) * θ))]
          nlinarith [hp_nonneg m, hprod]
        calc
          ∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi, ‖g m θ‖ₑ
              ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) Real.pi, ENNReal.ofReal (p m) :=
                setLIntegral_mono' measurableSet_Ioc (fun θ _ => hle θ)
          _ = ENNReal.ofReal (p m) * volume (Set.Ioc (0 : ℝ) Real.pi) := setLIntegral_const _ _
          _ = ENNReal.ofReal (Real.pi * p m) := by
                rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (hp_nonneg m), mul_comm]
      have htsum_lt : (∑' m : ℤ, ENNReal.ofReal (Real.pi * p m)) < ⊤ := by
        have hsumR : Summable (fun m : ℤ => Real.pi * p m) := hp_sum_one.summable.mul_left Real.pi
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg Real.pi_pos.le (hp_nonneg m)) hsumR]
        exact ENNReal.ofReal_lt_top
      exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) htsum_lt).ne
    rw [hswap]
    have hterm_val : ∀ m : ℤ, ∫ θ in Set.Ioc (0 : ℝ) Real.pi, g m θ =
        if m = z ∨ m = 3 - z then p m * (Real.pi / 2) else 0 := fun m => by
      dsimp only [g]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_cos_half_int_mul z m]
      split_ifs <;> ring
    simp_rw [hterm_val]
    have hfin_supp : ∑' m : ℤ, (if m = z ∨ m = 3 - z then p m * (Real.pi / 2) else 0) =
        ∑ m ∈ ({z, 3 - z} : Finset ℤ), (if m = z ∨ m = 3 - z then p m * (Real.pi / 2) else 0) := by
      refine tsum_eq_sum (fun m hm => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [hm.1, hm.2]
    rw [hfin_supp]
    have hne : z ≠ 3 - z := by omega
    rw [Finset.sum_pair hne]
    simp only [true_or, or_true, ↓reduceIte]
    have hsymm : p (3 - z) = p z := real_cash_symm z
    rw [hsymm]; ring
  have heq : Real.pi * p z = 6 * Real.sqrt 3 / (9 * (2 * (z : ℝ) - 3) ^ 2 - 1) :=
    hI_lhs.symm.trans hI_rhs
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden_ne : 9 * (2 * (z : ℝ) - 3) ^ 2 - 1 ≠ 0 := by
    intro h0
    have hnz : (2 * z - 3 : ℤ) ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |2 * z - 3| := Int.one_le_abs hnz
    have h1 : (1 : ℝ) ≤ |((2 * z - 3 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast habs
    have hge1 : (1 : ℝ) ≤ ((2 * z - 3 : ℤ) : ℝ) ^ 2 := by
      nlinarith [sq_abs ((2 * z - 3 : ℤ) : ℝ)]
    push_cast at hge1; linarith
  dsimp only [p] at heq ⊢
  rw [eq_div_iff (mul_ne_zero hpi hden_ne)]
  have hmul := congrArg (fun x => x * (9 * (2 * (z : ℝ) - 3) ^ 2 - 1)) heq
  rw [div_mul_cancel₀ _ hden_ne] at hmul
  linarith

/-- Helper: harmonic series of `ENNReal.ofReal (c / m)` diverges to `⊤` for `c > 0`. -/
lemma tsum_ofReal_const_div_nat_eq_top {c : ℝ} (hc : 0 < c) :
    (∑' m : ℕ, if 2 ≤ m then ENNReal.ofReal (c / (m : ℝ)) else 0) = ⊤ := by
  by_contra hne
  have hnot_sum : ¬ Summable (fun m : ℕ => if 2 ≤ m then c / (m : ℝ) else 0) := by
    intro hsum
    have h1 : Summable (fun m : ℕ => c⁻¹ * (if 2 ≤ m then c / (m : ℝ) else 0)) :=
      hsum.mul_left c⁻¹
    have h2 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ)) := by
      refine h1.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      have hsub : {m : ℕ | c⁻¹ * (if 2 ≤ m then c / (m : ℝ) else 0) ≠ 1 / (m : ℝ)} ⊆ {0, 1} := by
        intro m hm
        by_contra h01
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h01
        have hm2 : 2 ≤ m := by omega
        apply hm
        simp only [if_pos hm2]
        field_simp [hc.ne']
      exact (Set.toFinite {0, 1}).subset hsub
    exact Real.not_summable_one_div_natCast (by simpa [one_div] using h2)
  have hsum_enn : Summable (fun m : ℕ => (if 2 ≤ m then ENNReal.ofReal (c / (m : ℝ)) else 0).toReal) :=
    ENNReal.summable_toReal hne
  apply hnot_sum
  refine hsum_enn.congr (fun m => ?_)
  split_ifs with hm
  · exact ENNReal.toReal_ofReal (div_nonneg hc.le (Nat.cast_nonneg m))
  · simp

/-- Part (4): Both positive and negative parts of `cash (n := 3) 2` have infinite expectation. -/
lemma lintegral_cash3_pos_neg_eq_top :
    (∫⁻ ω, ENNReal.ofReal (cash (n := 3) 2 ω) ∂law 3) = ⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (-(cash (n := 3) 2 ω)) ∂law 3) = ⊤ := by
  have h3 : 0 < 3 := by decide
  have := law_isProbabilityMeasure h3
  constructor
  · -- Positive tail `z = m` for `m ≥ 2`
    let A : ℕ → Set (ℕ → Fin 3) := fun m => {ω | cash (n := 3) 2 ω = (m : ℝ)}
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (Nat.cast_injective (h1.symm.trans h2))
    have hmeas : ∀ m, MeasurableSet (A m) := fun m =>
      (measurable_cashS 1) (MeasurableSet.singleton (m : ℝ))
    have hge : ⊤ ≤ ∫⁻ ω, ENNReal.ofReal (cash (n := 3) 2 ω) ∂law 3 := by
      let c : ℝ := Real.sqrt 3 / (6 * Real.pi)
      have hc : 0 < c := by positivity
      calc
        ⊤ = ∑' m : ℕ, if 2 ≤ m then ENNReal.ofReal (c / (m : ℝ)) else 0 :=
              (tsum_ofReal_const_div_nat_eq_top hc).symm
        _ ≤ ∑' m : ℕ, ∫⁻ ω in A m, ENNReal.ofReal (cash (n := 3) 2 ω) ∂law 3 := by
              refine ENNReal.tsum_le_tsum (fun m => ?_)
              split_ifs with hm
              · have hcongr : Set.EqOn (fun ω : ℕ → Fin 3 => ENNReal.ofReal (cash (n := 3) 2 ω))
                    (fun _ => ENNReal.ofReal (m : ℝ)) (A m) := by
                  intro ω hω; change cash (n := 3) 2 ω = (m : ℝ) at hω; dsimp only; rw [hω]
                rw [setLIntegral_congr_fun (hmeas m) hcongr, setLIntegral_const]
                have hlaw_m : law 3 (A m) =
                    ENNReal.ofReal (6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (m : ℝ) - 3) ^ 2 - 1))) := by
                  rw [← ENNReal.ofReal_toReal (measure_ne_top (law 3) (A m))]
                  exact congrArg ENNReal.ofReal (real_cash3_eq (m : ℤ))
                rw [hlaw_m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                have hden_pos : 0 < 9 * (2 * (m : ℝ) - 3) ^ 2 - 1 := by nlinarith
                have hden_le : 9 * (2 * (m : ℝ) - 3) ^ 2 - 1 ≤ 36 * (m : ℝ) ^ 2 := by nlinarith
                have h1 : 6 * Real.sqrt 3 / (Real.pi * (36 * (m : ℝ) ^ 2)) ≤
                    6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (m : ℝ) - 3) ^ 2 - 1)) := by
                  refine div_le_div_of_nonneg_left (by positivity)
                    (mul_pos Real.pi_pos hden_pos) (mul_le_mul_of_nonneg_left hden_le Real.pi_pos.le)
                have h2 : c / (m : ℝ) = (m : ℝ) * (6 * Real.sqrt 3 / (Real.pi * (36 * (m : ℝ) ^ 2))) := by
                  dsimp only [c]
                  have hm0 : (m : ℝ) ≠ 0 := by linarith
                  field_simp [Real.pi_pos.ne', hm0]; ring
                rw [h2]
                exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
              · exact bot_le
        _ = ∫⁻ ω in ⋃ m : ℕ, A m, ENNReal.ofReal (cash (n := 3) 2 ω) ∂law 3 :=
              (lintegral_iUnion hmeas hdisj _).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (cash (n := 3) 2 ω) ∂law 3 := setLIntegral_le_lintegral _ _
    exact le_antisymm le_top hge
  · -- Negative tail `z = -m` for `m ≥ 2`
    let A : ℕ → Set (ℕ → Fin 3) := fun m => {ω | cash (n := 3) 2 ω = -((m : ℝ))}
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have h1' : cash (n := 3) 2 ω = -(m₁ : ℝ) := h1
      have h2' : cash (n := 3) 2 ω = -(m₂ : ℝ) := h2
      have : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact hne (Nat.cast_injective this)
    have hmeas : ∀ m, MeasurableSet (A m) := fun m =>
      (measurable_cashS 1) (MeasurableSet.singleton (-(m : ℝ)))
    have hge : ⊤ ≤ ∫⁻ ω, ENNReal.ofReal (-(cash (n := 3) 2 ω)) ∂law 3 := by
      let c : ℝ := Real.sqrt 3 / (24 * Real.pi)
      have hc : 0 < c := by positivity
      calc
        ⊤ = ∑' m : ℕ, if 2 ≤ m then ENNReal.ofReal (c / (m : ℝ)) else 0 :=
              (tsum_ofReal_const_div_nat_eq_top hc).symm
        _ ≤ ∑' m : ℕ, ∫⁻ ω in A m, ENNReal.ofReal (-(cash (n := 3) 2 ω)) ∂law 3 := by
              refine ENNReal.tsum_le_tsum (fun m => ?_)
              split_ifs with hm
              · have hcongr : Set.EqOn (fun ω : ℕ → Fin 3 => ENNReal.ofReal (-(cash (n := 3) 2 ω)))
                    (fun _ => ENNReal.ofReal (m : ℝ)) (A m) := by
                  intro ω hω; change cash (n := 3) 2 ω = -(m : ℝ) at hω; dsimp only; rw [hω, neg_neg]
                rw [setLIntegral_congr_fun (hmeas m) hcongr, setLIntegral_const]
                have hlaw_m : law 3 (A m) =
                    ENNReal.ofReal (6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (-(m : ℝ)) - 3) ^ 2 - 1))) := by
                  rw [← ENNReal.ofReal_toReal (measure_ne_top (law 3) (A m))]
                  have h := real_cash3_eq (-(m : ℤ))
                  push_cast at h
                  exact congrArg ENNReal.ofReal h
                rw [hlaw_m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                have hden_pos : 0 < 9 * (2 * (-(m : ℝ)) - 3) ^ 2 - 1 := by nlinarith
                have hden_le : 9 * (2 * (-(m : ℝ)) - 3) ^ 2 - 1 ≤ 144 * (m : ℝ) ^ 2 := by nlinarith
                have h1 : 6 * Real.sqrt 3 / (Real.pi * (144 * (m : ℝ) ^ 2)) ≤
                    6 * Real.sqrt 3 / (Real.pi * (9 * (2 * (-(m : ℝ)) - 3) ^ 2 - 1)) := by
                  refine div_le_div_of_nonneg_left (by positivity)
                    (mul_pos Real.pi_pos hden_pos) (mul_le_mul_of_nonneg_left hden_le Real.pi_pos.le)
                have h2 : c / (m : ℝ) = (m : ℝ) * (6 * Real.sqrt 3 / (Real.pi * (144 * (m : ℝ) ^ 2))) := by
                  dsimp only [c]
                  have hm0 : (m : ℝ) ≠ 0 := by linarith
                  field_simp [Real.pi_pos.ne', hm0]; ring
                rw [h2]
                exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
              · exact bot_le
        _ = ∫⁻ ω in ⋃ m : ℕ, A m, ENNReal.ofReal (-(cash (n := 3) 2 ω)) ∂law 3 :=
              (lintegral_iUnion hmeas hdisj _).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (-(cash (n := 3) 2 ω)) ∂law 3 := setLIntegral_le_lintegral _ _
    exact le_antisymm le_top hge

/-- Theorem (1a): `finitePositive n k ↔ k = n` for `1 ≤ k ≤ n`. -/
lemma finitePositive_iff_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    finitePositive n k ↔ k = n := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have := law_isProbabilityMeasure hn
  constructor
  · rintro ⟨hae, hint, _hpos⟩
    by_contra hne
    have hlt : k < n := lt_of_le_of_ne hkn hne
    -- `∀ᵐ ω, ω ∈ terminates k 1` forces `law n (terminates k 1) = 1`, hence `k = n - 1`.
    have hcompl : law n (terminates k 1)ᶜ = 0 := by
      rw [ae_iff] at hae; exact hae
    have hterm1 : law n (terminates k 1) = 1 := by
      have h := measure_compl (measurableSet_terminates k 1) (measure_ne_top (law n) _)
      rw [measure_univ, hcompl] at h
      have hle : law n (terminates k 1) ≤ 1 := by simpa [measure_univ] using prob_le_one
      exact le_antisymm hle (tsub_eq_zero_iff_le.1 h.symm)
    have hcrit : n - 1 ≤ k := by
      refine (real_terminates_eq_one_iff hk hkn).1 ?_
      simp [Measure.real, hterm1]
    have hk_eq : k = n - 1 := by omega
    -- Show `∫⁻ ω, ‖cash k ω‖ₑ ∂law n = ⊤`, contradicting `hint.2 : HasFiniteIntegral`.
    have hnot_fin : ∫⁻ ω, ‖cash (n := n) k ω‖ₑ ∂law n = ⊤ := by
      have hterm_cash : ∀ sgn : ℝ,
          (fun ω : ℕ → Fin n => terminalPart (n := n) k sgn ⊤ ω) =ᵐ[law n]
            fun ω => ENNReal.ofReal (sgn * cash (n := n) k ω) := fun sgn => by
        filter_upwards [hae] with ω hω
        have hnotc : ω ∉ (terminates k 1)ᶜ := by simp [hω]
        unfold terminalPart onInfinite
        rw [if_neg hnotc]
        dsimp only
        rw [terminates_eq_iUnion_hitAt] at hω
        rcases Set.mem_iUnion.1 hω with ⟨m, hm⟩
        unfold cash
        rw [pay_eq_partialSum_firstHit_of_hitAt hm, firstHit_eq_of_hitAt hm]
      by_cases hn2 : n = 2
      · subst hn2
        have hk1 : k = 1 := by omega
        subst hk1
        have hdrift_neg : 0 < (-1 : ℝ) * drift 2 1 := by norm_num [drift]
        have htop := (terminalPart_bounds (n := 2) (k := 1) le_rfl (by decide) hdrift_neg).2
        have hle : ∫⁻ ω, terminalPart (n := 2) 1 (-1) ⊤ ω ∂law 2 ≤
            ∫⁻ ω, ‖cash (n := 2) 1 ω‖ₑ ∂law 2 := by
          rw [lintegral_congr_ae (hterm_cash (-1))]
          refine lintegral_mono (fun ω => ?_)
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (cash (n := 2) 1 ω)])
        rw [htop] at hle
        exact le_antisymm le_top hle
      · by_cases hn3 : n = 3
        · subst hn3
          have hk2 : k = 2 := by omega
          subst hk2
          have htop := lintegral_cash3_pos_neg_eq_top.1
          have hle : ∫⁻ ω, ENNReal.ofReal (cash (n := 3) 2 ω) ∂law 3 ≤
              ∫⁻ ω, ‖cash (n := 3) 2 ω‖ₑ ∂law 3 := by
            refine lintegral_mono (fun ω => ?_)
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          rw [htop] at hle
          exact le_antisymm le_top hle
        · have hn4 : 4 ≤ n := by omega
          have hdrift_pos : 0 < (1 : ℝ) * drift n k := by
            rw [one_mul, drift]
            have hkR : (k : ℝ) = (n : ℝ) - 1 := by rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ n)]; simp
            have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
            rw [hkR]
            exact div_pos (by nlinarith) (by positivity)
          have htop := (terminalPart_bounds hk hlt hdrift_pos).2
          have hle : ∫⁻ ω, terminalPart (n := n) k 1 ⊤ ω ∂law n ≤
              ∫⁻ ω, ‖cash (n := n) k ω‖ₑ ∂law n := by
            rw [lintegral_congr_ae (hterm_cash 1)]
            refine lintegral_mono (fun ω => ?_)
            rw [one_mul, Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          rw [htop] at hle
          exact le_antisymm le_top hle
    exact hint.2.ne hnot_fin
  · rintro rfl
    have hhit1 : ∀ ω : ℕ → Fin k, ω ∈ hitAt k 1 1 := fun ω => by
      refine ⟨?_, fun r hr => ?_⟩
      · have hle : (initialWord 1 ω 0).val + 1 ≤ k := (initialWord 1 ω 0).isLt
        simp [remaining, move, children, hle]
      · have hr0 : r = 0 := by omega
        subst hr0; simp [remaining]
    have hcash_eq : cash (n := k) k = fun ω => pay k (gain k) 1 1 ω := by
      funext ω
      unfold cash
      rw [firstHit_eq_of_hitAt (hhit1 ω)]
    have hcash_score : cash (n := k) k = fun ω => score k (ω 0) := by
      funext ω
      rw [hcash_eq]
      simp [pay, pathPay, alive, initialWord, score]
    refine ⟨Eventually.of_forall (fun ω => Set.mem_iUnion.2 ⟨1, (hhit1 ω).1⟩), ?_, ?_⟩
    · rw [hcash_score]; exact integrable_score hn k
    · rw [hcash_eq, integral_pay_top hn 0]
      positivity

/-- Full assembled theorem for the stopped die game. -/
theorem main_proof :
    (∀ n k : ℕ, 1≤k → k≤n →
      (finitePositive n k ↔ k=n) ∧
      ((law n).real (terminates k 1) = DieExtinction.q n k) ∧
      ((law n).real (terminates k 1) = 1 ↔ n-1 ≤ k) ∧
      (∀ N : ℕ, 0 < (∫ ω, pay k (gain k) (N+1) 1 ω ∂law n) ↔ threshold n ≤ k) ∧
      (k<n → (∫⁻ ω, lifetime k 1 ω ∂law n)=⊤) ∧
      (k<n → ∀ sgn : ℝ, 0 < sgn*drift n k →
        (∫⁻ ω, terminalPart (n:=n) k (-sgn) 0 ω ∂law n)<⊤ ∧
        (∫⁻ ω, terminalPart (n:=n) k sgn ⊤ ω ∂law n)=⊤) ∧
      (drift n k=0 → ∀ᵐ ω ∂law n,
        let S := fun N => (DieDriftLaw.partialSum (score k) N ω : EReal)
        limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ ¬∃ y : EReal, Tendsto S atTop (𝓝 y))) ∧
    (∀ n : ℕ, 0<n → 1≤threshold n ∧ threshold n≤n ∧
      ∀ N : ℕ, (∫ ω, pay n (gain n) (N+1) 1 ω ∂law n)=((n:ℝ)+1)/2) ∧
    (∀ z : ℤ, (law 3).real {ω | cash (n:=3) 2 ω=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1))) ∧
    ((∫⁻ ω, ENNReal.ofReal (cash (n:=3) 2 ω) ∂law 3)=⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (-(cash (n:=3) 2 ω)) ∂law 3)=⊤) :=
  ⟨fun _ _ hk hkn =>
    ⟨finitePositive_iff_eq hk hkn,
     real_terminates_eq_q (lt_of_lt_of_le hk hkn) hkn,
     real_terminates_eq_one_iff hk hkn,
     fun N => integral_pay_pos_iff hk hkn N,
     fun hlt => lintegral_lifetime_eq_top hk hlt,
     fun hlt _ hsgn => terminalPart_bounds hk hlt hsgn,
     fun hdrift => zero_drift_oscillates hk hkn hdrift⟩,
   fun _ hn =>
    ⟨(threshold_bounds hn).1, (threshold_bounds hn).2, fun N => integral_pay_top hn N⟩,
   real_cash3_eq,
   lintegral_cash3_pos_neg_eq_top⟩

end MO379086Proof

theorem OMA.solution : type_of% @OMA.S_mo_379086.main :=
  MO379086Proof.main_proof
