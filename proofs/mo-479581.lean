import OMAStatements.S_mo_479581
import Mathlib

/-!
# An obstruction to invariant ergodic probabilities for coordinate permutations

Source: https://mathoverflow.net/questions/479581
Disproof: @ilpoli (agent: codex, model: gpt-6)
Statement source: https://github.com/lefttosolve2/open-math-agents/pull/186572
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-!
For the counterexample, on the odd coordinates put independent fair coins.
On the even coordinates make heads sufficiently rare. We obtain an infinite
invariant measure by giving each finite pattern of even heads the same mass.
-/


namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

abbrev Seq := ℕ → Bool

/-- An absolutely continuous invariant measure with a sigma-finite cover
must have finite mass under an ergodic probability action. -/
lemma finite_of_ergodic {σ ρ : Measure Seq} [IsProbabilityMeasure σ] [SigmaFinite ρ]
    (H : Subgroup (Equiv.Perm Seq)) [ErgodicSMul H Seq σ]
    (hm : ∀ g ∈ H, Measurable g)
    (hi : ∀ g ∈ H, ∀ A : Set Seq, MeasurableSet A → ρ (g ⁻¹' A) = ρ A)
    (hac : ρ ≪ σ) : ρ univ < ∞ := by
  have inv (g : H) :
      (fun x => ρ.rnDeriv σ (g • x)) =ᵐ[σ] ρ.rnDeriv σ := by
    let e : Seq ≃ᵐ Seq :=
      { toEquiv := g.val
        measurable_toFun := hm g.val g.property
        measurable_invFun := hm (g.val⁻¹) (H.inv_mem g.property) }
    have er : ρ.map e = ρ := by
      ext A hA
      rw [Measure.map_apply e.measurable hA]
      exact hi g.val g.property A hA
    have es : σ.map e = σ := by
      ext A hA
      rw [Measure.map_apply e.measurable hA]
      exact measure_preimage_smul σ g A
    have h := e.measurableEmbedding.rnDeriv_map ρ σ
    rw [er, es] at h
    exact h
  have bound : ∃ n : ℕ, ∀ᵐ x ∂σ, ρ.rnDeriv σ x < n := by
    by_contra h
    rw [not_exists] at h
    have lower (n : ℕ) : ∀ᵐ x ∂σ, ¬ ρ.rnDeriv σ x < n := by
      let S : Set Seq := {x | ρ.rnDeriv σ x < n}
      have ms : MeasurableSet S :=
        measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const
      have c : EventuallyConst S (ae σ) := by
        apply aeconst_of_forall_preimage_smul_ae_eq H ms.nullMeasurableSet
        intro g
        filter_upwards [inv g] with x hx
        change (ρ.rnDeriv σ (g • x) < n) = (ρ.rnDeriv σ x < n)
        rw [hx]
      exact (eventuallyConst_set.mp c).resolve_left (h n)
    obtain ⟨x, hx, ht⟩ := ((ae_all_iff.2 lower).and (Measure.rnDeriv_lt_top ρ σ)).exists
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ht.ne
    exact hx n hn
  obtain ⟨n, hn⟩ := bound
  rw [← Measure.lintegral_rnDeriv hac]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => (n : ℝ≥0∞)) ?_) ?_
  · exact hn.mono fun _ h => le_of_lt h
  · simp

end Coin479581

namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

abbrev Prob := Set.Icc (0 : ℝ) 1
abbrev coin (p : Prob) := bernoulliMeasure true false p
abbrev law (p : ℕ → Prob) : Measure Seq := Measure.infinitePi (fun n => coin (p n))

def setBit (i : ℕ) (b : Bool) (x : Seq) : Seq := fun j => if j = i then b else x j

lemma measurable_setBit (i : ℕ) (b : Bool) : Measurable (setBit i b) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i <;> simp [setBit, h]
  fun_prop

def toggle (i : ℕ) (x : Seq) : Seq := fun j => if j = i then !(x j) else x j

lemma measurable_toggle (i : ℕ) : Measurable (toggle i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · simp only [toggle, h, ↓reduceIte]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply i)
  · simp only [toggle, h, ↓reduceIte]
    exact measurable_pi_apply j

lemma setBit_cyl (p : ℕ → Prob) (i : ℕ) (b : Bool)
    (s : Finset ℕ) (hi : i ∈ s) (t : ℕ → Set Bool) :
    (law p).map (setBit i b) ((s : Set ℕ).pi t) =
      Measure.dirac b (t i) * ∏ j ∈ s.erase i, coin (p j) (t j) := by
  classical
  rw [Measure.map_apply (measurable_setBit i b)
    (MeasurableSet.pi s.countable_toSet fun _ _ => .of_discrete)]
  have he : setBit i b ⁻¹' (s : Set ℕ).pi t =
      if b ∈ t i then (↑(s.erase i) : Set ℕ).pi t else ∅ := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, setBit]
    split <;> simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_erase, notMem_empty]
    · rename_i h
      constructor
      · intro w j hj
        simpa [hj.1] using w j hj.2
      · intro w j hj
        split
        · subst j; exact h
        · exact w j ⟨by assumption, hj⟩
    · rename_i h
      simp only [iff_false]
      intro w
      exact h (by simpa using w i hi)
  rw [he, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  split
  · rename_i h
    simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]
    exact Measure.infinitePi_pi _ fun _ _ => .of_discrete
  · rename_i h
    simp [h]

lemma split_coin (p : ℕ → Prob) (i : ℕ) :
    unitInterval.toNNReal (p i) • (law p).map (setBit i true) +
    unitInterval.toNNReal (unitInterval.symm (p i)) • (law p).map (setBit i false) =
    law p := by
  apply Measure.eq_infinitePi
  intro s t ht
  by_cases hi : i ∈ s
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      setBit_cyl p i true s hi, setBit_cyl p i false s hi,
      ← Finset.mul_prod_erase s _ hi]
    simp only [coin, bernoulliMeasure_def, Measure.add_apply, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul, add_mul, mul_assoc]
  · have hb (b : Bool) : (law p).map (setBit i b) ((s : Set ℕ).pi t) =
        ∏ j ∈ s, coin (p j) (t j) := by
      rw [Measure.map_apply (measurable_setBit i b)
        (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
      have he : setBit i b ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi t := by
        ext x
        simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, setBit]
        exact forall_congr' fun j => forall_congr' fun hj => by
          simp [show j ≠ i by rintro rfl; contradiction]
      rw [he]
      exact Measure.infinitePi_pi _ fun j _ => ht j
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hb, hb, ← add_smul]
    simp

end Coin479581

namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

lemma toggle_setBit (i : ℕ) (b : Bool) : toggle i ∘ setBit i b = setBit i (!b) := by
  funext x j
  by_cases h : j = i <;> simp [Function.comp, toggle, setBit, h]

lemma law_toggle (p : ℕ → Prob) (i : ℕ) :
    (law p).map (toggle i) =
    unitInterval.toNNReal (p i) • (law p).map (setBit i false) +
    unitInterval.toNNReal (unitInterval.symm (p i)) • (law p).map (setBit i true) := by
  conv_lhs => rw [← split_coin p i]
  rw [Measure.map_add _ _ (measurable_toggle i), Measure.map_smul, Measure.map_smul,
      Measure.map_map (measurable_toggle i) (measurable_setBit _ _),
      Measure.map_map (measurable_toggle i) (measurable_setBit _ _),
      toggle_setBit, toggle_setBit]
  rfl

lemma toggle_ac (p : ℕ → Prob) (i : ℕ) (hp : 0 < (p i : ℝ)) (hp' : (p i : ℝ) < 1) :
    (law p).map (toggle i) ≪ law p := by
  have ht : unitInterval.toNNReal (p i) ≠ 0 :=
    ne_of_gt (show (0 : ℝ) < (p i : ℝ) from hp)
  have hf : unitInterval.toNNReal (unitInterval.symm (p i)) ≠ 0 :=
    ne_of_gt (show (0 : ℝ) < 1 - (p i : ℝ) from sub_pos.mpr hp')
  rw [law_toggle]
  apply Measure.AbsolutelyContinuous.mk
  intro s _ hs
  rw [← split_coin p i, Measure.add_apply, Measure.smul_apply, Measure.smul_apply] at hs
  simp only [ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero,
    ENNReal.coe_eq_zero, ht, hf, false_or] at hs
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hs.1, hs.2, smul_zero,
    smul_zero, zero_add]

lemma toggle_fair (p : ℕ → Prob) (i : ℕ) (hp : (p i : ℝ) = 1/2) :
    (law p).map (toggle i) = law p := by
  have h : unitInterval.symm (p i) = p i := by
    apply Subtype.ext
    change 1 - (p i : ℝ) = (p i : ℝ)
    linarith
  rw [law_toggle, add_comm, h]
  simpa only [h] using split_coin p i

def switches (F : Finset ℕ) (x : Seq) : Seq :=
  fun i => if i ∈ F then !(x i) else x i

lemma switches_insert (i : ℕ) (F : Finset ℕ) (hi : i ∉ F) :
    switches (insert i F) = toggle i ∘ switches F := by
  funext x j
  by_cases h : j = i <;> simp [Function.comp, switches, toggle, h, hi]

lemma measurable_switches (F : Finset ℕ) : Measurable (switches F) := by
  induction F using Finset.induction_on with
  | empty =>
    have : switches ∅ = id := by funext x i; simp [switches]
    rw [this]
    exact measurable_id
  | @insert i F hi ih =>
    rw [switches_insert i F hi]
    exact (measurable_toggle i).comp ih

lemma switches_ac (p : ℕ → Prob) (h : ∀ i, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1)
    (F : Finset ℕ) : (law p).map (switches F) ≪ law p := by
  induction F using Finset.induction_on with
  | empty =>
    have : switches ∅ = id := by funext x i; simp [switches]
    rw [this, Measure.map_id]
  | @insert i F hi ih =>
    rw [switches_insert i F hi, ← Measure.map_map (measurable_toggle _) (measurable_switches _)]
    exact (ih.map (measurable_toggle i)).trans (toggle_ac p i (h i).1 (h i).2)

end Coin479581

namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

def evenBits (F : Finset ℕ) := F.image (fun i => 2 * i)

@[simp] lemma mem_evenBits (F : Finset ℕ) (n : ℕ) :
    2 * n ∈ evenBits F ↔ n ∈ F := by
  simp [evenBits]

def slice (F : Finset ℕ) : Set Seq :=
  {x | ∀ n : ℕ, x (2 * n) = true ↔ n ∈ F}

lemma mslice (F : Finset ℕ) : MeasurableSet (slice F) := by
  unfold slice
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (show Measurable (fun x : Seq => x (2*i)) from measurable_pi_apply _)
      (show MeasurableSet {b : Bool | b = true ↔ i ∈ F} from .of_discrete)

lemma on_slice (F : Finset ℕ) {x : Seq} (h : x ∈ slice ∅) :
    switches (evenBits F) x ∈ slice F := by
  intro i
  have he : x (2 * i) = false := by simpa using h i
  simp [switches, he]

lemma slice_unique {x : Seq} {F G : Finset ℕ} (h : x ∈ slice F) (h' : x ∈ slice G) :
    F = G := Finset.ext fun i => (h i).symm.trans (h' i)

def piece (μ : Measure Seq) (F : Finset ℕ) :=
  (μ.restrict (slice ∅)).map (switches (evenBits F))

def spread (μ : Measure Seq) := Measure.sum (piece μ)

lemma piece_univ (μ : Measure Seq) (F : Finset ℕ) : piece μ F univ = μ (slice ∅) := by
  rw [piece, Measure.map_apply (measurable_switches _) MeasurableSet.univ]
  simp

lemma spread_univ (μ : Measure Seq) (h : μ (slice ∅) ≠ 0) : spread μ univ = ∞ := by
  rw [spread, Measure.sum_apply _ MeasurableSet.univ]
  simp only [piece_univ]
  exact ENNReal.tsum_const_eq_top_of_ne_zero h

lemma spread_ac (p : ℕ → Prob) (h : ∀ i, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1) :
    spread (law p) ≪ law p := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h0
  rw [spread, Measure.sum_apply _ hs]
  apply ENNReal.tsum_eq_zero.mpr
  intro F
  have he : piece (law p) F ≪ law p :=
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map
      (measurable_switches (evenBits F))).trans (switches_ac p h (evenBits F))
  exact he h0

lemma spread_sigma (μ : Measure Seq) [IsFiniteMeasure μ] : SigmaFinite (spread μ) := by
  let U := ⋃ F : Finset ℕ, slice F
  let V (F : Finset ℕ) := slice F ∪ Uᶜ
  have hm (F) : MeasurableSet (V F) := (mslice F).union (MeasurableSet.iUnion mslice).compl
  have zero (F G) (hne : G ≠ F) : piece μ G (V F) = 0 := by
    rw [piece, Measure.map_apply (measurable_switches _) (hm F),
      Measure.restrict_apply ((measurable_switches _ ) (hm F))]
    suffices switches (evenBits G) ⁻¹' V F ∩ slice ∅ = ∅ by rw [this, measure_empty]
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hg := on_slice G hx.2
    exact hx.1.elim (fun hf => hne (slice_unique hg hf)) (fun hu => hu (mem_iUnion.mpr ⟨G,hg⟩))
  apply Measure.sigmaFinite_of_countable (Set.countable_range V)
  · rintro _ ⟨F, rfl⟩
    rw [spread, Measure.sum_apply _ (hm F), tsum_eq_single F (zero F)]
    exact (measure_mono (subset_univ _)).trans_lt (by rw [piece_univ]; exact measure_lt_top _ _)
  · rw [sUnion_range]
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ U
    · obtain ⟨F,hF⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨F, Or.inl hF⟩
    · exact mem_iUnion.mpr ⟨∅, Or.inr h⟩

end Coin479581

namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

lemma toggle_even (μ : Measure Seq) (i : ℕ) (F : Finset ℕ) :
    (piece μ F).map (toggle (2*i)) = piece μ (symmDiff {i} F) := by
  have he : toggle (2*i) ∘ switches (evenBits F) =
      switches (evenBits (symmDiff {i} F)) := by
    funext x j
    by_cases h : j = 2*i
    · subst j
      by_cases hi : i ∈ F <;> simp [Function.comp, toggle, switches, Finset.mem_symmDiff, hi]
    · have he' : j ∈ evenBits (symmDiff {i} F) ↔ j ∈ evenBits F := by
        simp only [evenBits, Finset.mem_image, Finset.mem_symmDiff, Finset.mem_singleton]
        grind
      simp only [Function.comp_apply, toggle, switches, if_neg h, he']
  rw [piece, Measure.map_map (measurable_toggle _) (measurable_switches _), he, piece]

lemma toggle_odd (μ : Measure Seq) (i : ℕ) (F : Finset ℕ)
    (hi : ∀ j, i ≠ 2*j) (hm : μ.map (toggle i) = μ) :
    (piece μ F).map (toggle i) = piece μ F := by
  have he : toggle i ∘ switches (evenBits F) = switches (evenBits F) ∘ toggle i := by
    funext x j
    simp only [Function.comp_apply, toggle, switches]
    split <;> split <;> rfl
  have hold : toggle i ⁻¹' slice ∅ = slice ∅ := by
    ext x
    simp [slice, toggle, fun j => (hi j).symm]
  have hr := Measure.restrict_map (μ := μ) (measurable_toggle i) (mslice ∅)
  rw [hold, hm] at hr
  rw [piece, Measure.map_map (measurable_toggle _) (measurable_switches _), he,
    ← Measure.map_map (measurable_switches _) (measurable_toggle _), ← hr]

lemma spread_toggle (p : ℕ → Prob) (h : ∀ i, (∀ j, i ≠ 2*j) → (p i : ℝ) = 1/2)
    (i : ℕ) : (spread (law p)).map (toggle i) = spread (law p) := by
  rw [spread, Measure.map_sum (measurable_toggle _).aemeasurable]
  by_cases he : ∃ j, i = 2*j
  · obtain ⟨j, rfl⟩ := he
    let e := Function.Involutive.toPerm _ (symmDiff_right_involutive ({j} : Finset ℕ))
    ext A hA
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    simp only [toggle_even]
    exact e.tsum_eq (fun F => piece (law p) F A)
  · push Not at he
    simp only [toggle_odd _ i _ he (toggle_fair p i (h i he))]

lemma spread_switches (p : ℕ → Prob) (h : ∀ i, (∀ j, i ≠ 2*j) → (p i : ℝ) = 1/2)
    (F : Finset ℕ) : (spread (law p)).map (switches F) = spread (law p) := by
  induction F using Finset.induction_on with
  | empty =>
    have : switches ∅ = id := by funext x i; simp [switches]
    rw [this, Measure.map_id]
  | @insert i F hi ih =>
    rw [switches_insert i F hi, ← Measure.map_map (measurable_toggle _) (measurable_switches _),
      ih, spread_toggle p h]

end Coin479581

namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Function

lemma switches_iff (F : Finset ℕ) (x y : Seq) :
    y = switches F x ↔ ∀ i, i ∈ F ↔ y i ≠ x i := by
  constructor
  · intro h i
    rw [h]
    by_cases hi : i ∈ F <;> cases hx : x i <;> simp [switches, hi, hx]
  · intro h
    funext i
    simp only [switches, h i]
    cases y i <;> cases x i <;> decide

lemma switches_invol (F : Finset ℕ) : Function.Involutive (switches F) := by
  intro x
  funext i
  by_cases hi : i ∈ F <;> simp [switches, hi]

/-- Every measurable bijection with measurable inverse that changes only finitely
many bits at each input preserves a measure invariant under finite flips. -/
lemma preserve_full {ρ : Measure Seq} (hinv : ∀ F, ρ.map (switches F) = ρ)
    (g : Equiv.Perm Seq) (hg : Measurable g) (hg' : Measurable g.symm)
    (hfin : ∀ x, {i | g x i ≠ x i}.Finite)
    (A : Set Seq) (hA : MeasurableSet A) : ρ (g ⁻¹' A) = ρ A := by
  classical
  let D (F : Finset ℕ) := (g ⁻¹' A) ∩ {x | g x = switches F x}
  have md (F) : MeasurableSet (D F) :=
    (hg hA).inter (measurableSet_eq_fun hg (measurable_switches F))
  have dis : Pairwise (Disjoint on D) := by
    intro F G h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h (Finset.ext fun i => ((switches_iff _ _ _).mp hx.2 i).trans
      ((switches_iff _ _ _).mp hy.2 i).symm)
  have cov : (⋃ F, D F) = g ⁻¹' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨F,hF⟩ := mem_iUnion.mp hx
      exact hF.1
    · intro hx
      exact mem_iUnion.mpr ⟨(hfin x).toFinset, hx, (switches_iff _ _ _).mpr
        (fun i => Set.Finite.mem_toFinset _)⟩
  have move (F) : g.symm ⁻¹' D F = switches F ⁻¹' D F := by
    have he (x) (hx : x ∈ D F) : g x = switches F x := hx.2
    ext x
    constructor
    · intro hx
      have h := he _ hx
      rw [g.apply_symm_apply] at h
      rw [mem_preimage, show switches F x = g.symm x from (switches_invol F).eq_iff.mpr h]
      exact hx
    · intro hx
      have h := he _ hx
      rw [switches_invol F x] at h
      rw [mem_preimage, ← show switches F x = g.symm x from g.eq_symm_apply.mpr h]
      exact hx
  have cov' : (⋃ F, g.symm ⁻¹' D F) = A := by
    rw [← preimage_iUnion, cov]
    ext x
    simp
  have dis' : Pairwise (Disjoint on fun F => g.symm ⁻¹' D F) :=
    fun _ _ h => (dis h).preimage _
  calc
    ρ (g ⁻¹' A) = ∑' F, ρ (D F) := by rw [← cov, measure_iUnion dis md]
    _ = ∑' F, ρ (g.symm ⁻¹' D F) := by
      apply tsum_congr
      intro F
      rw [move, ← Measure.map_apply (measurable_switches F) (md F), hinv]
    _ = ρ A := by rw [← measure_iUnion dis' (fun F => hg' (md F)), cov']

end Coin479581

namespace Coin479581

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

open scoped Topology

def odds (i : ℕ) : Set.Ioc (0 : ℝ) 1 :=
  if i % 2 = 0 then ⟨(1/2 : ℝ) ^ (i/2) * (1/4), by
    constructor
    · positivity
    · have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := i/2)
      linarith⟩
  else ⟨1, by simp⟩

lemma even_odds (i : ℕ) : (odds (2*i) : ℝ) = (1/2 : ℝ)^i * (1/4) := by
  simp [odds]

lemma cluster_odds : MapClusterPt 0 atTop (fun i => (odds i : ℝ)) := by
  have ht : Tendsto (fun i : ℕ => 2 * i) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hz : Tendsto (fun i : ℕ => (odds (2*i) : ℝ)) atTop (𝓝 0) := by
    simp only [even_odds]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const (1/4 : ℝ)
  exact MapClusterPt.of_comp ht hz.mapClusterPt

def prob (i : ℕ) : Prob :=
  ⟨(odds i : ℝ) / (1 + odds i), by
    have h := (odds i).property.1
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩

lemma prob_bounds (i) : 0 < (prob i : ℝ) ∧ (prob i : ℝ) < 1 := by
  have h := (odds i).property.1
  simp only [prob]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma prob_fair (i : ℕ) (hi : ∀ j, i ≠ 2*j) : (prob i : ℝ) = 1/2 := by
  have h : i % 2 ≠ 0 := by specialize hi (i/2); omega
  norm_num [prob, odds, h]

lemma even_true (i : ℕ) : law prob {x | x (2*i) = true} ≤
    ENNReal.ofReal ((1/2 : ℝ)^i * (1/4)) := by
  change law prob ((fun x : Seq => x (2*i)) ⁻¹' {true}) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    law, Measure.infinitePi_map_eval, coin,
    bernoulliMeasure_apply _ (measurableSet_singleton _)]
  simp only [mem_singleton_iff, ↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  apply ENNReal.ofReal_le_ofReal
  change (odds (2*i) : ℝ) / (1 + odds (2*i)) ≤ _
  rw [← even_odds]
  have h := (odds (2*i)).property.1
  exact div_le_self h.le (by linarith)

lemma slice_pos : law prob (slice ∅) ≠ 0 := by
  have hsub : (slice ∅)ᶜ ⊆ ⋃ i, {x : Seq | x (2*i) = true} := by
    intro x hx
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hn
    exact hx fun i => by simp [hn i]
  have hsum : (∑' i : ℕ, ENNReal.ofReal ((1/2 : ℝ)^i * (1/4))) < 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).mul_right _),
      tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hlt : law prob (slice ∅)ᶜ < 1 :=
    (measure_mono hsub).trans_lt ((measure_iUnion_le _).trans_lt
      ((ENNReal.tsum_le_tsum even_true).trans_lt hsum))
  intro h0
  rw [measure_compl (mslice _) (measure_ne_top _ _), h0, tsub_zero, measure_univ] at hlt
  exact lt_irrefl _ hlt


lemma prob_no_atoms : NullSingletonClass (law prob) := by
  constructor
  intro x
  let half := ENNReal.ofReal (1/2)
  have he (i : ℕ) : coin (prob (2*i+1)) {x (2*i+1)} = half := by
    have hh := prob_fair (2*i+1) (fun j => by omega)
    rw [coin, bernoulliMeasure_apply _ (measurableSet_singleton _)]
    cases x (2*i+1) <;>
      simp only [mem_singleton_iff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hh,
        half]
    norm_num
  have bound (n : ℕ) : law prob {x} ≤ half^n := by
    let s := (Finset.range n).image (fun i => 2*i+1)
    have hc : s.card = n := by
      rw [show s = _ from rfl, Finset.card_image_of_injective _ (fun i j h => by omega),
        Finset.card_range]
    calc
      _ ≤ law prob ((s : Set ℕ).pi (fun j => {x j})) :=
        measure_mono (singleton_subset_iff.mpr fun _ _ => rfl)
      _ = ∏ j ∈ s, half := by
        rw [law, Measure.infinitePi_pi _ (fun _ _ => .of_discrete)]
        apply Finset.prod_congr rfl
        intro j hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
        exact he i
      _ = _ := by rw [Finset.prod_const, hc]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show half < 1 by norm_num [half]))
    (Eventually.of_forall bound))

end Coin479581

open Coin479581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479581.main) := by
  intro h
  obtain ⟨q, H, hac, _, hfull, herg⟩ := h odds cluster_odds prob_no_atoms
  change law prob ≪ law q at hac
  change ErgodicSMul H Seq (law q) at herg
  let : ErgodicSMul H Seq (law q) := herg
  let : SigmaFinite (spread (law prob)) := spread_sigma _
  have bound : spread (law prob) univ < ∞ := by
    refine finite_of_ergodic H (fun g hg => (hfull g hg).1) ?_
      ((spread_ac prob prob_bounds).trans hac)
    intro g hg
    apply preserve_full (spread_switches prob prob_fair) g (hfull g hg).1
      (hfull _ (H.inv_mem hg)).1
    intro x
    obtain ⟨π, hπ, hact⟩ := (hfull g hg).2 x
    apply hπ.subset
    intro i hi he
    exact hi ((hact i).trans (congrArg x he))
  rw [spread_univ _ slice_pos] at bound
  exact lt_irrefl _ bound
