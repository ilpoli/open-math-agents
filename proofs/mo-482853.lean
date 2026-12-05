import OMAStatements.S_mo_482853

open OMA.S_mo_482853

open MeasureTheory

/-!
Suppose `X i` is not in the interior of `E`. The interior is nonempty (a convex set with empty
interior is its own frontier, a Lebesgue null set, which would force `ν = 0`). Separate `X i` from
the interior by a continuous linear `f`: `f ≤ c := f (X i)` on `E`, and `{f = c}` is a proper
hyperplane, so `ν {f = c} = 0`. Testing the convex order against `φ_t = max 0 (f - c + t)`:
`p i * t ≤ ∑ p j φ_t (X j) ≤ ∫ φ_t dν ≤ t * ν (E ∩ {f > c - t})`, so `p i ≤ ν (E ∩ {f > c - t})`
for every `t > 0`; these sets decrease to a subset of `{f = c}`, so `p i ≤ 0`, a contradiction.
-/

private lemma phi_convex (f : Plane →L[ℝ] ℝ) (c t : ℝ) :
    ConvexOn ℝ Set.univ (fun y => max 0 (f y - c + t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  apply max_le
  · have h1 : 0 ≤ a * max 0 (f x - c + t) := mul_nonneg ha (le_max_left _ _)
    have h2 : 0 ≤ b * max 0 (f y - c + t) := mul_nonneg hb (le_max_left _ _)
    linarith
  · calc a * f x + b * f y - c + t = a * (f x - c + t) + b * (f y - c + t) := by
          linear_combination (c - t) * hab
      _ ≤ a * max 0 (f x - c + t) + b * max 0 (f y - c + t) := by
          gcongr <;> exact le_max_right _ _

theorem OMA.solution : type_of% @OMA.S_mo_482853.main := by
  intro E hEc hEconv n p hp hsum ν hν hνE hνac X hXE hco i
  by_contra hXi
  have hae : ∀ᵐ y ∂ν, y ∈ E := by
    rw [ae_iff]
    exact hνE
  -- the interior of `E` is nonempty
  have hint : (interior E).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hfr : frontier E = E := by
      rw [frontier, hEc.isClosed.closure_eq, hne, Set.sdiff_empty]
    have h0 : volume E = 0 := by
      rw [← hfr]
      exact hEconv.addHaar_frontier volume
    have hνE0 : ν E = 0 := hνac h0
    have h1 : ν Set.univ ≤ ν E + ν Eᶜ := by
      rw [← Set.union_compl_self E]
      exact measure_union_le _ _
    rw [hνE0, hνE, measure_univ] at h1
    simp at h1
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hEconv.interior isOpen_interior hXi
  set c := f (X i) with hc
  have hle : ∀ y ∈ E, f y ≤ c := by
    have hsub : E ⊆ closure (interior E) := by
      rw [hEconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure
    have hclosed : IsClosed {y | f y ≤ c} := isClosed_le f.continuous continuous_const
    have hin : interior E ⊆ {y | f y ≤ c} := fun y hy => (hf y hy).le
    exact fun y hy => (hclosed.closure_subset_iff.2 hin) (hsub hy)
  have hfne : f ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [hc] at this
    simp [h0] at this
  -- the hyperplane `{f = c}` is null
  have hnull : volume {y : Plane | f y = c} = 0 := by
    let A : AffineSubspace ℝ Plane :=
      AffineSubspace.mk' (X i) (LinearMap.ker (f : Plane →ₗ[ℝ] ℝ))
    have hsub : {y : Plane | f y = c} ⊆ (A : Set Plane) := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      show y -ᵥ X i ∈ LinearMap.ker (f : Plane →ₗ[ℝ] ℝ)
      rw [LinearMap.mem_ker, vsub_eq_sub, ContinuousLinearMap.coe_coe, map_sub, hy, hc, sub_self]
    have hA : A ≠ ⊤ := by
      intro hA
      have hd := congrArg AffineSubspace.direction hA
      rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hd
      apply hfne
      ext v
      have hv : v ∈ LinearMap.ker (f : Plane →ₗ[ℝ] ℝ) := by
        rw [hd]
        exact Submodule.mem_top
      simpa using hv
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hA)
  have hνnull : ν {y : Plane | f y = c} = 0 := hνac hnull
  -- the key inequality for every `t > 0`
  have key : ∀ t : ℝ, 0 < t → p i ≤ ν.real (E ∩ {y | c - t < f y}) := by
    intro t ht
    have hconv := hco (fun y => max 0 (f y - c + t)) (phi_convex f c t)
    have hlhs : p i * t ≤ ∑ j, p j * max 0 (f (X j) - c + t) := by
      have h1 : p i * max 0 (f (X i) - c + t) = p i * t := by
        rw [← hc, sub_self, zero_add, max_eq_right ht.le]
      rw [← h1]
      exact Finset.single_le_sum (f := fun j => p j * max 0 (f (X j) - c + t))
        (fun j _ => mul_nonneg (hp j).le (le_max_left _ _)) (Finset.mem_univ i)
    have hmeas : MeasurableSet (E ∩ {y | c - t < f y}) :=
      hEc.isClosed.measurableSet.inter (measurableSet_lt measurable_const f.measurable)
    have hrhs : ∫ y, max 0 (f y - c + t) ∂ν ≤
        ∫ y, (E ∩ {y | c - t < f y}).indicator (fun _ => t) y ∂ν := by
      apply integral_mono_ae
      · refine Integrable.mono' (integrable_const t) ?_ ?_
        · exact (continuous_const.max ((f.continuous.sub continuous_const).add
            continuous_const)).aestronglyMeasurable
        · filter_upwards [hae] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le ht.le (by linarith [hle y hy])
      · exact (integrable_const t).indicator hmeas
      · filter_upwards [hae] with y hy
        by_cases h : c - t < f y
        · rw [Set.indicator_of_mem (Set.mem_inter hy (show y ∈ {y | c - t < f y} from h))]
          exact max_le ht.le (by linarith [hle y hy])
        · rw [Set.indicator_of_notMem (fun h' => h h'.2)]
          exact max_le le_rfl (by linarith)
    rw [integral_indicator_const t hmeas, smul_eq_mul] at hrhs
    have htot : p i * t ≤ ν.real (E ∩ {y | c - t < f y}) * t := hlhs.trans (hconv.trans hrhs)
    exact le_of_mul_le_mul_right htot ht
  -- pass to the limit `t = 1 / (m + 1) → 0`
  let A : ℕ → Set Plane := fun m => E ∩ {y | c - 1 / ((m : ℝ) + 1) < f y}
  have hAmeas : ∀ m, MeasurableSet (A m) := fun m =>
    hEc.isClosed.measurableSet.inter (measurableSet_lt measurable_const f.measurable)
  have hanti : Antitone A := by
    intro m k hmk y hy
    have h2 : c - 1 / ((k : ℝ) + 1) < f y := hy.2
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact ⟨hy.1, show c - 1 / ((m : ℝ) + 1) < f y by linarith⟩
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun m => (hAmeas m).nullMeasurableSet)
    hanti ⟨0, measure_ne_top ν _⟩
  have hinter : ν (⋂ m, A m) = 0 := by
    apply measure_mono_null _ hνnull
    intro y hy
    rw [Set.mem_iInter] at hy
    have hyE := (hy 0).1
    show f y = c
    apply le_antisymm (hle y hyE)
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    have := (hy m).2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  rw [hinter] at hlim
  have hge : ∀ m, ENNReal.ofReal (p i) ≤ (ν ∘ A) m := by
    intro m
    have := key (1 / ((m : ℝ) + 1)) (by positivity)
    rw [Function.comp_apply, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)]
    exact this
  have h0 := ge_of_tendsto' hlim hge
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  linarith [hp i]
