import OMAStatements.S_mo_405958

/-!
The site factorization is the independence observation in Vilhelm Agdur's MathOverflow answer
(https://mathoverflow.net/a/405986). For one site, represent Gibbs sampling by an exponential
race. The conditional mean energy decreases with the winning time, and an additional spin
reweights the winning-time distribution by a decreasing survival function.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set

namespace OMA_mo_405958

private noncomputable def gaussian : Measure ℝ := gaussianReal 0 1

private instance : IsProbabilityMeasure gaussian :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

private noncomputable def rows (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => gaussian)

private instance (k : ℕ) : IsProbabilityMeasure (rows k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin k => gaussian)))

private lemma gaussian_first_moment : Integrable (fun x : ℝ => x) gaussian :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)

private noncomputable def weight (β x : ℝ) : ℝ := Real.exp (β * x)

private noncomputable def total {k : ℕ} (β : ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, weight β (x i)

private lemma total_pos {k : ℕ} [Nonempty (Fin k)] (β : ℝ) (x : Fin k → ℝ) :
    0 < total β x :=
  Finset.sum_pos (fun i _ => Real.exp_pos (β * x i)) Finset.univ_nonempty

private lemma weight_le_total {k : ℕ} (β : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    weight β (x i) ≤ total β x :=
  Finset.single_le_sum (fun j _ => (Real.exp_pos (β * x j)).le) (Finset.mem_univ i)

private noncomputable def rowMoment {k : ℕ} (β : ℝ) (g : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, g (x i) * (weight β (x i) / total β x)

private lemma rowTerm_integrable {k : ℕ} [Nonempty (Fin k)] (β : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hi : Integrable g gaussian) (i : Fin k) :
    Integrable (fun x : Fin k → ℝ => g (x i) * (weight β (x i) / total β x)) (rows k) := by
  apply (integrable_comp_eval (i := i) hi).norm.mono' (f := fun x : Fin k → ℝ =>
    g (x i) * (weight β (x i) / total β x))
  · exact Measurable.aestronglyMeasurable (by unfold total weight; fun_prop)
  · filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ weight β (x i) / total β x from
      div_nonneg (Real.exp_pos _).le (total_pos β x).le)]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (total_pos β x)).2
      (weight_le_total β x i))

private lemma rowMoment_integrable {k : ℕ} [Nonempty (Fin k)] (β : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hi : Integrable g gaussian) :
    Integrable (rowMoment (k := k) β g) (rows k) :=
  integrable_finsetSum _ (fun i _ => rowTerm_integrable β hg hi i)

private lemma coordinate_product {n : ℕ} (i : Fin n) (a c : Fin n → ℝ) :
    c i * (∏ j, a j) = ∏ j, (if j = i then c j * a j else a j) := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then c j * a j else a j) (Finset.mem_univ i), if_pos rfl, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

/-- The Gibbs distribution for a sum of site energies is the product of the site distributions. -/
private lemma factor_energy {n k : ℕ} [Nonempty (Fin k)] (β : ℝ)
    (z : Fin n → Fin k → ℝ) :
    (∑ j : Fin n → Fin k, OMA.S_mo_405958.energy z j *
        Real.exp (β * OMA.S_mo_405958.energy z j)) /
      (∑ j : Fin n → Fin k, Real.exp (β * OMA.S_mo_405958.energy z j)) =
      ∑ i, rowMoment β (fun x => x) (z i) := by
  let q (i : Fin n) (a : Fin k) := weight β (z i a) / total β (z i)
  have hq (i : Fin n) : ∑ a, q i a = 1 := by
    exact (Finset.sum_div _ _ _).symm.trans (div_self (total_pos β (z i)).ne')
  have hexp (j : Fin n → Fin k) :
      Real.exp (β * OMA.S_mo_405958.energy z j) = ∏ i, weight β (z i (j i)) := by
    rw [OMA.S_mo_405958.energy, Finset.mul_sum, Real.exp_sum]
    rfl
  have hpartition :
      (∑ j : Fin n → Fin k, Real.exp (β * OMA.S_mo_405958.energy z j)) =
      ∏ i, total β (z i) := by
    simp_rw [hexp]
    exact (Fintype.prod_sum (fun i a => weight β (z i a))).symm
  rw [hpartition, Finset.sum_div]
  simp_rw [hexp, mul_div_assoc, ← Finset.prod_div_distrib]
  change (∑ j : Fin n → Fin k, (∑ i, z i (j i)) * ∏ i, q i (j i)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hproduct (j : Fin n → Fin k) :
      z i (j i) * (∏ r, q r (j r)) =
        ∏ r, (if r = i then z r (j r) * q r (j r) else q r (j r)) :=
    coordinate_product i (fun r => q r (j r)) (fun r => z r (j r))
  simp_rw [hproduct]
  rw [← Fintype.prod_sum (fun j a => if j = i then z j a * q j a else q j a)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => ∑ a, if j = i then z j a * q j a else q j a) (Finset.mem_univ i)]
  have hrest : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      ∑ a, if j = i then z j a * q j a else q j a) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simpa only [if_neg (Finset.ne_of_mem_erase hj)] using hq j
  simp only [hrest, mul_one]
  rfl

private lemma expected_eq_row {n k : ℕ} [Nonempty (Fin k)] (β : ℝ) :
    OMA.S_mo_405958.expectedEnergy n k β =
      (n : ℝ) * ∫ x, rowMoment β (fun y => y) x ∂rows k := by
  change (∫ z, _ ∂Measure.pi (fun _ : Fin n => rows k)) = _
  simp_rw [factor_energy]
  have hi := rowMoment_integrable (k := k) β measurable_id gaussian_first_moment
  rw [integral_finsetSum _ (f := fun i (z : Fin n → Fin k → ℝ) =>
    rowMoment β (fun y => y) (z i)) (fun i _ => integrable_comp_eval (i := i) hi)]
  have he (i : Fin n) : (∫ z, rowMoment β (fun y => y) (z i)
      ∂Measure.pi (fun _ : Fin n => rows k)) =
        ∫ x, rowMoment β (fun y => y) x ∂rows k :=
    integral_comp_eval (i := i) hi.aestronglyMeasurable
  simp_rw [he]
  simp [nsmul_eq_mul]

/-- Integrating a symmetrized two-variable inequality compares the products of the means. -/
private lemma integral_cross {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c d : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, b x * c y + c x * b y ≤ d x * a y + a x * d y) :
    (∫ x, b x ∂μ) * (∫ x, c x ∂μ) ≤ (∫ x, d x ∂μ) * (∫ x, a x ∂μ) := by
  have hinner : ∀ᵐ x ∂μ,
      b x * (∫ y, c y ∂μ) + c x * (∫ y, b y ∂μ) ≤
        d x * (∫ y, a y ∂μ) + a x * (∫ y, d y ∂μ) := by
    filter_upwards [h] with x hx
    have := integral_mono_ae ((hc.const_mul (b x)).add (hb.const_mul (c x)))
      ((ha.const_mul (d x)).add (hd.const_mul (a x))) hx
    simp only [Pi.add_apply] at this
    rw [integral_add (hc.const_mul _) (hb.const_mul _),
      integral_add (ha.const_mul _) (hd.const_mul _)] at this
    simpa only [integral_const_mul] using this
  have := integral_mono_ae ((hb.mul_const _).add (hc.mul_const _))
    ((hd.mul_const _).add (ha.mul_const _)) hinner
  simp only [Pi.add_apply] at this
  rw [integral_add (hb.mul_const _) (hc.mul_const _),
    integral_add (hd.mul_const _) (ha.mul_const _)] at this
  simp only [integral_mul_const] at this
  linarith only [this, mul_comm (∫ x, b x ∂μ) (∫ x, c x ∂μ),
    mul_comm (∫ x, d x ∂μ) (∫ x, a x ∂μ)]

private noncomputable def timeMeasure : Measure ℝ :=
  volume.restrict (Ioi 0)

private instance : SigmaFinite timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

private noncomputable def decay (β t x : ℝ) : ℝ :=
  Real.exp (-(t * weight β x))

private noncomputable def density (β t x : ℝ) : ℝ :=
  weight β x * decay β t x

private noncomputable def survival (β t : ℝ) : ℝ :=
  ∫ x, decay β t x ∂gaussian

private noncomputable def tilted (β : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, g x * density β t x ∂gaussian

private lemma exp_time_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ => Real.exp (-(t * s))) timeMeasure := by
  change IntegrableOn (fun t : ℝ => Real.exp (-(t * s))) (Ioi 0) volume
  simpa only [mul_comm s] using
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => Real.exp (-u)) 0 hs).2
      (by simpa only [mul_zero] using integrableOn_exp_neg_Ioi 0)

private lemma exp_time_integral {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ, Real.exp (-(t * s)) ∂timeMeasure) = s⁻¹ := by
  simpa only [timeMeasure, zero_mul, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using
    integral_comp_mul_right_Ioi (fun u : ℝ => Real.exp (-u)) 0 hs

private lemma kernel_integrable {m : ℕ} (β : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hi : Integrable g gaussian) (i : Fin (m + 1)) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
      (g (p.1 i) * weight β (p.1 i)) * Real.exp (-(p.2 * total β p.1)))
      ((rows (m + 1)).prod timeMeasure) := by
  have hm : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
      (g (p.1 i) * weight β (p.1 i)) * Real.exp (-(p.2 * total β p.1))) := by
    unfold total weight
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards with x
    exact (exp_time_integrable (total_pos β x)).const_mul (g (x i) * weight β (x i))
  · apply (integrable_comp_eval (i := i) hi).norm.mono' hm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    change (∫ t, ‖(g (x i) * weight β (x i)) * Real.exp (-(t * total β x))‖
      ∂timeMeasure) ≤ ‖g (x i)‖
    have hnorm (t : ℝ) :
        ‖(g (x i) * weight β (x i)) * Real.exp (-(t * total β x))‖ =
          ‖g (x i) * weight β (x i)‖ * Real.exp (-(t * total β x)) := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp_rw [hnorm]
    rw [integral_const_mul, exp_time_integral (total_pos β x), norm_mul,
      Real.norm_of_nonneg (show 0 ≤ weight β (x i) from (Real.exp_pos _).le),
      mul_assoc, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (total_pos β x)).2
      (weight_le_total β x i))

private lemma kernel_row_integral {m : ℕ} (β t : ℝ) (g : ℝ → ℝ)
    (i : Fin (m + 1)) :
    (∫ x, (g (x i) * weight β (x i)) * Real.exp (-(t * total β x)) ∂rows (m + 1)) =
      tilted β g t * survival β t ^ m := by
  change (∫ x, _ ∂Measure.pi (fun _ : Fin (m + 1) => gaussian)) = _
  rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussian) i).symm.integral_comp']
  have h (p : ℝ × (Fin m → ℝ)) :
      let x := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm p
      (g (x i) * weight β (x i)) * Real.exp (-(t * total β x)) =
        (g p.1 * density β t p.1) * ∏ j, decay β t (p.2 j) := by
    dsimp only
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    change (g (i.insertNth (α := fun _ => ℝ) p.1 p.2 i) * weight β (i.insertNth (α := fun _ => ℝ) p.1 p.2 i)) *
      Real.exp (-(t * total β (i.insertNth (α := fun _ => ℝ) p.1 p.2))) = _
    unfold total density decay
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, mul_add, neg_add, Real.exp_add]
    simp only [Fin.insertNth_apply_succAbove, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    ring
  calc
    _ = ∫ p : ℝ × (Fin m → ℝ), (g p.1 * density β t p.1) * ∏ j, decay β t (p.2 j)
        ∂gaussian.prod (rows m) :=
      integral_congr_ae (Filter.Eventually.of_forall h)
    _ = (∫ x, g x * density β t x ∂gaussian) *
        (∫ y : Fin m → ℝ, ∏ j, decay β t (y j) ∂rows m) :=
      integral_prod_mul (fun x => g x * density β t x)
        (fun y : Fin m → ℝ => ∏ j, decay β t (y j))
    _ = _ := by
      unfold rows
      rw [integral_fintype_prod_eq_pow (decay β t)]
      simp [tilted, survival]

/-- Integrating the exponential race density over time gives the Gibbs probabilities. -/
private lemma row_representation {m : ℕ} (β : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hi : Integrable g gaussian) :
    Integrable (fun t => tilted β g t * survival β t ^ m) timeMeasure ∧
      (∫ x, rowMoment (k := m + 1) β g x ∂rows (m + 1)) =
        (↑(m + 1) : ℝ) * ∫ t, tilted β g t * survival β t ^ m ∂timeMeasure := by
  have hk (i : Fin (m + 1)) := kernel_integrable β hg hi i
  constructor
  · refine (hk 0).integral_prod_right.congr ?_
    exact Filter.Eventually.of_forall fun t => kernel_row_integral β t g 0
  · unfold rowMoment
    rw [integral_finsetSum _ (f := fun i (x : Fin (m + 1) → ℝ) =>
      g (x i) * (weight β (x i) / total β x)) (fun i _ => rowTerm_integrable β hg hi i)]
    have hi' (i : Fin (m + 1)) :
        (∫ x, g (x i) * (weight β (x i) / total β x) ∂rows (m + 1)) =
          ∫ t, tilted β g t * survival β t ^ m ∂timeMeasure := by
      calc
        _ = ∫ x : Fin (m + 1) → ℝ, ∫ t,
            (g (x i) * weight β (x i)) * Real.exp (-(t * total β x)) ∂timeMeasure
            ∂rows (m + 1) := by
          congr 1 with x
          rw [integral_const_mul, exp_time_integral (total_pos β x), div_eq_mul_inv, mul_assoc]
        _ = ∫ t, tilted β g t * survival β t ^ m ∂timeMeasure := by
          rw [integral_integral_swap (hk i)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t => kernel_row_integral β t g i)
    simp [hi', nsmul_eq_mul]

private lemma weight_pos (β x : ℝ) : 0 < weight β x := Real.exp_pos _

private lemma density_nonneg (β t x : ℝ) : 0 ≤ density β t x :=
  mul_nonneg (weight_pos β x).le (Real.exp_pos _).le

private lemma density_integrable {β t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : Measurable g) (hi : Integrable g gaussian) :
    Integrable (fun x => g x * density β t x) gaussian := by
  apply (hi.norm.mul_const (t⁻¹ * Real.exp (-1))).mono'
    (Measurable.aestronglyMeasurable (by unfold density decay weight; fun_prop))
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (density_nonneg β t x)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← div_eq_inv_mul, le_div_iff₀ ht, mul_comm]
  simpa only [density, decay, mul_assoc] using Real.mul_exp_neg_le_exp_neg_one (t * weight β x)

private lemma survival_nonneg (β t : ℝ) : 0 ≤ survival β t :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

private lemma survival_antitone (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    survival β t ≤ survival β s := by
  have hint (u : ℝ) (hu : 0 ≤ u) : Integrable (decay β u) gaussian := by
    refine (integrable_const (1 : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by unfold decay weight; fun_prop)) ?_
    filter_upwards with x
    rw [decay, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hu (weight_pos β x).le)
  refine integral_mono_ae (hint t (hs.trans hst)) (hint s hs) ?_
  filter_upwards with x
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (weight_pos β x).le))

/-- Later exponential race times tilt the distribution toward smaller energies. -/
private lemma tilted_antitone {β : ℝ} (hβ : 0 ≤ β) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    tilted β (fun x => x) t * tilted β (fun _ => 1) s ≤
      tilted β (fun x => x) s * tilted β (fun _ => 1) t := by
  have ht := hs.trans_le hst
  have h (u : ℝ) (hu : 0 < u) :=
    density_integrable (β := β) hu measurable_id gaussian_first_moment
  have h₁ (u : ℝ) (hu : 0 < u) :=
    density_integrable (β := β) hu (measurable_const (a := (1 : ℝ))) (integrable_const (1 : ℝ))
  apply integral_cross (h₁ t ht) (h t ht) (h₁ s hs) (h s hs)
  filter_upwards with x
  filter_upwards with y
  have hfactor (z : ℝ) : density β t z = density β s z * decay β (t - s) z := by
    unfold density decay
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hdecay : Antitone (decay β (t - s)) := by
    intro u v huv
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hst)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hβ)
  have hsign : 0 ≤ (x - y) * (decay β (t - s) y - decay β (t - s) x) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr (hdecay hxy))
    · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hdecay hyx))
  simp only [id_eq, one_mul, hfactor]
  apply sub_nonneg.mp
  calc
    _ = (x - y) * (decay β (t - s) y - decay β (t - s) x) *
          (density β s x * density β s y) := by ring
    _ ≥ 0 := mul_nonneg hsign (mul_nonneg (density_nonneg β s x) (density_nonneg β s y))

private lemma normalizing_integral (β : ℝ) (m : ℕ) :
    (↑(m + 1) : ℝ) * (∫ t, tilted β (fun _ => 1) t * survival β t ^ m ∂timeMeasure) = 1 := by
  rw [← (row_representation (m := m) β measurable_const (integrable_const (1 : ℝ))).2]
  have h (x : Fin (m + 1) → ℝ) : rowMoment β (fun _ => 1) x = 1 := by
    unfold rowMoment
    simp only [one_mul, ← Finset.sum_div]
    exact div_self (total_pos β x).ne'
  simp [h]

private lemma row_monotone (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∫ x, rowMoment β (fun y => y) x ∂rows (m + 1)) ≤
      ∫ x, rowMoment β (fun y => y) x ∂rows ((m + 1) + 1) := by
  let a (j : ℕ) (t : ℝ) := tilted β (fun _ => 1) t * survival β t ^ j
  let b (j : ℕ) (t : ℝ) := tilted β (fun x => x) t * survival β t ^ j
  have ha (j : ℕ) : Integrable (a j) timeMeasure :=
    (row_representation (m := j) β measurable_const (integrable_const (1 : ℝ))).1
  have hb (j : ℕ) : Integrable (b j) timeMeasure :=
    (row_representation (m := j) β measurable_id gaussian_first_moment).1
  have hcross := integral_cross (ha m) (hb m) (ha (m + 1)) (hb (m + 1))
  have hpair : ∀ᵐ x ∂timeMeasure, ∀ᵐ y ∂timeMeasure,
      b m x * a (m + 1) y + a (m + 1) x * b m y ≤
        b (m + 1) x * a m y + a m x * b (m + 1) y := by
    have hpos : ∀ᵐ t ∂timeMeasure, 0 < t :=
      ae_restrict_mem (μ := volume) measurableSet_Ioi
    filter_upwards [hpos] with x hx
    filter_upwards [hpos] with y hy
    have hsign : 0 ≤
        (tilted β (fun u => u) x * tilted β (fun _ => 1) y -
          tilted β (fun _ => 1) x * tilted β (fun u => u) y) *
          (survival β x - survival β y) := by
      rcases le_total x y with hxy | hyx
      · apply mul_nonneg _ (sub_nonneg.mpr (survival_antitone β hx.le hxy))
        apply sub_nonneg.mpr
        simpa only [mul_comm (tilted β (fun _ => 1) x)] using tilted_antitone hβ hx hxy
      · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (survival_antitone β hy.le hyx))
        apply sub_nonpos.mpr
        simpa only [mul_comm (tilted β (fun _ => 1) x)] using tilted_antitone hβ hy hyx
    apply sub_nonneg.mp
    calc
      _ = ((tilted β (fun u => u) x * tilted β (fun _ => 1) y -
          tilted β (fun _ => 1) x * tilted β (fun u => u) y) *
          (survival β x - survival β y)) * (survival β x ^ m * survival β y ^ m) := by
        dsimp only [a, b]
        simp only [pow_succ]
        ring
      _ ≥ 0 := mul_nonneg hsign (mul_nonneg (pow_nonneg (survival_nonneg β x) _)
        (pow_nonneg (survival_nonneg β y) _))
  have hp := hcross hpair
  have hn (j : ℕ) : (↑(j + 1) : ℝ) * (∫ t, a j t ∂timeMeasure) = 1 :=
    normalizing_integral β j
  rw [(row_representation (m := m) β (g := fun y : ℝ => y) measurable_id gaussian_first_moment).2,
    (row_representation (m := m + 1) β (g := fun y : ℝ => y) measurable_id gaussian_first_moment).2]
  change (↑(m + 1) : ℝ) * (∫ t, b m t ∂timeMeasure) ≤
    (↑((m + 1) + 1) : ℝ) * (∫ t, b (m + 1) t ∂timeMeasure)
  calc
    _ = ((↑(m + 1) : ℝ) * ↑((m + 1) + 1)) *
        ((∫ t, b m t ∂timeMeasure) * (∫ t, a (m + 1) t ∂timeMeasure)) := by
      rw [← mul_mul_mul_comm, hn (m + 1), mul_one]
    _ ≤ ((↑(m + 1) : ℝ) * ↑((m + 1) + 1)) *
        ((∫ t, b (m + 1) t ∂timeMeasure) * (∫ t, a m t ∂timeMeasure)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      rw [mul_comm (↑(m + 1) : ℝ), ← mul_mul_mul_comm, hn m, mul_one]

end OMA_mo_405958

open OMA_mo_405958 in
theorem OMA.solution : type_of% @OMA.S_mo_405958.main := by
  intro n k _ hk β hβ
  cases k with
  | zero => omega
  | succ m =>
    rw [expected_eq_row, expected_eq_row]
    exact mul_le_mul_of_nonneg_left (row_monotone m hβ) (Nat.cast_nonneg n)
