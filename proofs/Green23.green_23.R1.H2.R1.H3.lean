import OMAReductions.R_Green23_green_23_R1_H2_R1

/-!
# Proof of `Green23.green_23.R1.H2.R1.H3`

Establishes uniform positivity of the Archimedean Type-I Pythagorean sector average
(Frantzikinakis-Klurman-Moreira 2025, Lemma 3.3).
-/

-- Step Green23.green_23.R1.H2.R1.H3: hypothesis H3 of reduction Green23.green_23.R1.H2.R1
-- Credit: @go6602

namespace OMA.P_Green23_green_23_R1_H2_R1_H3

open MeasureTheory Filter
open scoped BigOperators Topology

private noncomputable def wTrap (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ))
  else 0

private lemma wTrap_bounds (δ : ℝ) (m n : ℕ) :
    0 ≤ wTrap δ m n ∧ wTrap δ m n ≤ 1 := by
  unfold wTrap
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_rfl, by norm_num⟩

private noncomputable def pythAvg (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))

private def archSet : Set (ℕ → ℂ) :=
  {f : ℕ → ℂ | ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}

private def archBound (T : ℕ) : Set (ℕ → ℂ) :=
  {f : ℕ → ℂ | ∃ t : ℝ, |t| ≤ (T : ℝ) ∧ ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}

private lemma archBound_mono : Monotone archBound := by
  intro T1 T2 hT f ⟨t, ht, hf⟩
  have hTr : (T1 : ℝ) ≤ (T2 : ℝ) := by exact_mod_cast hT
  exact ⟨t, ht.trans hTr, hf⟩

private lemma iUnion_archBound : (⋃ T : ℕ, archBound T) = archSet := by
  ext f
  simp only [Set.mem_iUnion, archBound, archSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, t, _, hf⟩
    exact ⟨t, hf⟩
  · rintro ⟨t, hf⟩
    obtain ⟨T, hT⟩ := exists_nat_ge |t|
    exact ⟨T, t, hT, hf⟩

private lemma one_mem_archBound (T : ℕ) : (fun _ : ℕ => (1 : ℂ)) ∈ archBound T :=
  ⟨0, by simp, fun _ _ => by simp⟩

private lemma measurableSet_archBound (T : ℕ) : MeasurableSet (archBound T) := by
  have heq : archBound T =
      ⋂ R : ℕ, ⋂ j : ℕ, ⋃ q : {q : ℚ // |(q : ℝ)| ≤ (T : ℝ)},
        ⋂ r ∈ Finset.Icc 1 R,
          {f : ℕ → ℂ | ‖f r - (r : ℂ) ^ (Complex.I * ((q.1 : ℝ) : ℂ))‖ ≤
            1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [archBound, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨t, htT, ht⟩ R j
      have hcont : Continuous (fun s : ℝ =>
          ∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
            (r : ℂ) ^ (Complex.I * (s : ℂ))‖) := by
        refine continuous_finsetSum _ fun r hr => ?_
        have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        refine Continuous.norm (continuous_const.sub ?_)
        exact Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
      have h0 : (∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
          (r : ℂ) ^ (Complex.I * (t : ℂ))‖) = 0 := by simp
      have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t))
        (1 / ((j : ℝ) + 1)) (by positivity)
      rw [h0] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      have hT_approx : ∃ q : ℚ, |(q : ℝ)| ≤ (T : ℝ) ∧ |(q : ℝ) - t| < δ := by
        rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
        · have ht_ge : -(T : ℝ) ≤ t := by linarith [neg_abs_le t]
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ_pos) ht_neg)
          have hq_lt_add : (q : ℝ) < t + δ := lt_of_lt_of_le hq_hi (min_le_left _ _)
          have hq_neg : (q : ℝ) < 0 := lt_of_lt_of_le hq_hi (min_le_right _ _)
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨0, by simp, by simpa using hδ_pos⟩
        · have ht_le : t ≤ (T : ℝ) := (le_abs_self t).trans htT
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (max_lt (sub_lt_self t hδ_pos) (by positivity : (0 : ℝ) < t))
          have hq_gt_sub : t - δ < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
          have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hqT, hqt⟩ := hT_approx
      refine ⟨q, hqT, fun r hr => ?_⟩
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      rw [ht r hr_pos]
      have hd := hδ hqt
      rw [Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hd
      have hterm :
          ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) - (r : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ ≤
            ∑ x ∈ Finset.Icc 1 R,
              ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ :=
        Finset.single_le_sum
          (f := fun x : ℕ =>
            ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖)
          (fun _ _ => norm_nonneg _) hr
      exact hterm.trans hd.le
    · intro happrox
      choose q_seq hq_bound hq_close using fun n : ℕ => happrox n n
      have hmem_Icc : ∀ n : ℕ, ((q_seq n : ℚ) : ℝ) ∈ Set.Icc (-(T : ℝ)) (T : ℝ) :=
        fun n => abs_le.mp (hq_bound n)
      obtain ⟨t, ht_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.isSeqCompact hmem_Icc
      refine ⟨t, abs_le.mpr ht_mem, fun r hr_pos => ?_⟩
      have hlim_pow : Tendsto (fun k : ℕ => (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds ((r : ℂ) ^ (Complex.I * (t : ℂ)))) := by
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hc : Continuous (fun s : ℝ => (r : ℂ) ^ (Complex.I * (s : ℂ))) :=
          Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
        exact hc.continuousAt.tendsto.comp hφ_lim
      have hlim_diff : Tendsto (fun k : ℕ =>
          ‖f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))‖) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop r] with k hk
        have hφk : r ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have h1 := hq_close (φ k) r (Finset.mem_Icc.mpr ⟨hr_pos, hφk⟩)
        have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_trans h1 h2
      have hconst : Tendsto (fun k : ℕ =>
          (f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))) +
            (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds (0 + (r : ℂ) ^ (Complex.I * (t : ℂ)))) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hlim_diff).add hlim_pow
      simp only [sub_add_cancel, zero_add] at hconst
      exact tendsto_nhds_unique tendsto_const_nhds hconst
  rw [heq]
  refine MeasurableSet.iInter fun R => MeasurableSet.iInter fun j =>
    MeasurableSet.iUnion fun q => Finset.measurableSet_biInter (Finset.Icc 1 R) fun r _ => ?_
  exact ((measurable_pi_apply r).sub measurable_const).norm measurableSet_Iic

private lemma pythAvg_measurable (δ : ℝ) (Q N : ℕ) : Measurable (pythAvg δ Q N) := by
  unfold pythAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Finset.Icc 1 N) fun m _ =>
    Finset.measurable_sum (Finset.Icc 1 N) fun n _ => ?_
  exact (measurable_const.mul (measurable_pi_apply _)).mul
    (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))

private lemma cpow_I_eq_exp {a : ℕ} (ha : 0 < a) (t : ℝ) :
    (a : ℂ) ^ (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * ((t * Real.log (a : ℝ) : ℝ) : ℂ)) := by
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero ha0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg a)]
  congr 1
  push_cast
  ring

private lemma arch_norm_one {a : ℕ} (ha : 0 < a) {f : ℕ → ℂ} {t : ℝ}
    (ht : ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) : ‖f a‖ = 1 := by
  rw [ht a ha, cpow_I_eq_exp ha t, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma arch_term_re {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℂ} {t : ℝ}
    (ht : ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) :
    (f a * star (f b)).re = Real.cos (t * Real.log ((a : ℝ) / (b : ℝ))) := by
  rw [ht a ha, ht b hb, cpow_I_eq_exp ha t, cpow_I_eq_exp hb t]
  have hconj : star (Complex.exp (Complex.I * ((t * Real.log (b : ℝ) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((t * Real.log (b : ℝ) : ℝ) : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj, ← Complex.exp_add]
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have harg : Complex.I * ((t * Real.log (a : ℝ) : ℝ) : ℂ) +
      -(Complex.I * ((t * Real.log (b : ℝ) : ℝ) : ℂ)) =
      ((t * Real.log ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [Real.log_div ha' hb']
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma pythAvg_norm_le_one {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hf : f ∈ archSet) : ‖pythAvg δ Q N f‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := hf
  unfold pythAvg
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hN_pos : 0 < (N : ℝ) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hN_pos, mul_one]
  calc
    ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))‖ ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖(wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
      by_cases hmn : 0 < n ∧ n < m
      · obtain ⟨hn, hnm⟩ := hmn
        have hlt_q : Q * n < Q * m + 1 := by nlinarith
        have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
        have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
        have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
        rw [norm_mul, norm_mul, arch_norm_one hr1 ht, norm_star, arch_norm_one hr2 ht,
          mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (wTrap_bounds δ m n).1]
        exact (wTrap_bounds δ m n).2
      · have hw0 : wTrap δ m n = 0 := by simp [wTrap, hmn]
        simp [hw0]
    _ = (N : ℝ) ^ 2 := by simp [Nat.card_Icc, sq]

private lemma pythAvg_re_eq (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) :
    (pythAvg δ Q N f).re =
      ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
  unfold pythAvg
  have hcast : (((N : ℂ) ^ 2)⁻¹ : ℂ) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]

private lemma cos_ge_half_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : (1 / 2 : ℝ) ≤ Real.cos x := by
  rw [← Real.cos_abs]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |x| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) (by linarith)

private lemma log_ratio_shift_bound {δ : ℝ} {Q m n : ℕ}
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hQ : 1 ≤ Q) (hn : 0 < n) (hnm : n < m)
    (hw : 0 < wTrap δ m n) :
    |Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
      ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ δ + 15 / (m : ℝ) := by
  set R : ℝ := ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)
  set R' : ℝ := (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
    ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ)
  have hlogR_lt : |Real.log R| < δ := by
    unfold wTrap at hw
    rw [if_pos ⟨hn, hnm⟩] at hw
    have hmin : 0 < min 1 (2 - 2 * |Real.log R| / δ) := by
      by_contra hle
      push Not at hle
      have : max 0 (min 1 (2 - 2 * |Real.log R| / δ)) = 0 := max_eq_left hle
      linarith
    have h2 : 0 < 2 - 2 * |Real.log R| / δ := lt_of_lt_of_le hmin (min_le_right _ _)
    rw [mul_div_assoc] at h2
    have hdiv : |Real.log R| / δ < 1 := by linarith
    exact (div_lt_one hδ0).mp hdiv
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hQ_ge : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hnm_r : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  have hsq_le : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  have hqsq_le : (Q * n) ^ 2 ≤ (Q * m + 1) ^ 2 :=
    Nat.pow_le_pow_left (by nlinarith) 2
  have hR_eq : R = ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / (2 * (m : ℝ) * (n : ℝ)) := by
    dsimp [R]; rw [Nat.cast_sub hsq_le]; push_cast; ring
  have hR'_eq : R' = (((Q : ℝ) * (m : ℝ) + 1) ^ 2 - ((Q : ℝ) * (n : ℝ)) ^ 2) /
      (2 * ((Q : ℝ) * (m : ℝ) + 1) * ((Q : ℝ) * (n : ℝ))) := by
    dsimp [R']; rw [Nat.cast_sub hqsq_le]; push_cast; ring
  have hR_pos : 0 < R := by
    rw [hR_eq]
    exact div_pos (by nlinarith only [hnm_r, hm_pos, hn_pos]) (by positivity)
  have hR'_pos : 0 < R' := by
    rw [hR'_eq]
    have h1 : (Q : ℝ) * (n : ℝ) < (Q : ℝ) * (m : ℝ) + 1 := by nlinarith only [hQ_pos, hnm_r]
    have h2 : (0 : ℝ) < (Q : ℝ) * (n : ℝ) := mul_pos hQ_pos hn_pos
    exact div_pos (by nlinarith only [h1, h2]) (by positivity)
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
      rw [← Real.exp_add]
      have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hR_lo : (1 / 2 : ℝ) < R := by
    have h1 : -(1 / 2 : ℝ) < Real.log R := by linarith [neg_abs_le (Real.log R)]
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hR_pos, Real.exp_neg] at h2
    have hinv : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
      simpa [one_div] using hexp_half
    linarith
  have hR_hi : R < 2 := by
    have h1 : Real.log R < 1 / 2 := by linarith [le_abs_self (Real.log R)]
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hR_pos] at h2
    linarith
  have hdiff_lo : (m : ℝ) * (n : ℝ) < (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    rw [hR_eq] at hR_lo
    have hden : 0 < 2 * (m : ℝ) * (n : ℝ) := by positivity
    have := (lt_div_iff₀ hden).mp hR_lo
    linarith
  have hdiff_hi : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 < 4 * (m : ℝ) * (n : ℝ) := by
    rw [hR_eq] at hR_hi
    have hden : 0 < 2 * (m : ℝ) * (n : ℝ) := by positivity
    have := (div_lt_iff₀ hden).mp hR_hi
    linarith
  have hm_lt_5n : (m : ℝ) < 5 * (n : ℝ) := by nlinarith only [hdiff_hi, hnm_r, hm_pos, hn_pos]
  have hm2_le : (m : ℝ) ^ 2 ≤ 5 * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
    nlinarith only [hdiff_lo, hm_lt_5n, hm_pos, hn_pos]
  have hsub_eq : R' - R = ((Q : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) + (m : ℝ)) /
      (2 * (m : ℝ) * (n : ℝ) * (Q : ℝ) * ((Q : ℝ) * (m : ℝ) + 1)) := by
    rw [hR'_eq, hR_eq]
    have h1 : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h3 : (Q : ℝ) ≠ 0 := hQ_pos.ne'
    have h4 : (Q : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring
  have hR'_gt_R : R < R' := by
    have hpos : 0 < R' - R := by rw [hsub_eq]; positivity
    linarith
  have hratio_sub : R' / R - 1 = ((Q : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) + (m : ℝ)) /
      ((Q : ℝ) * ((Q : ℝ) * (m : ℝ) + 1) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
    have hRR : R' / R - 1 = (R' - R) / R := by field_simp [hR_pos.ne']
    rw [hRR, hsub_eq, hR_eq]
    have h1 : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h3 : (Q : ℝ) ≠ 0 := hQ_pos.ne'
    have h4 : (Q : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    have h5 : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := (by nlinarith only [hnm_r, hm_pos, hn_pos] : (0 : ℝ) < _).ne'
    field_simp [h1, h2, h3, h4, h5]
  have hratio_le : R' / R - 1 ≤ 15 / (m : ℝ) := by
    rw [hratio_sub]
    have hdiff_pos : 0 < (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith only [hnm_r, hm_pos, hn_pos]
    have hden_pos : 0 < (Q : ℝ) * ((Q : ℝ) * (m : ℝ) + 1) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
      positivity
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hnum_le : (Q : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) + (m : ℝ) ≤ 3 * (Q : ℝ) * (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hsq : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith only [hnm_r, hm_pos, hn_pos]
      have h1 : (Q : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ (Q : ℝ) * (2 * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hQ_pos.le
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm1]
      have h3 : (m : ℝ) ^ 2 ≤ (Q : ℝ) * (m : ℝ) ^ 2 := by
        nlinarith only [hQ_ge, sq_nonneg (m : ℝ)]
      linarith
    have hden_ge : (Q : ℝ) * (m : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ≤
        (Q : ℝ) * ((Q : ℝ) * (m : ℝ) + 1) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
      have hqm : (m : ℝ) ≤ (Q : ℝ) * (m : ℝ) + 1 := by nlinarith only [hQ_ge, hm_pos]
      have := mul_le_mul_of_nonneg_left hqm hQ_pos.le
      exact mul_le_mul_of_nonneg_right this hdiff_pos.le
    have h5 : (Q : ℝ) * (m : ℝ) ^ 3 ≤ 5 * ((Q : ℝ) * (m : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
      have hQm : 0 ≤ (Q : ℝ) * (m : ℝ) := mul_nonneg hQ_pos.le hm_pos.le
      have := mul_le_mul_of_nonneg_left hm2_le hQm
      linarith
    have hnum_m : ((Q : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) + (m : ℝ)) * (m : ℝ) ≤
        3 * ((Q : ℝ) * (m : ℝ) ^ 3) := by
      have := mul_le_mul_of_nonneg_right hnum_le hm_pos.le
      linarith
    linarith
  have hlog_ratio_pos : 0 ≤ Real.log (R' / R) :=
    Real.log_nonneg ((one_le_div hR_pos).mpr hR'_gt_R.le)
  have hlog_ratio_le : Real.log (R' / R) ≤ 15 / (m : ℝ) :=
    (Real.log_le_sub_one_of_pos (div_pos hR'_pos hR_pos)).trans hratio_le
  have hlog_eq : Real.log R' = Real.log R + Real.log (R' / R) := by
    rw [Real.log_div hR'_pos.ne' hR_pos.ne']
    ring
  rw [hlog_eq]
  calc |Real.log R + Real.log (R' / R)|
      ≤ |Real.log R| + |Real.log (R' / R)| := abs_add_le _ _
    _ = |Real.log R| + Real.log (R' / R) := by rw [abs_of_nonneg hlog_ratio_pos]
    _ ≤ δ + 15 / (m : ℝ) := by linarith

private lemma wTrap_sum_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      δ / 3000 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n := by
  let α : ℝ := 1 + Real.sqrt 2
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lo : (1.41 : ℝ) < Real.sqrt 2 := by
    nlinarith
  have hsqrt2_hi : Real.sqrt 2 < (1.42 : ℝ) := by
    nlinarith
  have hα_sq : α ^ 2 = 2 * α + 1 := by
    dsimp [α]; nlinarith
  have hα_lo : (2.41 : ℝ) < α := by dsimp [α]; linarith
  have hα_hi : α < (2.42 : ℝ) := by dsimp [α]; linarith
  -- Pointwise: if alpha*n <= m <= (alpha + delta/8)*n and 0 < n, then wTrap delta m n = 1
  have hw_eq_one : ∀ m n : ℕ, 0 < n →
      α * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (α + δ / 8) * (n : ℝ) → wTrap δ m n = 1 := by
    intro m n hn hlo hhi
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnm_r : (n : ℝ) < (m : ℝ) := by nlinarith
    have hnm : n < m := by exact_mod_cast hnm_r
    set x : ℝ := (m : ℝ) / (n : ℝ)
    have hx_lo : α ≤ x := (le_div_iff₀ hn_pos).mpr hlo
    have hx_hi : x ≤ α + δ / 8 := (div_le_iff₀ hn_pos).mpr hhi
    set u : ℝ := x - α
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu_hi : u ≤ δ / 8 := by dsimp [u]; linarith
    have hx_pos : 0 < x := by linarith
    set R : ℝ := ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ)
    have hsq_le : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
    have hR_x : R = (x ^ 2 - 1) / (2 * x) := by
      dsimp [R, x]
      rw [Nat.cast_sub hsq_le]
      push_cast
      field_simp [hn_pos.ne']
    have hR_sub : R - 1 = u * (u + 2 * Real.sqrt 2) / (2 * x) := by
      rw [hR_x]
      have hnum : x ^ 2 - 1 - 2 * x = u * (u + 2 * Real.sqrt 2) := by
        dsimp [u, α]; nlinarith
      field_simp [hx_pos.ne']
      linarith
    have hR_ge1 : 1 ≤ R := by
      have : 0 ≤ R - 1 := by rw [hR_sub]; positivity
      linarith
    have hR_le : R - 1 ≤ δ / 2 := by
      rw [hR_sub]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * x)]
      have h1 : u + 2 * Real.sqrt 2 ≤ 3 := by linarith
      have h2 : (4 : ℝ) ≤ 2 * x := by linarith
      nlinarith
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
    have hlog_le : Real.log R ≤ δ / 2 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans hR_le
    have habs_le : |Real.log R| ≤ δ / 2 := by rwa [abs_of_nonneg hlog_nn]
    have hdiv_le : 2 * |Real.log R| / δ ≤ 1 := by
      rw [div_le_one hδ0]; linarith
    unfold wTrap
    rw [if_pos ⟨hn, hnm⟩]
    have hmin : min (1 : ℝ) (2 - 2 * |Real.log R| / δ) = 1 := min_eq_left (by linarith)
    rw [hmin]
    norm_num
  filter_upwards [eventually_ge_atTop (max 1000 (Nat.ceil (1000 / δ)))] with N hN
  have hN1000 : 1000 ≤ N := le_trans (le_max_left _ _) hN
  have hNδ : 1000 / δ ≤ (N : ℝ) :=
    (Nat.le_ceil (1000 / δ)).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hNpos 2)]
  -- Swap sum order and lower-bound over n in Icc (N / 10) (N / 5)
  rw [Finset.sum_comm]
  have hn_sub : Finset.Icc (N / 10) (N / 5) ⊆ Finset.Icc 1 N := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  have houter : ∑ n ∈ Finset.Icc (N / 10) (N / 5),
      ∑ m ∈ Finset.Icc 1 N, wTrap δ m n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wTrap δ m n :=
    Finset.sum_le_sum_of_subset_of_nonneg hn_sub fun n _ _ =>
      Finset.sum_nonneg fun m _ => (wTrap_bounds δ m n).1
  have hinner : ∀ n ∈ Finset.Icc (N / 10) (N / 5),
      (δ / 192) * (N : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, wTrap δ m n := by
    intro n hn
    have hn_lo : N / 10 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ N / 5 := (Finset.mem_Icc.mp hn).2
    have hn_pos_nat : 0 < n := by omega
    have hn_r_lo : (N : ℝ) / 12 ≤ (n : ℝ) := by
      have : 10 * (N / 10) + 9 ≥ N := by omega
      have h1 : (N : ℝ) ≤ 10 * ((N / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast this
      have h2 : ((N / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have h3 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      linarith
    have hn_r_hi : (n : ℝ) ≤ (N : ℝ) / 5 := by
      have : 5 * n ≤ N := by omega
      have : (5 : ℝ) * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    let lo : ℕ := Nat.ceil (α * (n : ℝ))
    let hi : ℕ := Nat.floor ((α + δ / 8) * (n : ℝ))
    have hlo_lt : (lo : ℝ) < α * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_gt : (α + δ / 8) * (n : ℝ) - 1 < (hi : ℝ) := Nat.sub_one_lt_floor _
    have hlo_ge : α * (n : ℝ) ≤ (lo : ℝ) := Nat.le_ceil _
    have hhi_le : (hi : ℝ) ≤ (α + δ / 8) * (n : ℝ) := Nat.floor_le (by positivity)
    have hδn : (5 : ℝ) ≤ (δ / 16) * (n : ℝ) := by
      have : (1000 : ℝ) ≤ (N : ℝ) * δ := (div_le_iff₀ hδ0).mp hNδ
      nlinarith
    have hlo_le_hi : lo ≤ hi := by
      have : (lo : ℝ) < (hi : ℝ) := by nlinarith
      exact_mod_cast this.le
    have hhi_le_N : hi ≤ N := by
      have : (hi : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast this
    have hlo_ge1 : 1 ≤ lo := by
      have : (1 : ℝ) ≤ (lo : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
        nlinarith
      exact_mod_cast this
    have hm_sub : Finset.Icc lo hi ⊆ Finset.Icc 1 N := by
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    have hm_one : ∀ m ∈ Finset.Icc lo hi, wTrap δ m n = 1 := by
      intro m hm
      have hm1 : (lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hm2 : (m : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      exact hw_eq_one m n hn_pos_nat (hlo_ge.trans hm1) (hm2.trans hhi_le)
    have hcard_ge : (δ / 192) * (N : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : lo ≤ hi + 1), Nat.cast_add, Nat.cast_one]
      nlinarith
    calc (δ / 192) * (N : ℝ)
        ≤ ((Finset.Icc lo hi).card : ℝ) := hcard_ge
      _ = ∑ _m ∈ Finset.Icc lo hi, (1 : ℝ) := by simp
      _ = ∑ m ∈ Finset.Icc lo hi, wTrap δ m n := Finset.sum_congr rfl fun m hm => (hm_one m hm).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 N, wTrap δ m n :=
          Finset.sum_le_sum_of_subset_of_nonneg hm_sub fun m _ _ => (wTrap_bounds δ m n).1
  have hncard : (N : ℝ) / 11 ≤ ((Finset.Icc (N / 10) (N / 5)).card : ℝ) := by
    have h1 : N / 10 ≤ N / 5 + 1 := by omega
    rw [Nat.card_Icc, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    have h2 : 5 * (N / 5) + 4 ≥ N := by omega
    have h3 : 10 * (N / 10) ≤ N := by omega
    have h2r : (N : ℝ) ≤ 5 * ((N / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast h2
    have h3r : 10 * ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
    have h4r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
    linarith
  have hsum_ge : (δ / 192) * (N : ℝ) * ((N : ℝ) / 11) ≤
      ∑ n ∈ Finset.Icc (N / 10) (N / 5), ∑ m ∈ Finset.Icc 1 N, wTrap δ m n := by
    calc (δ / 192) * (N : ℝ) * ((N : ℝ) / 11)
        ≤ (δ / 192) * (N : ℝ) * ((Finset.Icc (N / 10) (N / 5)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hncard (by positivity)
      _ = ∑ _n ∈ Finset.Icc (N / 10) (N / 5), ((δ / 192) * (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ Finset.Icc (N / 10) (N / 5), ∑ m ∈ Finset.Icc 1 N, wTrap δ m n :=
          Finset.sum_le_sum hinner
  have h3000 : δ / 3000 * (N : ℝ) ^ 2 ≤ (δ / 192) * (N : ℝ) * ((N : ℝ) / 11) := by
    have hnn : 0 ≤ δ * (N : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

end OMA.P_Green23_green_23_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green23_green_23_R1_H2_R1.H3 := by
  open MeasureTheory Filter OMA.P_Green23_green_23_R1_H2_R1_H3 in
  open scoped BigOperators Topology in
  intro μ hfin hatom harch
  have : IsFiniteMeasure μ := hfin
  have harch_ae : ∀ᵐ f ∂μ, f ∈ archSet := harch
  have harch_compl : μ archSetᶜ = 0 := by
    rwa [ae_iff] at harch_ae
  have harch_meas : μ archSet = μ Set.univ := by
    have h1 : μ Set.univ ≤ μ archSet + μ archSetᶜ := by
      calc μ Set.univ = μ (archSet ∪ archSetᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ archSet + μ archSetᶜ := measure_union_le _ _
    rw [harch_compl, add_zero] at h1
    exact le_antisymm (measure_mono (Set.subset_univ _)) h1
  -- Pick T >= 1 such that mu (archBound T)^c < (1/4) * mu {1}
  set a0 : ℝ := (μ {fun _ => (1 : ℂ)}).toReal
  have ha0_pos : 0 < a0 :=
    ENNReal.toReal_pos (ne_of_gt hatom) (measure_ne_top μ _)
  have htend : Tendsto (fun T : ℕ => (μ (archBound T)).toReal) atTop (𝓝 (μ Set.univ).toReal) := by
    have h1 : Tendsto (fun T : ℕ => μ (archBound T)) atTop (𝓝 (μ (⋃ T : ℕ, archBound T))) :=
      tendsto_measure_iUnion_atTop archBound_mono
    rw [iUnion_archBound, harch_meas] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp h1
  have hT_ex : ∃ T : ℕ, 1 ≤ T ∧ (μ (archBound T)ᶜ).toReal < a0 / 4 := by
    have hMetric := Metric.tendsto_atTop.mp htend (a0 / 4) (by linarith)
    obtain ⟨T0, hT0⟩ := hMetric
    refine ⟨max T0 1, le_max_right _ _, ?_⟩
    set T := max T0 1
    have hdist := hT0 T (le_max_left _ _)
    rw [Real.dist_eq] at hdist
    have hle : μ (archBound T) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    have hle_r : (μ (archBound T)).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) hle
    have hcompl : (μ (archBound T)ᶜ).toReal = (μ Set.univ).toReal - (μ (archBound T)).toReal := by
      have hm := measurableSet_archBound T
      have hadd : μ (archBound T) + μ (archBound T)ᶜ = μ Set.univ := by
        rw [← measure_union disjoint_compl_right hm.compl, Set.union_compl_self]
      have hadd_r : (μ (archBound T)).toReal + (μ (archBound T)ᶜ).toReal = (μ Set.univ).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd]
      linarith
    rw [hcompl]
    have habs := abs_lt.mp hdist
    linarith
  obtain ⟨T, hT1, hT_compl⟩ := hT_ex
  have hT_ge_a0 : a0 ≤ (μ (archBound T)).toReal := by
    have hsub : ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) ⊆ archBound T :=
      Set.singleton_subset_iff.mpr (one_mem_archBound T)
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  set δ : ℝ := min (1 / 4 : ℝ) (1 / (4 * (T : ℝ)))
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδT : (T : ℝ) * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (T : ℝ)) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 hTpos.le
    have heq : (T : ℝ) * (1 / (4 * (T : ℝ))) = 1 / 4 := by field_simp [hTpos.ne']
    linarith
  set ρ : ℝ := (a0 / 8) * (δ / 3000)
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨δ, ρ, hδ0, hδ2, hρ0, ?_⟩
  intro Q hQ
  set m0 : ℕ := Nat.ceil (30 / δ) + 1
  have hm0_ge : 30 / δ ≤ (m0 : ℝ) :=
    (Nat.le_ceil (30 / δ)).trans (by exact_mod_cast Nat.le_succ _)
  -- Eventually S_N >= delta / 3000 AND error term <= rho
  have herr_ev : ∀ᶠ N : ℕ in atTop,
      (μ (archBound T)).toReal * ((2 * (m0 : ℝ) ^ 2) / (N : ℝ) ^ 2) ≤ ρ := by
    have ht0 : Tendsto (fun N : ℕ => (μ (archBound T)).toReal * ((2 * (m0 : ℝ) ^ 2) / (N : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num) |>.comp tendsto_natCast_atTop_atTop)
      have hmul : Tendsto (fun N : ℕ => ((μ (archBound T)).toReal * (2 * (m0 : ℝ) ^ 2)) * ((N : ℝ) ^ 2)⁻¹)
          atTop (𝓝 (((μ (archBound T)).toReal * (2 * (m0 : ℝ) ^ 2)) * 0)) :=
        hsq.const_mul _
      rw [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      ring
    exact (ht0.eventually (Metric.ball_mem_nhds 0 hρ0)).mono fun N hN => by
      rw [Real.dist_eq, sub_zero] at hN
      exact (le_abs_self _).trans hN.le
  filter_upwards [wTrap_sum_lower hδ0 hδ2, herr_ev, eventually_ge_atTop 1] with N hSN herr hN1
  set S_N : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n
  -- Integrability of pythAvg
  have hInt : Integrable (pythAvg δ Q N) μ := by
    refine Integrable.of_bound (pythAvg_measurable δ Q N).aestronglyMeasurable 1 ?_
    filter_upwards [harch_ae] with f hf
    exact pythAvg_norm_le_one hQ hN1 hf
  -- Lower bound on (pythAvg δ Q N f).re for f in archBound T
  have hbound_good : ∀ f ∈ archBound T,
      (1 / 2 : ℝ) * S_N - (2 * (m0 : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤ (pythAvg δ Q N f).re := by
    intro f ⟨t, htT, ht⟩
    rw [pythAvg_re_eq]
    have hN2_pos : 0 < (N : ℝ) ^ 2 := by positivity
    -- Compare term by term: sum (wTrap * cos) >= (1/2) * sum wTrap - 2 * m0^2
    have hsum_diff :
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((1 / 2 : ℝ) * wTrap δ m n -
            wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re) ≤
        2 * (m0 : ℝ) ^ 2 := by
      have hterm_le : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
          (1 / 2 : ℝ) * wTrap δ m n -
            wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re ≤
          if m < m0 ∧ n < m0 then 2 else 0 := by
        intro m _ n _
        by_cases hw : 0 < wTrap δ m n
        · have hmn : 0 < n ∧ n < m := by
            by_contra hnot
            have : wTrap δ m n = 0 := by simp [wTrap, hnot]
            linarith
          have hlt_q : Q * n < Q * m + 1 := by nlinarith
          have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 :=
            Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt_q (by decide))
          have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) :=
            Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos (by omega) hmn.1)
          rw [arch_term_re hr1 hr2 ht]
          by_cases hm_big : m0 ≤ m
          · have hratio := log_ratio_shift_bound hδ0 hδ2 hQ hmn.1 hmn.2 hw
            have h15 : 15 / (m : ℝ) ≤ δ / 2 := by
              have hm_r : 30 / δ ≤ (m : ℝ) := hm0_ge.trans (by exact_mod_cast hm_big)
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
              rw [div_le_div_iff₀ hm_pos (by norm_num)]
              have := (div_le_iff₀ hδ0).mp hm_r
              linarith
            have habs_arg : |t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
                ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ 1 := by
              rw [abs_mul]
              have h1 : |Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
                  ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ (3 / 2 : ℝ) * δ := by linarith
              calc |t| * |Real.log _| ≤ (T : ℝ) * ((3 / 2 : ℝ) * δ) :=
                    mul_le_mul htT h1 (abs_nonneg _) hTpos.le
                _ = (3 / 2 : ℝ) * ((T : ℝ) * δ) := by ring
                _ ≤ (3 / 2 : ℝ) * (1 / 4 : ℝ) := by linarith
                _ ≤ 1 := by norm_num
            have hcos := cos_ge_half_of_abs_le_one habs_arg
            have hdiff_le0 : (1 / 2 : ℝ) * wTrap δ m n -
                wTrap δ m n * Real.cos (t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
                  ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) ≤ 0 := by nlinarith
            have hrhs_nn : (0 : ℝ) ≤ if m < m0 ∧ n < m0 then 2 else 0 := by split_ifs <;> norm_num
            linarith
          · have hlt_m0 : m < m0 ∧ n < m0 := ⟨by omega, by omega⟩
            rw [if_pos hlt_m0]
            have hw1 := (wTrap_bounds δ m n).2
            have hcos_ge : (-1 : ℝ) ≤ Real.cos (t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
                ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))) := Real.neg_one_le_cos _
            nlinarith
        · have hw0 : wTrap δ m n = 0 := le_antisymm (not_lt.mp hw) (wTrap_bounds δ m n).1
          rw [hw0]; simp only [mul_zero, zero_mul, sub_zero]
          split_ifs <;> norm_num
      have hind_le :
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (if m < m0 ∧ n < m0 then (2 : ℝ) else 0) ≤ 2 * (m0 : ℝ) ^ 2 := by
        have hinner_le : ∀ m ∈ Finset.Icc 1 N,
            ∑ n ∈ Finset.Icc 1 N, (if m < m0 ∧ n < m0 then (2 : ℝ) else 0) ≤
              if m < m0 then 2 * (m0 : ℝ) else 0 := by
          intro m _
          by_cases hm : m < m0
          · simp only [hm, true_and, if_true]
            rw [← Finset.sum_filter]
            have hsub : (Finset.Icc 1 N).filter (fun n => n < m0) ⊆ Finset.range m0 := by
              intro n hn
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
            have hcard : ((Finset.Icc 1 N).filter (fun n => n < m0)).card ≤ m0 := by
              simpa using Finset.card_le_card hsub
            have hcard_r : (((Finset.Icc 1 N).filter (fun n => n < m0)).card : ℝ) ≤ (m0 : ℝ) := by
              exact_mod_cast hcard
            rw [Finset.sum_const, nsmul_eq_mul]
            linarith
          · simp [hm]
        calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (if m < m0 ∧ n < m0 then (2 : ℝ) else 0)
            ≤ ∑ m ∈ Finset.Icc 1 N, (if m < m0 then 2 * (m0 : ℝ) else 0) :=
              Finset.sum_le_sum hinner_le
          _ = ∑ _m ∈ (Finset.Icc 1 N).filter (fun m => m < m0), (2 * (m0 : ℝ)) := by
              rw [Finset.sum_filter]
          _ ≤ (m0 : ℝ) * (2 * (m0 : ℝ)) := by
              have hsub : (Finset.Icc 1 N).filter (fun m => m < m0) ⊆ Finset.range m0 := by
                intro m hm
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
              have hcard : ((Finset.Icc 1 N).filter (fun m => m < m0)).card ≤ m0 := by
                simpa using Finset.card_le_card hsub
              have hcard_r : (((Finset.Icc 1 N).filter (fun m => m < m0)).card : ℝ) ≤ (m0 : ℝ) := by
                exact_mod_cast hcard
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
          _ = 2 * (m0 : ℝ) ^ 2 := by ring
      exact (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn =>
        hterm_le m hm n hn).trans hind_le
    have hsum_sub :
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((1 / 2 : ℝ) * wTrap δ m n -
            wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re) =
        (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n) -
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_sub] at hsum_diff
    have hmul := mul_le_mul_of_nonneg_left hsum_diff (inv_nonneg.mpr hN2_pos.le)
    have h1 : ((N : ℝ) ^ 2)⁻¹ * ((1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n) -
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re) =
        (1 / 2 : ℝ) * S_N -
          ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
      dsimp [S_N]
      ring
    have h2 : ((N : ℝ) ^ 2)⁻¹ * (2 * (m0 : ℝ) ^ 2) = (2 * (m0 : ℝ) ^ 2) / (N : ℝ) ^ 2 := by ring
    linarith
  -- Lower bound on (pythAvg δ Q N f).re for all f in archSet
  have hbound_bad : ∀ f ∈ archSet, -S_N ≤ (pythAvg δ Q N f).re := by
    intro f ⟨t, ht⟩
    rw [pythAvg_re_eq]
    have hsum_ge : -(∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTrap δ m n) ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          wTrap δ m n * (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hmn : 0 < n ∧ n < m
      · have hlt_q : Q * n < Q * m + 1 := by nlinarith
        have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 :=
          Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt_q (by decide))
        have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos (by omega) hmn.1)
        rw [arch_term_re hr1 hr2 ht]
        have hw_nn := (wTrap_bounds δ m n).1
        have hcos := Real.neg_one_le_cos (t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
          ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ)))
        nlinarith
      · have hw0 : wTrap δ m n = 0 := by simp [wTrap, hmn]
        simp [hw0]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹)
    rw [mul_neg] at hmul
    exact hmul
  -- Integrate the two-piece lower bound over archBound T and its complement
  set c1 : ℝ := (1 / 2 : ℝ) * S_N - (2 * (m0 : ℝ) ^ 2) / (N : ℝ) ^ 2
  set c2 : ℝ := -S_N
  let g : (ℕ → ℂ) → ℝ :=
    (archBound T).indicator (fun _ => c1) + (archBound T)ᶜ.indicator (fun _ => c2)
  have hmT : MeasurableSet (archBound T) := measurableSet_archBound T
  have hg_int : Integrable g μ :=
    ((integrable_const c1).indicator hmT).add ((integrable_const c2).indicator hmT.compl)
  have hre_int : Integrable (fun f => (pythAvg δ Q N f).re) μ :=
    Complex.reCLM.integrable_comp hInt
  have hg_le : g ≤ᵐ[μ] fun f => (pythAvg δ Q N f).re := by
    filter_upwards [harch_ae] with f hf
    by_cases hfT : f ∈ archBound T
    · simp only [g, Pi.add_apply, Set.indicator, hfT, if_true, Set.mem_compl_iff, not_true_eq_false,
        if_false, add_zero]
      exact hbound_good f hfT
    · simp only [g, Pi.add_apply, Set.indicator, hfT, if_false, Set.mem_compl_iff, not_false_eq_true,
        if_true, zero_add]
      exact hbound_bad f hf
  have hint_g : ∫ f, g f ∂μ = (μ (archBound T)).toReal * c1 + (μ (archBound T)ᶜ).toReal * c2 := by
    change ∫ f, ((archBound T).indicator (fun _ => c1) f +
        (archBound T)ᶜ.indicator (fun _ => c2) f) ∂μ = _
    rw [integral_add ((integrable_const c1).indicator hmT) ((integrable_const c2).indicator hmT.compl),
      integral_indicator_const _ hmT, integral_indicator_const _ hmT.compl]
    simp only [Measure.real, smul_eq_mul]
  have hre_eq : (∫ f, pythAvg δ Q N f ∂μ).re = ∫ f, (pythAvg δ Q N f).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hInt).symm
  have hint_mono : ∫ f, g f ∂μ ≤ ∫ f, (pythAvg δ Q N f).re ∂μ :=
    integral_mono_ae hg_int hre_int hg_le
  have hfinal : ρ ≤ (μ (archBound T)).toReal * c1 + (μ (archBound T)ᶜ).toReal * c2 := by
    have hcoeff : a0 / 4 ≤ (1 / 2 : ℝ) * (μ (archBound T)).toReal - (μ (archBound T)ᶜ).toReal := by
      linarith
    have hprod_ge : (a0 / 4) * (δ / 3000) ≤
        ((1 / 2 : ℝ) * (μ (archBound T)).toReal - (μ (archBound T)ᶜ).toReal) * S_N :=
      mul_le_mul hcoeff hSN (by positivity) (by linarith)
    have h2ρ : (a0 / 4) * (δ / 3000) = 2 * ρ := by
      dsimp [ρ]
      ring
    have hexpand : (μ (archBound T)).toReal * c1 + (μ (archBound T)ᶜ).toReal * c2 =
        ((1 / 2 : ℝ) * (μ (archBound T)).toReal - (μ (archBound T)ᶜ).toReal) * S_N -
          (μ (archBound T)).toReal * ((2 * (m0 : ℝ) ^ 2) / (N : ℝ) ^ 2) := by
      dsimp [c1, c2]
      ring
    linarith
  change ρ ≤ (∫ f, pythAvg δ Q N f ∂μ).re
  rw [hre_eq]
  linarith
