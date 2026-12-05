import OMAStatements.S_mo_48724

open Real Set Filter
open scoped Topology
open OMA.S_mo_48724

namespace Counterexample

noncomputable def forcing (y x : ℝ) : ℝ :=
  -π ^ 2 * y + min (sin (π * x)) |y|

lemma sine_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ sin (π * x) := by
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg pi_pos.le hx.1
  · nlinarith [pi_pos, hx.2]

lemma sine_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < sin (π * x) := by
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos pi_pos hx.1
  · nlinarith [pi_pos, hx.2]

lemma forcing_lipschitz : ∃ L : NNReal,
    LipschitzOnWith L (fun p : ℝ × ℝ => forcing p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hmul (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ => c * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub, norm_mul]
  have hf₁ : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := LipschitzWith.prod_fst
  have hf₂ : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) := LipschitzWith.prod_snd
  have hs := lipschitzWith_sin.comp ((hmul π).comp hf₂)
  have ha := lipschitzWith_one_norm.comp hf₁
  have hf := ((hmul (-π ^ 2)).comp hf₁).add (hs.min ha)
  exact ⟨_, by simpa only [forcing, Function.comp_apply, Real.norm_eq_abs] using hf.lipschitzOnWith⟩

lemma zero_solution : IsSolution forcing 0 0 (fun _ => 0) := by
  refine ⟨rfl, rfl, fun _ => 0, ?_⟩
  intro x hx
  have hf : forcing 0 x = 0 := by simp [forcing, min_eq_right (sine_nonneg hx)]
  rw [hf]
  exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

lemma unique_solution (z : ℝ → ℝ) (hz : IsSolution forcing 0 0 z) :
    EqOn z (fun _ => 0) (Icc 0 1) := by
  rcases hz with ⟨hz0, hz1, v, hv⟩
  let W : ℝ → ℝ := fun x => v x * sin (π * x) - π * z x * cos (π * x)
  have hW : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt W (sin (π * x) * min (sin (π * x)) |z x|) (Icc 0 1) x := by
    intro x hx
    have hs := ((hasDerivAt_id x).const_mul π).sin.hasDerivWithinAt (s := Icc 0 1)
    have hc := ((hasDerivAt_id x).const_mul π).cos.hasDerivWithinAt (s := Icc 0 1)
    convert ((hv x hx).2.mul hs).sub (((hv x hx).1.const_mul π).mul hc) using 1 <;>
      first | rfl | (dsimp only [forcing, id]; ring)
  have hm : MonotoneOn W (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hW x hx).continuousWithinAt)
    · intro x hx
      exact (hW x (interior_subset hx)).mono interior_subset
    · intro x hx
      exact mul_nonneg (sine_nonneg (interior_subset hx))
        (le_min (sine_nonneg (interior_subset hx)) (abs_nonneg _))
  have hw0 : W 0 = 0 := by simp [W, hz0]
  have hw1 : W 1 = 0 := by simp [W, hz1]
  have hwzero : EqOn W (fun _ => 0) (Icc 0 1) := by
    intro x hx
    have h0 := hm (show (0 : ℝ) ∈ Icc 0 1 by simp) hx hx.1
    have h1 := hm hx (show (1 : ℝ) ∈ Icc 0 1 by simp) hx.2
    rw [hw0] at h0
    rw [hw1] at h1
    exact le_antisymm h1 h0
  intro x hx
  by_cases h0 : x = 0
  · simpa [h0] using hz0
  by_cases h1 : x = 1
  · simpa [h1] using hz1
  have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0),
    lt_of_le_of_ne hx.2 h1⟩
  have hnhds : Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hxi.1 hxi.2
  have hd := (hW x hx).hasDerivAt hnhds
  have he : W =ᶠ[nhds x] fun _ => 0 := Filter.eventually_of_mem hnhds hwzero
  have hd0 : HasDerivAt W 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  have hp : min (sin (π * x)) |z x| = 0 :=
    (mul_eq_zero.mp (hd.unique hd0)).resolve_left (ne_of_gt (sine_pos hxi))
  have habs : |z x| = 0 := by
    rcases le_total (sin (π * x)) |z x| with h | h
    · rw [min_eq_left h] at hp
      exact False.elim ((ne_of_gt (sine_pos hxi)) hp)
    · rwa [min_eq_right h] at hp
  exact abs_eq_zero.mp habs

noncomputable def gap (n : ℕ) : ℝ :=
  π ^ 2 - (2 * (n + 1 : ℝ) * sin (π / (2 * (n + 1 : ℝ)))) ^ 2

lemma gap_pos (n : ℕ) : 0 < gap n := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have ht : π / (2 * (n + 1 : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  have h := mul_lt_mul_of_pos_left (sin_sq_lt_sq ht) (sq_pos_of_pos (show 0 < 2 * (n + 1 : ℝ) by positivity))
  have he : (2 * (n + 1 : ℝ)) ^ 2 * (π / (2 * (n + 1 : ℝ))) ^ 2 = π ^ 2 := by
    field_simp
  rw [he] at h
  dsimp [gap]
  nlinarith

lemma gap_sinc (n : ℕ) : gap n =
    π ^ 2 - (π * sinc (π / (2 * (n + 1 : ℝ)) )) ^ 2 := by
  rw [sinc_of_ne_zero (ne_of_gt (show 0 < π / (2 * (n + 1 : ℝ)) by positivity))]
  dsimp [gap]
  field_simp

lemma gap_tendsto : Tendsto gap atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => π / (2 * (n + 1 : ℝ))) atTop (nhds 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (π / 2) using 1
    · ext n
      field_simp
    · ring
  have hs := continuous_sinc.continuousAt.tendsto.comp ht
  have h : Tendsto (fun n : ℕ => π ^ 2 - (π * sinc (π / (2 * (n + 1 : ℝ)))) ^ 2)
      atTop (nhds (π ^ 2 - (π * sinc 0) ^ 2)) :=
    tendsto_const_nhds.sub ((hs.const_mul π).pow 2)
  simpa only [sinc_zero, mul_one, sub_self, ← gap_sinc] using h

lemma sine_difference (a x t : ℝ) :
    a * sin (x + t) - 2 * (a * sin x) + a * sin (x - t) =
      -(2 * sin (t / 2)) ^ 2 * (a * sin x) := by
  have hc : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have h := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith [sin_sq_add_cos_sq (t / 2)]
  rw [sin_add, sin_sub, hc]
  ring

noncomputable def gain (n : ℕ) : ℝ := if gap n ≤ 1 then (gap n)⁻¹ else 0

noncomputable def grid (n i : ℕ) : ℝ := gain n * sin (π * (i : ℝ) / (n + 1 : ℝ))

lemma gain_cases (n : ℕ) : gain n = 0 ∨ (1 ≤ gain n ∧ gain n * gap n = 1) := by
  by_cases h : gap n ≤ 1
  · right
    simp only [gain, if_pos h]
    exact ⟨(one_le_inv₀ (gap_pos n)).mpr h, inv_mul_cancel₀ (ne_of_gt (gap_pos n))⟩
  · left
    simp [gain, h]

lemma grid_discrete (n : ℕ) : IsDiscreteSolution forcing 0 0 n (grid n) := by
  have hn : (n + 1 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  refine ⟨by simp [grid], ?_, ?_⟩
  · simp only [grid, Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ hn, sin_pi, mul_zero]
  intro i hi hin
  have hxi : (i : ℝ) / (n + 1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast Nat.le_of_lt hin
  have hs : 0 ≤ sin (π * (i : ℝ) / (n + 1 : ℝ)) := by
    simpa only [mul_div_assoc] using sine_nonneg hxi
  rcases gain_cases n with hz | ⟨ha, he⟩
  · simp [grid, hz, forcing, min_eq_right (by simpa [mul_div_assoc] using hs)]
  have hu : sin (π * (i : ℝ) / (n + 1 : ℝ)) ≤ |grid n i| := by
    rw [grid, abs_of_nonneg (mul_nonneg (by linarith) hs)]
    nlinarith
  have hf : forcing (grid n i) ((i : ℝ) / (n + 1 : ℝ)) =
      -π ^ 2 * grid n i + sin (π * (i : ℝ) / (n + 1 : ℝ)) := by
    simp only [forcing, ← mul_div_assoc, min_eq_left hu]
  rw [hf]
  have hip : (↑(i + 1) : ℝ) = i + 1 := by push_cast; rfl
  have him : (↑(i - 1) : ℝ) = i - 1 := by exact_mod_cast (Nat.cast_sub (show 1 ≤ i by omega) : (↑(i - 1) : ℝ) = _)
  have ht := sine_difference (gain n) (π * (i : ℝ) / (n + 1 : ℝ)) (π / (n + 1 : ℝ))
  have hp : π * (i + 1 : ℝ) / (n + 1 : ℝ) = π * (i : ℝ) / (n + 1 : ℝ) + π / (n + 1 : ℝ) := by ring
  have hm : π * (i - 1 : ℝ) / (n + 1 : ℝ) = π * (i : ℝ) / (n + 1 : ℝ) - π / (n + 1 : ℝ) := by ring
  simp only [grid, hip, him, hp, hm]
  rw [ht]
  have ht₂ : π / (n + 1 : ℝ) / 2 = π / (2 * (n + 1 : ℝ)) := by field_simp
  rw [ht₂]
  dsimp [gap] at he
  field_simp
  nlinarith [he]

lemma center_value (k : ℕ) : grid (2 * k + 1) (k + 1) = gain (2 * k + 1) := by
  have h : π * (↑(k + 1) : ℝ) / (↑(2 * k + 1) + 1 : ℝ) = π / 2 := by
    push_cast
    field_simp
    ring
  simp only [grid, h, sin_pi_div_two, mul_one]

lemma error_lower (k : ℕ) (hk : gap (2 * k + 1) ≤ 1) :
    1 ≤ maxError (fun _ => 0) (2 * k + 1) (grid (2 * k + 1)) := by
  have hg : 1 ≤ gain (2 * k + 1) := by
    simp only [gain, if_pos hk]
    exact (one_le_inv₀ (gap_pos _)).mpr hk
  have hmem : k + 1 ∈ Finset.range (2 * k + 1 + 2) := by
    simp only [Finset.mem_range]
    omega
  have hl := Finset.le_sup' (fun i => |(0 : ℝ) - grid (2 * k + 1) i|) hmem
  change |(0 : ℝ) - grid (2 * k + 1) (k + 1)| ≤ maxError (fun _ => 0) (2 * k + 1) (grid (2 * k + 1)) at hl
  rw [center_value, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hl
  exact hg.trans hl

lemma not_convergent : ¬ Tendsto (fun n => maxError (fun _ => 0) n (grid n)) atTop (nhds 0) := by
  intro h
  have he : ∀ᶠ n in atTop, maxError (fun _ => 0) n (grid n) < 1 :=
    h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hg : ∀ᶠ n in atTop, gap n < 1 :=
    gap_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and hg)
  have hp := hN (2 * N + 1) (by omega)
  exact (not_lt_of_ge (error_lower N hp.2.le)) hp.1

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro h
  exact Counterexample.not_convergent
    (h Counterexample.forcing Counterexample.forcing_lipschitz 0 0 (fun _ => 0)
      Counterexample.zero_solution Counterexample.unique_solution
      Counterexample.grid Counterexample.grid_discrete)
