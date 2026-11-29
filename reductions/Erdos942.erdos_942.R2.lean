import FormalConjectures.ErdosProblems.«942»
import Mathlib

/-!
The growth exponent is selected by a limsup. The upper and lower estimates
below may therefore use different exponents. The need to optimize over the
upper exponents was pointed out in project note #433883 by @Umaraslam66.
-/

namespace OMA.R_Erdos942_erdos_942_R2

open Filter Topology Asymptotics Erdos942

/-- A vanishing slack bounds a sequence from above by its limsup and
bounds it from below along a sequence of indices tending to infinity. -/
private theorem optimal_slack (a : ℕ → ℝ)
    (hb : IsBoundedUnder (· ≤ ·) atTop a)
    (hc : IsCoboundedUnder (· ≤ ·) atTop a) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (∀ n, a n < limsup a atTop + e n) ∧
      ∃ᶠ n in atTop, limsup a atTop - e n < a n := by
  classical
  let c := limsup a atTop
  obtain ⟨x, hx, htop⟩ := exists_seq_tendsto_limsup hc hb
  let u (n : ℕ) := max 0 (a n - c)
  let v (n : ℕ) := if n ∈ Set.range x then max 0 (c - a n) else 0
  have hu (n : ℕ) : 0 ≤ u n := le_max_left _ _
  have hv (n : ℕ) : 0 ≤ v n := by simp [v, apply_ite]
  have hut : Tendsto u atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b h => .of_forall fun n => h.trans_le (hu n), fun b h => ?_⟩
    filter_upwards [eventually_lt_add_pos_of_limsup_le hb (le_refl c) h] with n hn
    exact max_lt h (by linarith)
  have hvt : Tendsto v atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b h => .of_forall fun n => h.trans_le (hv n), fun b h => ?_⟩
    have hnear : ∀ᶠ k in atTop, c - b < a (x k) := hx.eventually_const_lt (by linarith : c - b < c)
    obtain ⟨K, hK⟩ := eventually_atTop.1 hnear
    filter_upwards [eventually_gt_atTop ((Finset.range K).sup x)] with n hn
    by_cases hmem : n ∈ Set.range x
    · obtain ⟨k, rfl⟩ := hmem
      have hk : K ≤ k := by
        by_contra! hlt
        exact hn.not_ge (Finset.le_sup (f := x) (Finset.mem_range.mpr hlt))
      have hval := hK k hk
      simpa only [v, Set.mem_range_self, if_true] using (max_lt h (by linarith : c - a (x k) < b))
    · simpa only [v, if_neg hmem] using h
  let e (n : ℕ) := u n + v n + 1 / ((n : ℝ) + 1)
  refine ⟨e, ?_, ?_, ?_⟩
  · simpa [e] using (hut.add hvt).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [e]
    linarith [show a n - c ≤ u n from le_max_right _ _, hv n]
  · apply htop.frequently
    exact .of_forall fun k => by
      have hpos : 0 < 1 / ((x k : ℝ) + 1) := by positivity
      have hvx : c - a (x k) ≤ v (x k) := by simp [v]
      dsimp only [e]
      linarith [hu (x k)]

private theorem count_pos (n : ℕ) : 0 < erdos_942.h n := by
  apply Finset.card_pos.mpr
  refine ⟨n ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)⟩, ?_⟩⟩
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdvd) 2

/-- The powerful-number count admits some fixed polylogarithmic upper bound. -/
def H1 : Prop := ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
  (erdos_942.h n : ℝ) ≤ (Real.log n) ^ A

/-- A fixed positive power of the logarithm is reached infinitely often. -/
def H2 : Prop := ∃ B : ℝ, 0 < B ∧ ∃ᶠ n : ℕ in atTop,
  (Real.log n) ^ B ≤ (erdos_942.h n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos942.erdos_942 := by
  rintro ⟨A, hA⟩ ⟨B, hB, hfreq⟩
  let a (n : ℕ) := Real.log (erdos_942.h n) / Real.log (Real.log n)
  have hbase : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  have hpos (n : ℕ) : 0 < (erdos_942.h n : ℝ) := by exact_mod_cast count_pos n
  have hb : IsBoundedUnder (· ≤ ·) atTop a := by
    refine ⟨A, ?_⟩
    change ∀ᶠ n : ℕ in atTop, a n ≤ A
    filter_upwards [hbase, hA] with n hlog hn
    exact (div_le_iff₀ (Real.log_pos hlog)).2 ((Real.le_rpow_iff_log_le (hpos n) (by linarith)).1 hn)
  have hlow : ∃ᶠ n in atTop, B ≤ a n := by
    apply (hfreq.and_eventually hbase).mono
    rintro n ⟨hn, hlog⟩
    exact (le_div_iff₀ (Real.log_pos hlog)).2 ((Real.rpow_le_iff_le_log (by linarith) (hpos n)).1 hn)
  obtain ⟨e, he, hup, hdown⟩ := optimal_slack a hb (IsCoboundedUnder.of_frequently_ge hlow)
  refine ⟨limsup a atTop, hB.trans_le (le_limsup_of_frequently_le hlow hb), e,
    (isLittleO_one_iff ℝ).2 he, ?_, Nat.frequently_atTop_iff_infinite.mp ?_⟩
  · filter_upwards [hbase] with n hlog
    exact (Real.lt_rpow_iff_log_lt (hpos n) (by linarith)).2 ((div_lt_iff₀ (Real.log_pos hlog)).1 (hup n))
  · apply (hdown.and_eventually hbase).mono
    rintro n ⟨hn, hlog⟩
    exact (Real.rpow_lt_iff_lt_log (by linarith) (hpos n)).2 ((lt_div_iff₀ (Real.log_pos hlog)).1 hn)

end OMA.R_Erdos942_erdos_942_R2
