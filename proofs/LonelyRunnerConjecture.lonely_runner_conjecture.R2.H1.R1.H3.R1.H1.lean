import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H1`

Proves the three structural components of the 9- and 10-runner Lonely Runner discrete reduction:
1. **Rational-time `UnitAddCircle` bridge**: writing `a * w i = q * m + r` with `r = (a * w i) % q`,
   the integer inequalities `q ≤ (k + 1) * r ≤ k * q` place `(a / q) * w i` inside
   `[m + 1 / (k + 1), m + 1 - 1 / (k + 1)]`, yielding `dist (((a / q) * w i : ℝ) : UnitAddCircle) 0 ≥ 1 / (k + 1)`.
2. **Even-speed multiplicity cap**: if at least `k - 1` speeds are divisible by `2`, choosing a
   `(k - 1)`-element subset `S` of even speeds forces `S = Finset.univ.erase i₀` for the unique
   omitted index `i₀`, contradicting `(Finset.univ.erase i₀).gcd w = 1`.
3. **Linear speed-sum lower bound on powerset GCD sum**: splitting `Finset.univ.powerset.erase ∅`
   into the `k` singletons `{i}` (contributing `w i` each) and the remaining `2^k - 1 - k`
   nonempty subsets (each contributing at least `1` since every `w i > 0`).
-/

namespace OMA.LonelyRunner910SieveH1

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (m : ℤ)
    (h1 : (m : ℝ) + δ ≤ x) (h2 : x ≤ (m : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set r : ℤ := round x
  rcases le_or_gt r m with hrm | hmr
  · have hrm' : (r : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hrm
    have hle : δ ≤ x - (r : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hmr1 : m + 1 ≤ r := Int.add_one_le_iff.mpr hmr
    have hmr' : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hmr1
    have hle : δ ≤ -(x - (r : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

private lemma rational_time_bridge (k : ℕ) (w : Fin k → ℕ) (a q : ℕ) (hq : 0 < q)
    (h : ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
  obtain ⟨hlo, hhi⟩ := h i
  let m : ℕ := (a * w i) / q
  let r : ℕ := (a * w i) % q
  have hdm : q * m + r = a * w i := Nat.div_add_mod (a * w i) q
  have hdm_r : (q : ℝ) * (m : ℝ) + (r : ℝ) = (a : ℝ) * (w i : ℝ) := by
    have h1 : ((q * m + r : ℕ) : ℝ) = ((a * w i : ℕ) : ℝ) := by exact_mod_cast hdm
    simpa only [Nat.cast_add, Nat.cast_mul] using h1
  have hlo_r : (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hlo
  have hhi_r : ((k + 1 : ℕ) : ℝ) * (r : ℝ) ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast hhi
  have hx : (a : ℝ) / (q : ℝ) * (w i : ℝ) = (m : ℝ) + (r : ℝ) / (q : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    field_simp [hqne]
    linear_combination -hdm_r
  have hr1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hkpos hqpos]
    linarith
  have hr2 : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    have hsub : 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hkpos
      field_simp [hkne]
      push_cast
      ring
    rw [hsub, div_le_div_iff₀ hqpos hkpos]
    linarith
  refine unitAddCircle_dist_ge_of_Icc _ (1 / ((k + 1 : ℕ) : ℝ)) (m : ℤ) ?_ ?_
  · rw [hx]
    push_cast at hr1 ⊢
    linarith
  · rw [hx]
    push_cast at hr2 ⊢
    linarith

private lemma even_speed_cap (k : ℕ) (hk : 2 ≤ k) (w : Fin k → ℕ)
    (herase : ∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) :
    (Finset.univ.filter fun i : Fin k => 2 ∣ w i).card ≤ k - 2 := by
  by_contra hgt
  have hle : k - 1 ≤ (Finset.univ.filter fun i : Fin k => 2 ∣ w i).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard : (Finset.univ : Finset (Fin k)).card ≤ S.card := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_not : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
  have hS_er : S ⊆ Finset.univ.erase i₀ := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hi₀_not (h ▸ hx), Finset.mem_univ x⟩
  have hcard_er : (Finset.univ.erase i₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hSeq : S = Finset.univ.erase i₀ :=
    Finset.eq_of_subset_of_card_le hS_er (by omega)
  have hdvd : 2 ∣ S.gcd w := Finset.dvd_gcd fun i hi => (Finset.mem_filter.mp (hSsub hi)).2
  rw [hSeq, herase i₀] at hdvd
  exact Nat.prime_two.not_dvd_one hdvd

private lemma sum_le_powerset_gcd_sum (k : ℕ) (_hk : 2 ≤ k) (w : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 0 < w i) :
    (∑ i : Fin k, w i) + (2 ^ k - 1 - k) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w := by
  let P : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let Singles : Finset (Finset (Fin k)) :=
    Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))
  have hsub : Singles ⊆ P := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i,
      Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  have hsplit : (∑ S ∈ P \ Singles, S.gcd w) + (∑ S ∈ Singles, S.gcd w) = ∑ S ∈ P, S.gcd w :=
    Finset.sum_sdiff hsub
  have hsing_inj :
      Set.InjOn (fun i : Fin k => ({i} : Finset (Fin k))) (Finset.univ : Finset (Fin k)) :=
    fun _ _ _ _ hab => Finset.singleton_injective hab
  have hsing_sum : ∑ S ∈ Singles, S.gcd w = ∑ i : Fin k, w i := by
    rw [Finset.sum_image hsing_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.gcd_singleton]
  have hsing_card : Singles.card = k := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_fin]
  have hP_card : P.card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
        Finset.card_univ, Fintype.card_fin]
  have hsdiff_card : (P \ Singles).card = 2 ^ k - 1 - k := by
    rw [Finset.card_sdiff_of_subset hsub, hP_card, hsing_card]
  have hsdiff_sum : (P \ Singles).card ≤ ∑ S ∈ P \ Singles, S.gcd w := by
    calc (P \ Singles).card
        = ∑ _S ∈ P \ Singles, (1 : ℕ) := by simp
      _ ≤ ∑ S ∈ P \ Singles, S.gcd w := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hne : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hS).1).1
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hne0 : S.gcd w ≠ 0 := fun h0 =>
          Nat.ne_of_gt (hpos i) ((Finset.gcd_eq_zero_iff.mp h0) i hi)
        omega
  change (∑ i : Fin k, w i) + (2 ^ k - 1 - k) ≤ ∑ S ∈ P, S.gcd w
  omega

end OMA.LonelyRunner910SieveH1

open OMA.LonelyRunner910SieveH1 in
theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1.H1 :=
  ⟨rational_time_bridge, even_speed_cap, sum_le_powerset_gcd_sum⟩
