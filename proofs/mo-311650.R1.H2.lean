import OMAReductions.R_mo_311650_R1

-- uses note #1217995

open Finset
open scoped BigOperators

namespace TotientPrimorial


private noncomputable def keep (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)

private noncomputable def removed (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 1)

private noncomputable def cost (p q : ℕ) : ℝ := (q : ℝ) / (p : ℝ)

private noncomputable def gain (p q : ℕ) : ℝ := keep q * removed p

private lemma keep_pos {p : ℕ} (hp : 2 ≤ p) : 0 < keep p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold keep
  apply sub_pos.mpr
  exact (div_lt_one (by positivity)).mpr (by linarith)

private lemma keep_le_one (p : ℕ) : keep p ≤ 1 := by
  unfold keep
  have : 0 ≤ 1 / (p : ℝ) := by positivity
  linarith

private lemma removed_pos {p : ℕ} (hp : 2 ≤ p) : 0 < removed p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

private lemma removed_le {p : ℕ} (m : ℝ) (hm : m ≤ p)
    (hm' : 1 < m) : removed p ≤ m / (m - 1) := by
  have h : (1 : ℝ) < p := hm'.trans_le hm
  unfold removed
  rw [div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hm')]
  nlinarith

private lemma keep_mul_removed {p : ℕ} (hp : 2 ≤ p) : keep p * removed p = 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (p : ℝ) ≠ 0 := by linarith
  have h₂ : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold keep removed
  field_simp

private lemma one_le_cost {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : 1 ≤ cost p q := by
  have h : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  unfold cost
  exact (le_div_iff₀ h).mpr (by simpa using (show (p : ℝ) ≤ q by exact_mod_cast hpq))

private lemma gain_pos {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : 0 < gain p q :=
  mul_pos (keep_pos (hp.trans hpq)) (removed_pos hp)

private lemma gain_le_removed {p q : ℕ} (hp : 2 ≤ p) : gain p q ≤ removed p := by
  unfold gain
  exact mul_le_of_le_one_left (removed_pos hp).le (keep_le_one q)

private lemma gain_linear {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q)
    {D : ℝ} (hD : 0 < D) (hDle : D ≤ (q : ℝ) - cost p q) :
    gain p q ≤ 1 + (cost p q - 1) / D := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hrewrite : gain p q = 1 + (cost p q - 1) / ((q : ℝ) - cost p q) := by
    unfold gain keep removed cost
    have h₁ : (p : ℝ) ≠ 0 := by linarith
    have h₂ : (q : ℝ) ≠ 0 := by linarith
    have h₃ : (p : ℝ) - 1 ≠ 0 := by linarith
    have h₄ : (q : ℝ) - q / p ≠ 0 := ne_of_gt (hD.trans_le (by simpa [cost] using hDle))
    field_simp
    ring
  rw [hrewrite]
  gcongr
  exact sub_nonneg.mpr (one_le_cost hp hpq)

private lemma pair_gain_pow {p q m : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hm : m ≤ p - 1) : gain p q ^ m ≤ cost p q := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hm' : (m : ℝ) ≤ (p : ℝ) - 1 := by
    have : (m : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : m + 1 ≤ p)
    linarith
  let t : ℝ := ((q : ℝ) - p) / ((p : ℝ) * ((q : ℝ) - 1))
  have ht : 0 ≤ t := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hstep : ((p : ℝ) - 1) * t ≤ ((q : ℝ) - p) / q := by
    dsimp [t]
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    have h := mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hq')
    nlinarith
  have hcost : (p : ℝ) / q ≤ 1 - (m : ℝ) * t := by
    have hmt := (mul_le_mul_of_nonneg_right hm' ht).trans hstep
    have hq : (q : ℝ) ≠ 0 := by linarith
    have heq : ((q : ℝ) - p) / q = 1 - (p : ℝ) / q := by field_simp
    linarith [hmt, heq]
  have hrewrite : (gain p q)⁻¹ = 1 - t := by
    unfold gain keep removed
    dsimp [t]
    have h₁ : (p : ℝ) ≠ 0 := by linarith
    have h₂ : (q : ℝ) ≠ 0 := by linarith
    have h₃ : (p : ℝ) - 1 ≠ 0 := by linarith
    have h₄ : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  -- Apply Bernoulli's inequality to the reciprocal of the gain.
  have hinv : (p : ℝ) / q ≤ ((gain p q)⁻¹) ^ m := by
    rw [hrewrite]
    have ht' : -2 ≤ -t := by
      have := inv_pos.mpr (gain_pos hp hpq)
      rw [hrewrite] at this
      linarith
    exact hcost.trans (by simpa [mul_neg, sub_eq_add_neg] using one_add_mul_le_pow ht' m)
  rw [inv_pow] at hinv
  have h := (le_div_iff₀ (pow_pos (gain_pos hp hpq) m)).mp (by simpa [one_div] using hinv :
    (p : ℝ) / q ≤ 1 / gain p q ^ m)
  unfold cost
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < p)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < q)] at h
  nlinarith [h]

private lemma product_linear {α : Type*} (S : Finset α) (c : α → ℝ)
    (hc : ∀ p ∈ S, 1 ≤ c p) {D : ℝ} (hD : 1 ≤ D) :
    (∏ p ∈ S, (1 + (c p - 1) / D)) ≤ 1 + ((∏ p ∈ S, c p) - 1) / D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hc p (mem_insert_self p S)
    have hs := fun x hx ↦ hc x (mem_insert_of_mem hx)
    rw [prod_insert hp, prod_insert hp]
    have hDpos : 0 < D := by linarith
    have hsub : 0 ≤ c p - 1 := by linarith
    have hprod : 1 ≤ ∏ x ∈ S, c x := one_le_prod hs
    have hab : 0 ≤ (c p - 1) * ((∏ x ∈ S, c x) - 1) :=
      mul_nonneg hsub (sub_nonneg.mpr hprod)
    calc
      _ ≤ (1 + (c p - 1) / D) * (1 + ((∏ x ∈ S, c x) - 1) / D) :=
        mul_le_mul_of_nonneg_left (ih hs) (by positivity)
      _ ≤ 1 + (c p * (∏ x ∈ S, c x) - 1) / D := by
        calc
          _ = 1 + (c p * (∏ x ∈ S, c x) - 1 -
                (c p - 1) * ((∏ x ∈ S, c x) - 1)) / D +
                ((c p - 1) * ((∏ x ∈ S, c x) - 1)) / (D * D) := by ring
          _ ≤ 1 + (c p * (∏ x ∈ S, c x) - 1 -
                (c p - 1) * ((∏ x ∈ S, c x) - 1)) / D +
                ((c p - 1) * ((∏ x ∈ S, c x) - 1)) / D :=
            add_le_add_right
              (div_le_div_of_nonneg_left hab hDpos (le_mul_of_one_le_right hDpos.le hD)) _
          _ = _ := by ring

private lemma pair_product_linear (T : Finset ℕ) (q : ℕ → ℕ)
    (hp : ∀ p ∈ T, 2 ≤ p) (hq : ∀ p ∈ T, p ≤ q p)
    {D B : ℝ} (hD : 1 ≤ D) (hDenom : ∀ p ∈ T, D ≤ (q p : ℝ) - cost p (q p))
    (hCost : (∏ p ∈ T, cost p (q p)) ≤ B) :
    (∏ p ∈ T, gain p (q p)) ≤ 1 + (B - 1) / D := by
  have hDpos : 0 < D := by linarith
  calc
    _ ≤ ∏ p ∈ T, (1 + (cost p (q p) - 1) / D) :=
      prod_le_prod (fun p h ↦ (gain_pos (hp p h) (hq p h)).le)
        (fun p h ↦ gain_linear (hp p h) (hq p h) hDpos (hDenom p h))
    _ ≤ 1 + ((∏ p ∈ T, cost p (q p)) - 1) / D :=
      product_linear _ _ (fun p h ↦ one_le_cost (hp p h) (hq p h)) hD
    _ ≤ _ := by gcongr

private lemma prime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 3 ≤ p) (hpq : p < q) : p + 2 ≤ q := by
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
  omega

private lemma denominator_eq (p q : ℕ) :
    (q : ℝ) - cost p q = (q : ℝ) * keep p := by
  simp only [cost, keep, mul_sub, mul_one, mul_one_div]

private lemma keep_lower {p : ℕ} {a : ℝ} (ha : 0 < a) (hap : a ≤ p) :
    1 - 1 / a ≤ keep p := by
  unfold keep
  exact sub_le_sub_left (one_div_le_one_div_of_le ha hap) _

private lemma cost_le_product (T : Finset ℕ) (q : ℕ → ℕ)
    (hp : ∀ p ∈ T, 2 ≤ p) (hq : ∀ p ∈ T, p ≤ q p) {p : ℕ} (h : p ∈ T) :
    cost p (q p) ≤ ∏ x ∈ T, cost x (q x) := by
  calc
    _ ≤ ∏ x ∈ T, max (cost x (q x)) 1 := le_prod_max_one h _
    _ = _ := prod_congr rfl fun x hx ↦ max_eq_left (one_le_cost (hp x hx) (hq x hx))

private lemma one_missing (T : Finset ℕ) (q : ℕ → ℕ) {s M : ℕ}
    (hM : 3 ≤ M) (hs : 2 ≤ s) (hsM : s ≤ M)
    (hps : ∀ p ∈ T, s ≤ p) (hpa : ∀ p ∈ T, p ≤ M) (hqa : ∀ p ∈ T, M + 2 ≤ q p)
    (hcost : (∏ p ∈ T, cost p (q p)) ≤ s) :
    removed s * (∏ p ∈ T, gain p (q p)) ≤ 2 * (1 + 1 / (M : ℝ)) := by
  have hp p (h : p ∈ T) : 2 ≤ p := hs.trans (hps p h)
  have hq p (h : p ∈ T) : p ≤ q p := by
    have := hpa p h
    have := hqa p h
    omega
  have hm : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hmpos : (0 : ℝ) < M := by linarith
  by_cases htwo : s = 2
  · subst s
    have hbound := pair_product_linear T q hp hq (D := (M : ℝ)) (B := 2)
      (by linarith) (fun p h ↦ by
        have hcost' := (cost_le_product T q hp hq h).trans hcost
        have hq' : (M : ℝ) + 2 ≤ q p := by exact_mod_cast hqa p h
        norm_num at hcost'
        linarith) (by simpa using hcost)
    norm_num [removed] at hbound ⊢
    linarith
  · have hs' : (3 : ℝ) ≤ s := by exact_mod_cast (by omega : 3 ≤ s)
    have hsm : (s : ℝ) ≤ M := by exact_mod_cast hsM
    have hsr : (0 : ℝ) < s := by linarith
    have hsm1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    have hm2 : (0 : ℝ) < (M : ℝ) + 2 := by linarith
    have hsInv : 0 ≤ (1 : ℝ) - 1 / s := by
      rw [sub_nonneg, div_le_one hsr]
      linarith
    let D := ((M : ℝ) + 2) * (1 - 1 / (s : ℝ))
    have hD : 1 ≤ D := by
      have h1 : (2 : ℝ) / 3 ≤ 1 - 1 / (s : ℝ) := by
        have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hs'
        linarith
      dsimp [D]
      nlinarith [mul_le_mul (by linarith : (5 : ℝ) ≤ (M : ℝ) + 2) h1
        (by norm_num : (0 : ℝ) ≤ 2 / 3) hm2.le]
    have hbound := pair_product_linear T q hp hq hD (B := (s : ℝ))
      (fun p h ↦ by
        rw [denominator_eq]
        have h1 : (M : ℝ) + 2 ≤ q p := by exact_mod_cast hqa p h
        have h2 : (s : ℝ) ≤ p := by exact_mod_cast hps p h
        exact mul_le_mul h1 (keep_lower hsr h2) hsInv (by linarith)) hcost
    have heq : ((s : ℝ) - 1) / D = s / ((M : ℝ) + 2) := by
      dsimp [D]
      have hD' : (1 : ℝ) - 1 / (s : ℝ) ≠ 0 := (keep_pos hs).ne'
      change 1 - 1 / (s : ℝ) ≠ 0 at hD'
      field_simp [hsr.ne', hm2.ne', hD']
    calc
      _ ≤ removed s * (1 + ((s : ℝ) - 1) / D) :=
        mul_le_mul_of_nonneg_left hbound (removed_pos hs).le
      _ = ((s : ℝ) / ((s : ℝ) - 1)) * (1 + s / ((M : ℝ) + 2)) := by rw [heq, removed]
      _ ≤ _ := by
        have ha : 0 ≤ ((s : ℝ) - 2) * ((M : ℝ) - s) * M :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hmpos.le
        have hb : 0 ≤ ((s : ℝ) - 3) * M := mul_nonneg (by linarith) hmpos.le
        field_simp [hsm1, hmpos, hm2]
        nlinarith

private lemma two_missing_small_primes (T : Finset ℕ) (q : ℕ → ℕ) {M : ℕ}
    (hM : Nat.Prime M) (hM3 : 3 ≤ M)
    (hprime : ∀ p ∈ T, Nat.Prime p) (hp5 : ∀ p ∈ T, 5 ≤ p)
    (hpa : ∀ p ∈ T, p ≤ M) (hqa : ∀ p ∈ T, M + 2 ≤ q p)
    (hcost : (∏ p ∈ T, cost p (q p)) ≤ 6) :
    3 * (∏ p ∈ T, gain p (q p)) ≤ 4 * (1 + 1 / (M : ℝ)) := by
  have hp p (h : p ∈ T) : 2 ≤ p := (by decide : 2 ≤ 5).trans (hp5 p h)
  have hq p (h : p ∈ T) : p ≤ q p := by
    have := hpa p h
    have := hqa p h
    omega
  have hm : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  have hmpos : (0 : ℝ) < M := by linarith
  have hDenom p (h : p ∈ T) : ((M : ℝ) + 2) * (4 / 5) ≤ (q p : ℝ) - cost p (q p) := by
    rw [denominator_eq]
    have h1 : (M : ℝ) + 2 ≤ q p := by exact_mod_cast hqa p h
    have h2 : (5 : ℝ) ≤ p := by exact_mod_cast hp5 p h
    have h3 : (4 : ℝ) / 5 ≤ keep p := by
      have := keep_lower (by norm_num : (0 : ℝ) < 5) h2
      norm_num at this
      linarith
    exact mul_le_mul h1 h3 (by norm_num) (by linarith)
  by_cases h13 : 13 ≤ M
  · have hm13 : (13 : ℝ) ≤ M := by exact_mod_cast h13
    have h := pair_product_linear T q hp hq (D := ((M : ℝ) + 2) * (4 / 5))
      (by linarith) hDenom hcost
    calc
      _ ≤ 3 * (1 + (6 - 1) / (((M : ℝ) + 2) * (4 / 5))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by
        have ha : 0 ≤ (M : ℝ) * (4 * M - 51) := mul_nonneg hmpos.le (by linarith)
        have hb : 0 < ((M : ℝ) + 2) * (4 / 5) := by linarith
        field_simp [hmpos, hb]
        nlinarith
  by_cases h7 : M ≤ 7
  · have hsub : T ⊆ ({5, 7} : Finset ℕ) := by
      intro p h
      have hp' := hprime p h
      have hl := hp5 p h
      have hu := (hpa p h).trans h7
      interval_cases p <;> norm_num at *
    have hbound : (∏ p ∈ T, gain p (q p)) ≤ (35 : ℝ) / 24 := calc
      _ ≤ ∏ p ∈ T, removed p := prod_le_prod
        (fun p h ↦ (gain_pos (hp p h) (hq p h)).le) (fun p h ↦ gain_le_removed (hp p h))
      _ ≤ ∏ p ∈ ({5, 7} : Finset ℕ), removed p :=
        prod_le_prod_of_subset_of_one_le hsub (fun p h ↦ (removed_pos (hp p h)).le)
          (fun p h _ ↦ by simp at h; rcases h with rfl | rfl <;> norm_num [removed])
      _ = _ := by norm_num [removed]
    have hm7 : (M : ℝ) ≤ 7 := by exact_mod_cast h7
    have hinv := one_div_le_one_div_of_le hmpos hm7
    linarith
  have h11 : M = 11 := by interval_cases M <;> norm_num at *
  subst M
  norm_num at *
  by_cases h5 : 5 ∈ T
  · have hrest : (∏ p ∈ T.erase 5, cost p (q p)) ≤ (30 : ℝ) / 13 := by
      have hq5 : (13 : ℝ) ≤ q 5 := by exact_mod_cast hqa 5 h5
      have h5cost : (13 : ℝ) / 5 ≤ cost 5 (q 5) := by
        unfold cost
        norm_num
        gcongr
      have hn : 0 ≤ ∏ p ∈ T.erase 5, cost p (q p) := by
        apply prod_nonneg
        intro p h
        unfold cost
        positivity
      rw [← mul_prod_erase T (fun p ↦ cost p (q p)) h5] at hcost
      linarith [mul_le_mul_of_nonneg_right h5cost hn]
    have h := pair_product_linear (T.erase 5) q
      (fun p h ↦ hp p (mem_of_mem_erase h)) (fun p h ↦ hq p (mem_of_mem_erase h))
      (D := (52 : ℝ) / 5) (by norm_num)
      (fun p h ↦ by simpa using hDenom p (mem_of_mem_erase h)) hrest
    have hgain5 := gain_le_removed (q := q 5) (by decide : 2 ≤ 5)
    norm_num [removed] at hgain5
    rw [← mul_prod_erase T (fun p ↦ gain p (q p)) h5]
    have hprod : 0 ≤ ∏ p ∈ T.erase 5, gain p (q p) :=
      prod_nonneg fun p h ↦
        (gain_pos (hp p (mem_of_mem_erase h)) (hq p (mem_of_mem_erase h))).le
    have hstep := mul_le_mul hgain5 h hprod (by norm_num : (0 : ℝ) ≤ 5 / 4)
    linarith
  · have h := pair_product_linear T q hp hq (D := 11) (B := 6) (by norm_num)
      (fun p h ↦ by
        rw [denominator_eq]
        have h1 : (13 : ℝ) ≤ q p := by exact_mod_cast hqa p h
        have h2 : 7 ≤ p := by
          have h5p := hp5 p h
          have hne : p ≠ 5 := by rintro rfl; exact h5 h
          rcases (hprime p h).eq_two_or_odd with he | he <;> omega
        have h3 := keep_lower (by norm_num : (0 : ℝ) < 7) (by exact_mod_cast h2 : (7 : ℝ) ≤ p)
        have h4 : (6 : ℝ) / 7 ≤ keep p := by norm_num at h3; linarith
        nlinarith [mul_le_mul h1 h4 (by norm_num : (0 : ℝ) ≤ 6 / 7)
          (by linarith : 0 ≤ (q p : ℝ))]) hcost
    linarith

private lemma linear_le_power {a c : ℝ} {start n : ℕ}
    (hn : start ≤ n) (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hb : c * (start : ℝ) ≤ a ^ (start + 1)) (hs : 1 ≤ (a - 1) * (start : ℝ)) :
    c * (n : ℝ) ≤ a ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact hb
  | succ n hn ih =>
    have hcast : (start : ℝ) ≤ n := by exact_mod_cast hn
    have hin := hs.trans (mul_le_mul_of_nonneg_left hcast (by linarith : 0 ≤ a - 1))
    rw [Nat.cast_succ, show n + 1 + 1 = (n + 1) + 1 by rfl, pow_succ]
    calc
      _ ≤ c * ((n : ℝ) * a) := mul_le_mul_of_nonneg_left (by nlinarith) hc
      _ = (c * n) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma prime_weight {p m : ℕ} (hp : 3 ≤ p) (hm : p + 1 ≤ m) :
    (p : ℝ) * removed p ^ m ≤ (2 : ℝ) ^ m := by
  have hlarge : (p : ℝ) ≤ (4 / 3 : ℝ) ^ m := by
    have h := linear_le_power hp (a := (4 / 3 : ℝ)) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (by simpa using h : (p : ℝ) ≤ (4 / 3 : ℝ) ^ (p + 1)).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  have hsmall : removed p ≤ (3 : ℝ) / 2 := by
    have h := removed_le 3 (by exact_mod_cast hp : (3 : ℝ) ≤ p) (by norm_num)
    norm_num at h
    exact h
  have hr := (removed_pos (by omega : 2 ≤ p)).le
  calc
    _ ≤ (4 / 3 : ℝ) ^ m * (3 / 2 : ℝ) ^ m :=
      mul_le_mul hlarge (pow_le_pow_left₀ hr hsmall _) (pow_nonneg hr _) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private lemma combined_weight {p m : ℕ} (hp : 5 ≤ p) (hm : p + 1 ≤ m) :
    (p : ℝ) * removed p ^ m * (2 * removed 2 ^ m) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
  have hlarge : 2 * (p : ℝ) ≤ (8 / 5 : ℝ) ^ m :=
    (linear_le_power hp (a := (8 / 5 : ℝ)) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  have hsmall : removed p * removed 2 ≤ (5 : ℝ) / 2 := by
    have h := removed_le 5 (by exact_mod_cast hp : (5 : ℝ) ≤ p) (by norm_num)
    norm_num [removed] at *
    linarith
  have hr : 0 ≤ removed p * removed 2 :=
    mul_nonneg (removed_pos (by omega : 2 ≤ p)).le (removed_pos (by decide : 2 ≤ 2)).le
  calc
    _ = (2 * (p : ℝ)) * ((removed p * removed 2) ^ m) := by rw [mul_pow]; ring
    _ ≤ (8 / 5 : ℝ) ^ m * (5 / 2 : ℝ) ^ m :=
      mul_le_mul hlarge (pow_le_pow_left₀ hr hsmall _) (pow_nonneg hr _) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

private lemma unpaired_weight (W : Finset ℕ) (m : ℕ) (hcard : 2 ≤ W.card)
    (hprime : ∀ p ∈ W, Nat.Prime p) (hm : ∀ p ∈ W, p + 1 ≤ m)
    (hsmall : W ≠ {2, 3}) :
    (∏ p ∈ W, (p : ℝ) * removed p ^ m) ≤ ∏ _p ∈ W, (2 : ℝ) ^ m := by
  have hn p (h : p ∈ W) : 0 ≤ (p : ℝ) * removed p ^ m :=
    mul_nonneg (by positivity) (pow_nonneg (removed_pos (hprime p h).two_le).le _)
  have hge p (h : p ∈ W) (hp : p ≠ 2) : 3 ≤ p := by
    have := (hprime p h).two_le
    omega
  by_cases htwo : 2 ∈ W
  · obtain ⟨q, hq, hq5⟩ : ∃ q ∈ W, 5 ≤ q := by
      by_contra! h
      apply hsmall
      apply eq_of_subset_of_card_le
      · intro p hp
        have hp' := hprime p hp
        have hpl := hp'.two_le
        have hpu := h p hp
        interval_cases p <;> norm_num at *
      · simpa using hcard
    have htwo' : 2 ∈ W.erase q := mem_erase.mpr ⟨by omega, htwo⟩
    let f := fun p : ℕ ↦ (p : ℝ) * removed p ^ m
    let g := fun _ : ℕ ↦ (2 : ℝ) ^ m
    change (∏ p ∈ W, f p) ≤ ∏ p ∈ W, g p
    calc
      _ = (f q * f 2) * (∏ p ∈ (W.erase q).erase 2, f p) := by
        rw [← mul_prod_erase W f hq, ← mul_prod_erase (W.erase q) f htwo']
        exact (mul_assoc (f q) (f 2) _).symm
      _ ≤ (g q * g 2) * (∏ p ∈ (W.erase q).erase 2, g p) := by
        apply mul_le_mul (combined_weight hq5 (hm q hq))
        · apply prod_le_prod
          · exact fun p h ↦ hn p (mem_of_mem_erase (mem_of_mem_erase h))
          · exact fun p h ↦ prime_weight
              (hge p (mem_of_mem_erase (mem_of_mem_erase h)) (ne_of_mem_erase h))
              (hm p (mem_of_mem_erase (mem_of_mem_erase h)))
        · exact prod_nonneg fun p h ↦ hn p (mem_of_mem_erase (mem_of_mem_erase h))
        · positivity
      _ = _ := by rw [mul_assoc, mul_prod_erase (W.erase q) g htwo', mul_prod_erase W g hq]
  · exact prod_le_prod hn (fun p h ↦ prime_weight (hge p h (by rintro rfl; exact htwo h)) (hm p h))

private lemma pair_product_pow (T : Finset ℕ) (q : ℕ → ℕ) {m : ℕ}
    (hp : ∀ p ∈ T, 2 ≤ p) (hq : ∀ p ∈ T, p ≤ q p)
    (hm : ∀ p ∈ T, m ≤ p - 1) :
    (∏ p ∈ T, gain p (q p)) ^ m ≤ ∏ p ∈ T, cost p (q p) := by
  rw [← Finset.prod_pow]
  exact prod_le_prod (fun p h ↦ pow_nonneg (gain_pos (hp p h) (hq p h)).le _)
    (fun p h ↦ pair_gain_pow (hp p h) (hq p h) (hm p h))

private lemma compare_products (W T : Finset ℕ) (q : ℕ → ℕ) {M : ℕ} (hM : Nat.Prime M)
    (hM3 : 3 ≤ M) (hW : ∀ p ∈ W, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (hWM : ∀ p ∈ W, p ≤ M) (hTM : ∀ p ∈ T, p ≤ M)
    (hQ : ∀ p ∈ T, Nat.Prime (q p) ∧ M < q p)
    (hWT : ∀ x ∈ W, ∀ p ∈ T, x < p)
    (hcost : (∏ p ∈ T, cost p (q p)) ≤ ∏ p ∈ W, (p : ℝ)) :
    (∏ p ∈ W, removed p) * (∏ p ∈ T, gain p (q p)) ≤
      (2 : ℝ) ^ W.card * (1 + 1 / (M : ℝ)) := by
  have hp p (h : p ∈ T) : 2 ≤ p := (hT p h).two_le
  have hq p (h : p ∈ T) : p ≤ q p := (hTM p h).trans (hQ p h).2.le
  have hgap p (h : p ∈ T) : M + 2 ≤ q p := prime_gap hM (hQ p h).1 hM3 (hQ p h).2
  have hbonus : (1 : ℝ) ≤ 1 + 1 / (M : ℝ) := by
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
  by_cases h0 : W.card = 0
  · have hx := (pair_product_pow T q (m := 1) hp hq
      (fun p h ↦ by have := hp p h; omega)).trans hcost
    have hW0 := card_eq_zero.mp h0
    simp [hW0] at hx ⊢
    exact hx.trans (by simp [← one_div, hbonus])
  by_cases h1 : W.card = 1
  · obtain ⟨s, rfl⟩ := card_eq_one.mp h1
    have hs := (hW s (mem_singleton_self s)).two_le
    have hsM := hWM s (mem_singleton_self s)
    have hsp p (h : p ∈ T) := (hWT s (mem_singleton_self s) p h).le
    simpa using one_missing T q hM3 hs hsM hsp hTM hgap (by simpa using hcost)
  by_cases h23 : W = {2, 3}
  · have hp5 p (h : p ∈ T) : 5 ≤ p := by
      have hl : 3 < p := hWT 3 (by simp [h23]) p h
      rcases (hT p h).eq_two_or_odd with ha | ha <;> omega
    have hcost' : (∏ p ∈ T, cost p (q p)) ≤ 6 := hcost.trans_eq (by norm_num [h23])
    have h := two_missing_small_primes T q hM hM3 hT hp5 hTM hgap hcost'
    norm_num [h23, removed]
    simpa [one_div] using h
  have hWne : W.Nonempty := card_pos.mp (by omega)
  let pmax := W.max' hWne
  have hmax : pmax ∈ W := max'_mem W hWne
  have hmax3 : 3 ≤ pmax := by
    have hpmax := (hW pmax hmax).two_le
    by_contra! h
    have hsub : W ⊆ {2} := by
      intro p hmem
      have hp2 := (hW p hmem).two_le
      have hple := le_max' W p hmem
      change p ≤ pmax at hple
      simp only [mem_singleton]
      omega
    have hcard := card_le_card hsub
    simp at hcard
    omega
  let m := pmax + 1
  -- The gap between the largest unpaired prime and the paired primes
  -- gives a common exponent at which the cost bounds every gain.
  have hmbound p (h : p ∈ T) : m ≤ p - 1 := by
    have hgap' := prime_gap (hW pmax hmax) (hT p h) hmax3 (hWT pmax hmax p h)
    omega
  have hpaired := (pair_product_pow T q hp hq hmbound).trans hcost
  have hunpaired := unpaired_weight W m (by omega) hW
    (fun p h ↦ Nat.add_le_add_right (le_max' W p h) 1) h23
  have hpower : ((∏ p ∈ W, removed p) * (∏ p ∈ T, gain p (q p))) ^ m ≤
      ((2 : ℝ) ^ W.card) ^ m := by
    calc
      _ ≤ (∏ p ∈ W, removed p) ^ m * (∏ p ∈ W, (p : ℝ)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hpaired (pow_nonneg
          (prod_nonneg fun p h ↦ (removed_pos (hW p h).two_le).le) _)
      _ = ∏ p ∈ W, (p : ℝ) * removed p ^ m := by
        rw [prod_mul_distrib, prod_pow, mul_comm]
      _ ≤ _ := by
        simpa only [prod_const, ← pow_mul, Nat.mul_comm] using hunpaired
  have hbase := le_of_pow_le_pow_left₀ (by simp [m]) (by positivity) hpower
  exact hbase.trans (le_mul_of_one_le_right (by positivity) hbonus)

private lemma split_smallest (U : Finset ℕ) {d : ℕ} (hd : d ≤ U.card) :
    ∃ W : Finset ℕ, W ⊆ U ∧ W.card = d ∧
      ∀ p ∈ W, ∀ x ∈ U \ W, p < x := by
  let e := U.orderEmbOfFin rfl
  let f := fun i : Fin d ↦ e (i.castLE hd)
  let W := Finset.univ.image f
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact U.orderEmbOfFin_mem rfl (i.castLE hd)
  · have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective hd)
    change (Finset.univ.image f).card = d
    rw [card_image_of_injective _ hf]
    simp
  · intro p hp x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    have hxU : x ∈ U := (mem_sdiff.mp hx).1
    have hxW : x ∉ W := (mem_sdiff.mp hx).2
    have hxrange : x ∈ Set.range e := by simpa [e, range_orderEmbOfFin] using hxU
    obtain ⟨j, rfl⟩ := hxrange
    have hj : d ≤ j.val := by
      by_contra! h
      exact hxW (mem_image.mpr ⟨⟨j.val, h⟩, mem_univ _, rfl⟩)
    apply e.strictMono
    exact (i.isLt.trans_le hj)

private lemma compare_prime_sets (A B : Finset ℕ) {M : ℕ}
    (hM : Nat.Prime M) (hM3 : 3 ≤ M)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ p ≤ M) (hB : ∀ p ∈ B, Nat.Prime p)
    (hBlarge : ∀ p ∈ B \ A, M < p)
    (hcost : (∏ p ∈ B, (p : ℝ)) ≤ ∏ p ∈ A, (p : ℝ)) :
    (∏ p ∈ B, keep p) ≤ (2 : ℝ) ^ ((A.card : ℤ) - B.card) *
      ((∏ p ∈ A, keep p) * (1 + 1 / (M : ℝ))) := by
  let U := A \ B
  let V := B \ A
  have hU p (h : p ∈ U) := hA p (mem_sdiff.mp h).1
  have hV p (h : p ∈ V) := hB p (mem_sdiff.mp h).1
  have hrel : (∏ p ∈ V, (p : ℝ)) ≤ ∏ p ∈ U, (p : ℝ) := by
    rw [← prod_inter_mul_prod_sdiff B A, ← prod_inter_mul_prod_sdiff A B, inter_comm B A] at hcost
    exact le_of_mul_le_mul_left hcost (prod_pos (fun p h ↦ by
      have hpos := (hA p (mem_inter.mp h).1).1.pos
      exact_mod_cast hpos))
  have hcard : V.card ≤ U.card := by
    by_contra! h
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hU' : (∏ p ∈ U, (p : ℝ)) ≤ (M : ℝ) ^ U.card := by
      rw [← prod_const]
      exact prod_le_prod (fun p _ ↦ Nat.cast_nonneg p) (fun p hp ↦ by exact_mod_cast (hU p hp).2)
    have hV' : ((M : ℝ) + 1) ^ V.card ≤ ∏ p ∈ V, (p : ℝ) := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ ↦ by positivity) (fun p hp ↦ by exact_mod_cast hBlarge p hp)
    have hlt : (M : ℝ) ^ U.card < ((M : ℝ) + 1) ^ V.card :=
      (pow_le_pow_right₀ hm h.le).trans_lt
        (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))
    exact (not_lt_of_ge (hV'.trans (hrel.trans hU'))) hlt
  obtain ⟨W, hWU, hWcard, hWT⟩ := split_smallest U (Nat.sub_le U.card V.card)
  let T := U \ W
  have hTCard : T.card = V.card := by
    rw [card_sdiff_of_subset hWU, hWcard, Nat.sub_sub_self hcard]
  let e : T ≃ V := Finset.equivOfCardEq hTCard
  let q := fun p : ℕ ↦ if h : p ∈ T then (e ⟨p, h⟩ : ℕ) else 0
  have hqval p (h : p ∈ T) : q p = e ⟨p, h⟩ := dif_pos h
  have hq p (h : p ∈ T) : q p ∈ V := by rw [hqval p h]; exact (e ⟨p, h⟩).property
  have hinj : Set.InjOn q (T : Set ℕ) := by
    intro p hp x hx heq
    change p ∈ T at hp
    change x ∈ T at hx
    rw [hqval p hp, hqval x hx] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  have himg : T.image q = V := by
    apply eq_of_subset_of_card_le
    · rintro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact hq p hp
    · rw [card_image_of_injOn hinj, hTCard]
  have hprod {α : Type} [CommMonoid α] (f : ℕ → α) :
      (∏ p ∈ T, f (q p)) = ∏ p ∈ V, f p := by rw [← prod_image hinj, himg]
  have hcost' : (∏ p ∈ T, cost p (q p)) ≤ ∏ p ∈ W, (p : ℝ) := by
    simp only [cost, prod_div_distrib, hprod]
    have hTpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p h ↦ by
      exact_mod_cast (hU p (mem_sdiff.mp h).1).1.pos
    apply (div_le_iff₀ hTpos).mpr
    rw [mul_comm, prod_sdiff hWU]
    exact hrel
  have hcmp := compare_products W T q hM hM3
    (fun p h ↦ (hU p (hWU h)).1) (fun p h ↦ (hU p (mem_sdiff.mp h).1).1)
    (fun p h ↦ (hU p (hWU h)).2) (fun p h ↦ (hU p (mem_sdiff.mp h).1).2)
    (fun p h ↦ ⟨hV (q p) (hq p h), hBlarge (q p) (hq p h)⟩) hWT hcost'
  have hcross' : (A.card : ℤ) - B.card = (W.card : ℤ) := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h2
    change U.card + (A ∩ B).card = A.card at h1
    change V.card + (A ∩ B).card = B.card at h2
    omega
  have hcancel : ((∏ p ∈ U, keep p) * (∏ p ∈ U, removed p)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p h ↦ keep_mul_removed (hU p h).1.two_le
  have hgain : (∏ p ∈ W, removed p) * (∏ p ∈ T, gain p (q p)) =
      (∏ p ∈ U, removed p) * (∏ p ∈ V, keep p) := by
    simp only [gain, prod_mul_distrib, hprod]
    rw [← prod_sdiff (f := removed) hWU]
    change _ = ((∏ p ∈ T, removed p) * (∏ p ∈ W, removed p)) * (∏ p ∈ V, keep p)
    ring
  have hkeep : (∏ p ∈ A, keep p) * ((∏ p ∈ U, removed p) * (∏ p ∈ V, keep p)) =
      ∏ p ∈ B, keep p := by
    calc
      _ = ((∏ p ∈ A ∩ B, keep p) * (∏ p ∈ U, keep p)) *
          ((∏ p ∈ U, removed p) * (∏ p ∈ V, keep p)) := by
        rw [show (∏ p ∈ A ∩ B, keep p) * (∏ p ∈ U, keep p) = ∏ p ∈ A, keep p
          from prod_inter_mul_prod_sdiff A B keep]
      _ = (∏ p ∈ A ∩ B, keep p) * ((∏ p ∈ U, keep p) * (∏ p ∈ U, removed p)) *
          (∏ p ∈ V, keep p) := by ring
      _ = _ := by rw [hcancel, mul_one, inter_comm, prod_inter_mul_prod_sdiff]
  rw [hgain] at hcmp
  rw [hcross', zpow_natCast, ← hkeep]
  calc
    _ ≤ (∏ p ∈ A, keep p) * ((2 : ℝ) ^ W.card * (1 + 1 / (M : ℝ))) :=
      mul_le_mul_of_nonneg_left hcmp (prod_nonneg fun p h ↦ (keep_pos (hA p h).1.two_le).le)
    _ = _ := by ring

private lemma totient_ratio {n : ℕ} (hn : n ≠ 0) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, keep p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := congrArg (fun r : ℚ ↦ (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  have he : (n.totient : ℝ) = (n : ℝ) * (∏ p ∈ n.primeFactors, keep p) := by
    simpa [keep, one_div] using h
  exact (div_eq_iff hn').mpr (he.trans (mul_comm _ _))

/-- A primorial large enough to cover `n` bounds the weighted totient ratio. -/
theorem compare_totient (n k : ℕ) (hn : 2 < n)
    (hcover : n ≤ ∏ i ∈ range k, Nat.nth Nat.Prime i) :
    let P := ∏ i ∈ range k, Nat.nth Nat.Prime i
    (n.totient : ℝ) / n ≤ (2 : ℝ) ^ ((k : ℤ) - n.primeFactors.card) *
      ((P.totient : ℝ) / P * (1 + 1 / (Nat.nth Nat.Prime (k - 1) : ℝ))) := by
  let p := Nat.nth Nat.Prime
  let P i := ∏ j ∈ range i, p j
  let M := p (k - 1)
  let A := (range k).image p
  let B := n.primeFactors
  have hpri (i : ℕ) : (p i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hinc : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hPpos (i : ℕ) : 0 < P i := prod_pos fun j _ ↦ (hpri j).pos
  have hPmono : StrictMono P := strictMono_nat_of_lt_succ fun j ↦ by
    change P j < ∏ i ∈ range (j + 1), p i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (hPpos j) (hpri j).one_lt
  have hk : 2 ≤ k := by
    by_contra! h
    have hup := hPmono.monotone (by omega : k ≤ 1)
    have hPone : P 1 = 2 := by simp [P, p, Nat.nth_prime_zero_eq_two]
    rw [hPone] at hup
    change n ≤ P k at hcover
    omega
  have hM : M.Prime := hpri (k - 1)
  have hM3 : 3 ≤ M := by
    have h := hinc.monotone (by omega : 1 ≤ k - 1)
    simpa [p, M, Nat.nth_prime_one_eq_three] using h
  have hcard : A.card = k := by
    rw [card_image_of_injective _ hinc.injective, card_range]
  have hA p' (hp' : p' ∈ A) : Nat.Prime p' ∧ p' ≤ M := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp'
    exact ⟨hpri i, hinc.monotone (by have := mem_range.mp hi; omega)⟩
  have hB p' (hp' : p' ∈ B) : Nat.Prime p' := Nat.prime_of_mem_primeFactors hp'
  have hBlarge p' (hp' : p' ∈ B \ A) : M < p' := by
    by_contra! h
    have hprime := hB p' (mem_sdiff.mp hp').1
    obtain ⟨i, hi⟩ := Nat.subset_range_nth hprime
    change p i = p' at hi
    rw [← hi] at h
    change p i ≤ p (k - 1) at h
    have h' := hinc.le_iff_le.mp h
    exact (mem_sdiff.mp hp').2 (mem_image.mpr ⟨i, mem_range.mpr (by omega), hi⟩)
  have hAprod : (∏ q ∈ A, q) = P k :=
    prod_image (fun _ _ _ _ h ↦ hinc.injective h)
  have hcost : (∏ q ∈ B, (q : ℝ)) ≤ ∏ q ∈ A, (q : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod, hAprod, Nat.cast_le]
    exact (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)).trans hcover
  have hpf : (P k).primeFactors = A := by
    rw [← hAprod]
    exact Nat.primeFactors_prod fun q hq ↦ (hA q hq).1
  dsimp
  change (n.totient : ℝ) / n ≤ (2 : ℝ) ^ ((k : ℤ) - n.primeFactors.card) *
    (((P k).totient : ℝ) / P k * (1 + 1 / (M : ℝ)))
  rw [totient_ratio (by omega : n ≠ 0), totient_ratio (hPpos k).ne', hpf, ← hcard]
  exact compare_prime_sets A B hM hM3 hA hB hBlarge hcost

end TotientPrimorial

theorem OMA.solution : OMA.R_mo_311650_R1.H2 := by
  unfold OMA.R_mo_311650_R1.H2
  intro n hn
  apply TotientPrimorial.compare_totient n _ hn
  change OMA.S_mo_311650.s n ∈
    {k : ℕ | n ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i}
  unfold OMA.S_mo_311650.s
  apply Nat.sInf_mem
  refine ⟨n, ?_⟩
  change n ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  have hpos (k : ℕ) : 0 < ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
    Finset.prod_pos fun i _ ↦ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
  have hmono : StrictMono (fun k : ℕ ↦ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [Finset.prod_range_succ]
      exact lt_mul_of_one_lt_right (hpos k)
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_lt
  exact hmono.le_apply
