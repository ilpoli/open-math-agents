import OMAReductions.R_mo_190458_R1
import Mathlib

namespace Mo190458H4

open OMA.S_mo_190458 Filter Finset
open scoped Topology

private lemma prob_pos (j : ℕ) : 0 < prob j := by
  unfold prob; positivity

private lemma prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  calc (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j * (1 / 2) := by rw [pow_succ]
    _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 2 := one_mul _

/-- Elementary bound `|log (1 + u) - u| ≤ 2 * u ^ 2` for `|u| ≤ 1 / 2`. -/
private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  rw [abs_le] at hu ⊢
  have h1u : 0 < 1 + u := by linarith
  have hupper : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1u
    linarith
  have hlower : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
    have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    have h2 : u - 2 * u ^ 2 ≤ u / (1 + u) := by
      rw [le_div_iff₀ h1u]
      nlinarith
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Elementary bound `|exp x - 1| ≤ 2 * |x|` for `|x| ≤ 1 / 2`. -/
private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  rw [abs_le] at hx
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
    rw [abs_of_nonneg (by linarith)]
    have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h3 : 0 < 1 - x := by linarith
    have h4 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]
      exact inv_anti₀ h3 h2
    have h5 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h3]
      nlinarith
    linarith
  · rw [abs_of_nonpos hx0]
    have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0
    have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma binMass_succ_mul (n : ℕ) (p : ℝ) (m : ℕ) (hm : m < n) :
    ((m + 1 : ℕ) : ℝ) * (1 - p) * binMass n p (m + 1) =
      ((n - m : ℕ) : ℝ) * p * binMass n p m := by
  unfold binMass
  have hch : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
    have := Nat.choose_succ_right_eq n m
    linarith
  have hch_r : ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) = ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast hch
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hpow : (1 - p) ^ (n - m) = (1 - p) ^ (n - (m + 1)) * (1 - p) := by
    rw [← pow_succ, hsub]
  rw [pow_succ p m, hpow]
  linear_combination p ^ m * p * ((1 - p) ^ (n - (m + 1)) * (1 - p)) * hch_r

private lemma binMass_pos_of_le (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : r ≤ n) :
    0 < binMass n p r := by
  unfold binMass
  have h1p : 0 < 1 - p := by linarith
  have hch : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  positivity

private lemma single_step_log_error (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (M : ℝ) (hM : 1 ≤ M) (r : ℕ) (hr : r < n)
    (hv_ge : 4 * M ≤ Real.sqrt ((n : ℝ) * p * (1 - p)))
    (ht_le : |(r : ℝ) - (n : ℝ) * p| ≤ M * Real.sqrt ((n : ℝ) * p * (1 - p))) :
    let v := (n : ℝ) * p * (1 - p)
    |Real.log (binMass n p (r + 1) / binMass n p r) -
      (-((((r + 1 : ℕ) : ℝ) - (n : ℝ) * p) ^ 2 - ((r : ℝ) - (n : ℝ) * p) ^ 2) / (2 * v))| ≤
      (11 * M ^ 2) / v := by
  intro v
  have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have hsqv_pos : 0 < Real.sqrt v := by linarith
  have hv_pos : 0 < v := by
    have : 0 < Real.sqrt v ^ 2 := sq_pos_of_pos hsqv_pos
    rwa [Real.sq_sqrt (by dsimp [v]; positivity)] at this
  have hsqv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hnp_pos : 0 < (n : ℝ) * p := by
    have : v = (n : ℝ) * p * (1 - p) := rfl
    nlinarith
  have hn1p_pos : 0 < (n : ℝ) * (1 - p) := by
    have : v = (n : ℝ) * (1 - p) * p := by dsimp [v]; ring
    nlinarith
  let t : ℝ := (r : ℝ) - (n : ℝ) * p
  have hratio : binMass n p (r + 1) / binMass n p r =
      (1 - t / ((n : ℝ) * (1 - p))) / (1 + (t + 1) / ((n : ℝ) * p)) := by
    have hmul := binMass_succ_mul n p r hr
    have hbm_pos : 0 < binMass n p r := binMass_pos_of_le n p hp0 (by linarith) hr.le
    have hden_pos : 0 < ((r + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have h1 : binMass n p (r + 1) / binMass n p r =
        ((n - r : ℕ) : ℝ) * p / (((r + 1 : ℕ) : ℝ) * (1 - p)) := by
      rw [div_eq_div_iff hbm_pos.ne' hden_pos.ne']
      linarith
    rw [h1]
    have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr.le
    rw [hsub]
    have hnum_eq : 1 - t / ((n : ℝ) * (1 - p)) = ((n : ℝ) - (r : ℝ)) / ((n : ℝ) * (1 - p)) := by
      dsimp [t]
      have hne : (n : ℝ) * (1 - p) ≠ 0 := hn1p_pos.ne'
      rw [one_sub_div hne]; ring
    have hden_eq : 1 + (t + 1) / ((n : ℝ) * p) = ((r + 1 : ℕ) : ℝ) / ((n : ℝ) * p) := by
      dsimp [t]
      have hne : (n : ℝ) * p ≠ 0 := hnp_pos.ne'
      rw [one_add_div hne]; push_cast; ring
    rw [hnum_eq, hden_eq, div_div_div_eq]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1p_ne : 1 - p ≠ 0 := by linarith
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hu1 : |-t / ((n : ℝ) * (1 - p))| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hn1p_pos, div_le_iff₀ hn1p_pos]
    have hv_le_n1p : v ≤ (n : ℝ) * (1 - p) := by
      dsimp [v]; nlinarith
    calc |t| ≤ M * Real.sqrt v := ht_le
      _ ≤ (Real.sqrt v / 4) * Real.sqrt v := mul_le_mul_of_nonneg_right (by linarith) hsqv_pos.le
      _ = v / 4 := by rw [div_mul_eq_mul_div, ← sq, hsqv_sq]
      _ ≤ (1 / 2) * ((n : ℝ) * (1 - p)) := by linarith
  have hu2 : |(t + 1) / ((n : ℝ) * p)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hnp_pos, div_le_iff₀ hnp_pos]
    have hv_le_np : v ≤ (n : ℝ) * p := by
      dsimp [v]; nlinarith
    have ht1 : |t + 1| ≤ (M + 1) * Real.sqrt v := by
      have habs : |t + 1| ≤ |t| + 1 := by simpa using abs_add_le t 1
      have h1_le : 1 ≤ Real.sqrt v := by linarith
      linarith
    calc |t + 1| ≤ (M + 1) * Real.sqrt v := ht1
      _ ≤ (Real.sqrt v / 2) * Real.sqrt v := mul_le_mul_of_nonneg_right (by linarith) hsqv_pos.le
      _ = v / 2 := by rw [div_mul_eq_mul_div, ← sq, hsqv_sq]
      _ ≤ (1 / 2) * ((n : ℝ) * p) := by linarith
  have h1u1 : 0 < 1 - t / ((n : ℝ) * (1 - p)) := by
    have h1 := (abs_le.mp hu1).1
    rw [neg_div] at h1; linarith
  have h1u2 : 0 < 1 + (t + 1) / ((n : ℝ) * p) := by
    have := (abs_le.mp hu2).1; linarith
  rw [hratio, Real.log_div h1u1.ne' h1u2.ne']
  have he1 := abs_log_one_add_sub_le hu1
  have he2 := abs_log_one_add_sub_le hu2
  have hlin_id : -t / ((n : ℝ) * (1 - p)) - (t + 1) / ((n : ℝ) * p) -
      (-((((r + 1 : ℕ) : ℝ) - (n : ℝ) * p) ^ 2 - ((r : ℝ) - (n : ℝ) * p) ^ 2) / (2 * v)) =
      (p - 1 / 2) / v := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1p_ne : 1 - p ≠ 0 := by linarith
    dsimp [t, v]; push_cast; field_simp; ring
  have hsub_eq : Real.log (1 - t / ((n : ℝ) * (1 - p))) - Real.log (1 + (t + 1) / ((n : ℝ) * p)) -
      (-((((r + 1 : ℕ) : ℝ) - (n : ℝ) * p) ^ 2 - ((r : ℝ) - (n : ℝ) * p) ^ 2) / (2 * v)) =
      (Real.log (1 + (-t / ((n : ℝ) * (1 - p)))) - (-t / ((n : ℝ) * (1 - p)))) -
      (Real.log (1 + (t + 1) / ((n : ℝ) * p)) - (t + 1) / ((n : ℝ) * p)) +
      (p - 1 / 2) / v := by
    rw [← hlin_id]; ring_nf
  rw [hsub_eq]
  have htri : |Real.log (1 + -t / ((n : ℝ) * (1 - p))) - -t / ((n : ℝ) * (1 - p)) -
      (Real.log (1 + (t + 1) / ((n : ℝ) * p)) - (t + 1) / ((n : ℝ) * p)) + (p - 1 / 2) / v| ≤
      2 * (-t / ((n : ℝ) * (1 - p))) ^ 2 + 2 * ((t + 1) / ((n : ℝ) * p)) ^ 2 + |(p - 1 / 2) / v| := by
    have h1 := abs_add_le
      (Real.log (1 + -t / ((n : ℝ) * (1 - p))) - -t / ((n : ℝ) * (1 - p)) -
        (Real.log (1 + (t + 1) / ((n : ℝ) * p)) - (t + 1) / ((n : ℝ) * p)))
      ((p - 1 / 2) / v)
    have h2 := abs_sub
      (Real.log (1 + -t / ((n : ℝ) * (1 - p))) - -t / ((n : ℝ) * (1 - p)))
      (Real.log (1 + (t + 1) / ((n : ℝ) * p)) - (t + 1) / ((n : ℝ) * p))
    linarith
  have hq1 : 2 * (-t / ((n : ℝ) * (1 - p))) ^ 2 ≤ 2 * M ^ 2 / v := by
    have hv_le : v ≤ (n : ℝ) * (1 - p) := by dsimp [v]; nlinarith
    have htsq : t ^ 2 ≤ M ^ 2 * v := by
      have h1 : t ^ 2 ≤ (M * Real.sqrt v) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < M * Real.sqrt v)]; exact ht_le)
      rwa [mul_pow, hsqv_sq] at h1
    have hvsq : v ^ 2 ≤ ((n : ℝ) * (1 - p)) ^ 2 :=
      pow_le_pow_left₀ hv_pos.le hv_le 2
    rw [neg_div, neg_sq, div_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hn1p_pos) hv_pos]
    calc 2 * t ^ 2 * v ≤ 2 * (M ^ 2 * v) * v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htsq (by norm_num)) hv_pos.le
      _ = 2 * M ^ 2 * v ^ 2 := by ring
      _ ≤ 2 * M ^ 2 * ((n : ℝ) * (1 - p)) ^ 2 := mul_le_mul_of_nonneg_left hvsq (by positivity)
  have hq2 : 2 * ((t + 1) / ((n : ℝ) * p)) ^ 2 ≤ 8 * M ^ 2 / v := by
    have hv_le : v ≤ (n : ℝ) * p := by
      dsimp [v]
      calc (n : ℝ) * p * (1 - p) ≤ (n : ℝ) * p * 1 := mul_le_mul_of_nonneg_left (by linarith) hnp_pos.le
        _ = (n : ℝ) * p := mul_one _
    have ht1 : |t + 1| ≤ 2 * M * Real.sqrt v := by
      have habs : |t + 1| ≤ |t| + 1 := by simpa using abs_add_le t 1
      have h1_le : 1 ≤ M * Real.sqrt v :=
        one_le_mul_of_one_le_of_one_le hM (by linarith)
      linarith
    have ht1sq : (t + 1) ^ 2 ≤ 4 * M ^ 2 * v := by
      have h1 : (t + 1) ^ 2 ≤ (2 * M * Real.sqrt v) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < 2 * M * Real.sqrt v)]; exact ht1)
      rw [mul_pow, mul_pow, hsqv_sq] at h1
      linarith
    have hvsq : v ^ 2 ≤ ((n : ℝ) * p) ^ 2 :=
      pow_le_pow_left₀ hv_pos.le hv_le 2
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hnp_pos) hv_pos]
    calc 2 * (t + 1) ^ 2 * v ≤ 2 * (4 * M ^ 2 * v) * v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1sq (by norm_num)) hv_pos.le
      _ = 8 * M ^ 2 * v ^ 2 := by ring
      _ ≤ 8 * M ^ 2 * ((n : ℝ) * p) ^ 2 := mul_le_mul_of_nonneg_left hvsq (by positivity)
  have hq3 : |(p - 1 / 2) / v| ≤ M ^ 2 / v := by
    rw [abs_div, abs_of_pos hv_pos]
    apply div_le_div_of_nonneg_right _ hv_pos.le
    rw [abs_le]
    have : (1 : ℝ) ≤ M ^ 2 := by nlinarith
    constructor <;> linarith
  calc _ ≤ 2 * (-t / ((n : ℝ) * (1 - p))) ^ 2 + 2 * ((t + 1) / ((n : ℝ) * p)) ^ 2 + |(p - 1 / 2) / v| := htri
    _ ≤ 2 * M ^ 2 / v + 8 * M ^ 2 / v + M ^ 2 / v := by linarith
    _ = 11 * M ^ 2 / v := by ring

private lemma coord_log_error (n j : ℕ) (M : ℝ) (hM : 1 ≤ M) (k₁ k₀ : ℕ)
    (hv_ge : 4 * M ≤ Real.sqrt (variance n j))
    (hk₁_le : |(k₁ : ℝ) - (n : ℝ) * prob j| ≤ M * Real.sqrt (variance n j))
    (hk₀_le : |(k₀ : ℝ) - (n : ℝ) * prob j| ≤ M * Real.sqrt (variance n j)) :
    0 < binMass n (prob j) k₁ ∧ 0 < binMass n (prob j) k₀ ∧
    |Real.log (binMass n (prob j) k₁ / binMass n (prob j) k₀) -
      (-(1 / 2 : ℝ) * ((((k₁ : ℝ) - (n : ℝ) * prob j) ^ 2 -
        ((k₀ : ℝ) - (n : ℝ) * prob j) ^ 2) / variance n j))| ≤
      22 * M ^ 3 / Real.sqrt (variance n j) := by
  let p := prob j
  let v := variance n j
  have hp0 : 0 < p := prob_pos j
  have hp1 : p ≤ 1 / 2 := prob_le_half j
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have hsqv_pos : 0 < Real.sqrt v := by linarith
  have hv_pos : 0 < v := by
    have : 0 < Real.sqrt v ^ 2 := sq_pos_of_pos hsqv_pos
    rwa [Real.sq_sqrt (by dsimp [v, variance]; positivity)] at this
  have hsqv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
  -- Show any r between min k₀ k₁ and max k₀ k₁ satisfies r ≤ n (and < n if < max)
  have hbound_n : ∀ r : ℕ, |(r : ℝ) - (n : ℝ) * p| ≤ M * Real.sqrt v → r < n := by
    intro r hr
    have h1 : (r : ℝ) ≤ (n : ℝ) * p + M * Real.sqrt v := by linarith [(abs_le.mp hr).2]
    have h2 : M * Real.sqrt v ≤ v / 4 := by
      have : M * Real.sqrt v ≤ (Real.sqrt v / 4) * Real.sqrt v :=
        mul_le_mul_of_nonneg_right (by linarith) hsqv_pos.le
      rwa [div_mul_eq_mul_div, ← sq, hsqv_sq] at this
    have hv_le : v ≤ (n : ℝ) * (1 - p) := by
      dsimp [v, variance]
      have hn1p : 0 ≤ (n : ℝ) * (1 - p) := by positivity
      calc (n : ℝ) * p * (1 - p) = (n : ℝ) * (1 - p) * p := by ring
        _ ≤ (n : ℝ) * (1 - p) * 1 := mul_le_mul_of_nonneg_left (by linarith) hn1p
        _ = (n : ℝ) * (1 - p) := mul_one _
    have hlt : (r : ℝ) < (n : ℝ) := by
      have : (n : ℝ) * p + (n : ℝ) * (1 - p) = (n : ℝ) := by ring
      have hn1p : 0 < (n : ℝ) * (1 - p) := by linarith
      linarith
    exact_mod_cast hlt
  have hk₁_lt : k₁ < n := hbound_n k₁ hk₁_le
  have hk₀_lt : k₀ < n := hbound_n k₀ hk₀_le
  have hpos1 : 0 < binMass n p k₁ := binMass_pos_of_le n p hp0 (by linarith) hk₁_lt.le
  have hpos0 : 0 < binMass n p k₀ := binMass_pos_of_le n p hp0 (by linarith) hk₀_lt.le
  refine ⟨hpos1, hpos0, ?_⟩
  -- Helper for a ≤ b
  have hordered : ∀ a b : ℕ, a ≤ b →
      |(a : ℝ) - (n : ℝ) * p| ≤ M * Real.sqrt v →
      |(b : ℝ) - (n : ℝ) * p| ≤ M * Real.sqrt v →
      |Real.log (binMass n p b / binMass n p a) -
        (-(1 / 2 : ℝ) * ((((b : ℝ) - (n : ℝ) * p) ^ 2 - ((a : ℝ) - (n : ℝ) * p) ^ 2) / v))| ≤
        22 * M ^ 3 / Real.sqrt v := by
    intro a b hab ha hb
    have htel_log : Real.log (binMass n p b / binMass n p a) =
        ∑ r ∈ Finset.Ico a b, Real.log (binMass n p (r + 1) / binMass n p r) := by
      have hpos : ∀ r ∈ Finset.Icc a b, 0 < binMass n p r := by
        intro r hr
        have hrb : r ≤ b := (Finset.mem_Icc.mp hr).2
        exact binMass_pos_of_le n p hp0 (by linarith) (hrb.trans (hbound_n b hb).le)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab hb
      induction d with
      | zero => simp [div_self (hpos a (by simp)).ne']
      | succ d ih =>
        have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
          ext x; simp [Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hpa : 0 < binMass n p a := hpos a (by simp only [Finset.mem_Icc]; omega)
        have hpd : 0 < binMass n p (a + d) := hpos (a + d) (by simp only [Finset.mem_Icc]; omega)
        have hpd1 : 0 < binMass n p (a + d + 1) := hpos (a + d + 1) (by simp only [Finset.mem_Icc]; omega)
        have hih := ih (fun r hr => hpos r (by simp only [Finset.mem_Icc] at hr ⊢; omega))
        rw [← hih, ← Real.log_mul (div_pos hpd1 hpd).ne' (div_pos hpd hpa).ne']
        congr 1; rw [show a + (d + 1) = a + d + 1 by omega]; field_simp
    have htel_quad : -(1 / 2 : ℝ) * ((((b : ℝ) - (n : ℝ) * p) ^ 2 - ((a : ℝ) - (n : ℝ) * p) ^ 2) / v) =
        ∑ r ∈ Finset.Ico a b,
          (-((((r + 1 : ℕ) : ℝ) - (n : ℝ) * p) ^ 2 - ((r : ℝ) - (n : ℝ) * p) ^ 2) / (2 * v)) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab hb htel_log
      induction d with
      | zero => simp
      | succ d ih =>
        have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
          ext x; simp [Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert (by simp), ← ih]
        push_cast; ring
    rw [htel_log, htel_quad, ← Finset.sum_sub_distrib]
    have hstep_sum : |∑ r ∈ Finset.Ico a b,
        (Real.log (binMass n p (r + 1) / binMass n p r) -
          (-((((r + 1 : ℕ) : ℝ) - (n : ℝ) * p) ^ 2 - ((r : ℝ) - (n : ℝ) * p) ^ 2) / (2 * v)))| ≤
        ∑ _r ∈ Finset.Ico a b, (11 * M ^ 2 / v) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have hra : a ≤ r := (Finset.mem_Ico.mp hr).1
      have hrb : r < b := (Finset.mem_Ico.mp hr).2
      have hrt : |(r : ℝ) - (n : ℝ) * p| ≤ M * Real.sqrt v := by
        rw [abs_le] at ha hb ⊢
        have hra' : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hra
        have hrb' : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb.le
        exact ⟨by linarith, by linarith⟩
      exact single_step_log_error n p hp0 hp1 M hM r (hbound_n r hrt) hv_ge hrt
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hstep_sum
    have hba : ((b - a : ℕ) : ℝ) ≤ 2 * M * Real.sqrt v := by
      rw [Nat.cast_sub hab]
      rw [abs_le] at ha hb
      linarith
    calc _ ≤ ((b - a : ℕ) : ℝ) * (11 * M ^ 2 / v) := hstep_sum
      _ ≤ (2 * M * Real.sqrt v) * (11 * M ^ 2 / v) :=
          mul_le_mul_of_nonneg_right hba (by positivity)
      _ = 22 * M ^ 3 / Real.sqrt v := by
          rw [mul_div_assoc', div_eq_div_iff hv_pos.ne' hsqv_pos.ne']
          linear_combination (22 * M ^ 3) * hsqv_sq
  rcases le_total k₀ k₁ with h01 | h10
  · exact hordered k₀ k₁ h01 hk₀_le hk₁_le
  · have h := hordered k₁ k₀ h10 hk₁_le hk₀_le
    have hneg : Real.log (binMass n p k₁ / binMass n p k₀) -
        (-(1 / 2 : ℝ) * ((((k₁ : ℝ) - (n : ℝ) * p) ^ 2 - ((k₀ : ℝ) - (n : ℝ) * p) ^ 2) / v)) =
        -(Real.log (binMass n p k₀ / binMass n p k₁) -
          (-(1 / 2 : ℝ) * ((((k₀ : ℝ) - (n : ℝ) * p) ^ 2 - ((k₁ : ℝ) - (n : ℝ) * p) ^ 2) / v))) := by
      rw [Real.log_div hpos1.ne' hpos0.ne', Real.log_div hpos0.ne' hpos1.ne']
      ring
    rw [hneg, abs_neg]
    exact h

theorem central_ratio_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ → ℕ, central n A k →
        |(cylinder n prob k (dim n) / cylinder n prob (mode n) (dim n)) /
          gaussRatio n k - 1| ≤ C / Real.sqrt (Real.sqrt (n : ℝ)) := by
  let M : ℝ := max A 1
  have hM1 : 1 ≤ M := le_max_right A 1
  have hAM : A ≤ M := le_max_left A 1
  let K : ℝ := 22 * M ^ 3 * 8
  have hK_pos : 0 < K := by positivity
  refine ⟨2 * K, by positivity, ?_⟩
  -- Pick N₀ so that for n ≥ N₀:
  -- 1) √(√n / 2) ≥ 4 * M (i.e. n ≥ 2 * (4 * M)^4)
  -- 2) K / √√n ≤ 1 / 2 (i.e. n ≥ (2 * K)^4)
  let N₀ : ℕ := max 16 (max (⌈4 * (4 * M) ^ 4⌉₊ + 1) (⌈(2 * K) ^ 4⌉₊ + 1))
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hqtn_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsqn_pos
  have h4M : 4 * M ≤ Real.sqrt (Real.sqrt (n : ℝ) / 2) := by
    have h1 : 4 * (4 * M) ^ 4 ≤ (n : ℝ) := by
      have : ⌈4 * (4 * M) ^ 4⌉₊ ≤ n := le_trans (le_trans (by omega) (le_max_left _ _))
        (le_trans (le_max_right _ _) hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 : (4 * M) ^ 2 ≤ Real.sqrt (n : ℝ) / 2 := by
      have hsq : (2 * (4 * M) ^ 2) ^ 2 ≤ (n : ℝ) := by nlinarith
      have hrt : 2 * (4 * M) ^ 2 ≤ Real.sqrt (n : ℝ) := by
        calc 2 * (4 * M) ^ 2 = Real.sqrt ((2 * (4 * M) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
      linarith
    calc 4 * M = Real.sqrt ((4 * M) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.sqrt (n : ℝ) / 2) := Real.sqrt_le_sqrt h2
  have hK_half : K / Real.sqrt (Real.sqrt (n : ℝ)) ≤ 1 / 2 := by
    have h1 : (2 * K) ^ 4 ≤ (n : ℝ) := by
      have : ⌈(2 * K) ^ 4⌉₊ ≤ n := le_trans (le_trans (by omega) (le_max_right _ _))
        (le_trans (le_max_right _ _) hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 : (2 * K) ^ 2 ≤ Real.sqrt (n : ℝ) := by
      calc (2 * K) ^ 2 = Real.sqrt (((2 * K) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h3 : 2 * K ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
      calc 2 * K = Real.sqrt ((2 * K) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_le_sqrt h2
    rw [div_le_iff₀ hqtn_pos]
    linarith
  have h2dim_le : (2 : ℝ) ^ (dim n) ≤ Real.sqrt (n : ℝ) := by
    have h1 : 2 * dim n ≤ Nat.log 2 n := Nat.mul_div_le (Nat.log 2 n) 2
    have h2 : 2 ^ (2 * dim n) ≤ n := (Nat.pow_le_pow_right (by norm_num) h1).trans (Nat.pow_log_le_self 2 (by omega))
    have h2r : ((2 : ℝ) ^ dim n) ^ 2 ≤ (n : ℝ) := by
      rw [← pow_mul, mul_comm]; exact_mod_cast h2
    calc (2 : ℝ) ^ dim n = Real.sqrt (((2 : ℝ) ^ dim n) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h2r
  intro k hcent
  have hvar_ge : ∀ j < dim n, Real.sqrt (n : ℝ) / 2 ≤ variance n j := by
    intro j hj
    have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ dim n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2le : (2 : ℝ) ^ (j + 1) ≤ Real.sqrt (n : ℝ) := hpow.trans h2dim_le
    have hnp : Real.sqrt (n : ℝ) ≤ (n : ℝ) * prob j := by
      unfold prob
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      calc Real.sqrt (n : ℝ) * (2 : ℝ) ^ (j + 1)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left h2le hsqn_pos.le
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    unfold variance
    have h1p : (1 / 2 : ℝ) ≤ 1 - prob j := by linarith [prob_le_half j]
    nlinarith
  have hcoord : ∀ j < dim n,
      0 < binMass n (prob j) (k j) ∧ 0 < binMass n (prob j) (mode n j) ∧
      |Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
        (-(1 / 2 : ℝ) * ((((k j : ℝ) - (n : ℝ) * prob j) ^ 2 -
          ((mode n j : ℝ) - (n : ℝ) * prob j) ^ 2) / variance n j))| ≤
        22 * M ^ 3 / Real.sqrt (variance n j) := by
    intro j hj
    have hv_ge : 4 * M ≤ Real.sqrt (variance n j) :=
      h4M.trans (Real.sqrt_le_sqrt (hvar_ge j hj))
    have hk_le : |(k j : ℝ) - (n : ℝ) * prob j| ≤ M * Real.sqrt (variance n j) :=
      (hcent j hj).trans (mul_le_mul_of_nonneg_right hAM (Real.sqrt_nonneg _))
    have hmode_le : |(mode n j : ℝ) - (n : ℝ) * prob j| ≤ M * Real.sqrt (variance n j) := by
      have h1 : |(mode n j : ℝ) - (n : ℝ) * prob j| ≤ 1 := by
        have hlo : (mode n j : ℝ) * (2 : ℝ) ^ (j + 1) ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.div_mul_le_self (n + 1) (2 ^ (j + 1))
        have hhi : (n : ℝ) + 1 < ((mode n j : ℝ) + 1) * (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self (mode n j))
        have hp2 : prob j * (2 : ℝ) ^ (j + 1) = 1 := by unfold prob; rw [← mul_pow]; norm_num
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        rw [abs_le]
        constructor <;> nlinarith
      have hsq1 : (1 : ℝ) ≤ M * Real.sqrt (variance n j) := by nlinarith
      linarith
    exact coord_log_error n j M hM1 (k j) (mode n j) hv_ge hk_le hmode_le
  -- Express (cylinder k / cylinder mode) / gaussRatio = exp E
  let E : ℝ := ∑ j ∈ Finset.range (dim n),
    (Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
      (-(1 / 2 : ℝ) * ((((k j : ℝ) - (n : ℝ) * prob j) ^ 2 -
        ((mode n j : ℝ) - (n : ℝ) * prob j) ^ 2) / variance n j)))
  have hexp_eq : (cylinder n prob k (dim n) / cylinder n prob (mode n) (dim n)) / gaussRatio n k =
      Real.exp E := by
    unfold cylinder gaussRatio
    rw [← Finset.prod_div_distrib]
    have hprod_pos : ∀ j ∈ Finset.range (dim n),
        0 < binMass n (prob j) (k j) / binMass n (prob j) (mode n j) := by
      intro j hj
      exact div_pos (hcoord j (Finset.mem_range.mp hj)).1 (hcoord j (Finset.mem_range.mp hj)).2.1
    have hprod_eq : ∏ j ∈ Finset.range (dim n), (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) =
        Real.exp (∑ j ∈ Finset.range (dim n),
          Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j))) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j hj
      exact (Real.exp_log (hprod_pos j hj)).symm
    rw [hprod_eq, ← Real.exp_sub]
    congr 1
    dsimp [E]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Bound |E| ≤ K / √√n
  have hE_le : |E| ≤ K / Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 : |E| ≤ ∑ j ∈ Finset.range (dim n), (22 * M ^ 3 / Real.sqrt (variance n j)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j hj => (hcoord j (Finset.mem_range.mp hj)).2.2)
    have hterm : ∀ j ∈ Finset.range (dim n),
        22 * M ^ 3 / Real.sqrt (variance n j) ≤
          (22 * M ^ 3 * Real.sqrt 2 / Real.sqrt (n : ℝ)) * (Real.sqrt 2) ^ (j + 1) := by
      intro j hj
      have hv_lo : (n : ℝ) / (2 * (2 : ℝ) ^ (j + 1)) ≤ variance n j := by
        have h1p : (1 / 2 : ℝ) ≤ 1 - prob j := by linarith [prob_le_half j]
        unfold variance
        have hp_eq : prob j = ((2 : ℝ) ^ (j + 1))⁻¹ := by unfold prob; rw [one_div_pow, one_div]
        rw [hp_eq] at h1p ⊢
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        rw [div_le_iff₀ (by positivity)]
        have : (n : ℝ) * ((2 : ℝ) ^ (j + 1))⁻¹ * (1 - ((2 : ℝ) ^ (j + 1))⁻¹) * (2 * (2 : ℝ) ^ (j + 1)) =
            2 * (n : ℝ) * (1 - ((2 : ℝ) ^ (j + 1))⁻¹) := by field_simp
        rw [this]
        nlinarith
      have hsqv_lo : Real.sqrt (n : ℝ) / (Real.sqrt 2 * (Real.sqrt 2) ^ (j + 1)) ≤ Real.sqrt (variance n j) := by
        have h2pow : ((Real.sqrt 2) ^ (j + 1)) ^ 2 = (2 : ℝ) ^ (j + 1) := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        have hden : Real.sqrt (2 * (2 : ℝ) ^ (j + 1)) = Real.sqrt 2 * (Real.sqrt 2) ^ (j + 1) := by
          rw [Real.sqrt_mul (by norm_num), ← h2pow, Real.sqrt_sq (by positivity)]
        rw [← hden, ← Real.sqrt_div hn_pos.le]
        exact Real.sqrt_le_sqrt hv_lo
      have hsqv_pos : 0 < Real.sqrt (variance n j) := by
        have := hvar_ge j (Finset.mem_range.mp hj)
        exact Real.sqrt_pos.mpr (by linarith)
      have hlo_pos : 0 < Real.sqrt (n : ℝ) / (Real.sqrt 2 * (Real.sqrt 2) ^ (j + 1)) := by positivity
      calc 22 * M ^ 3 / Real.sqrt (variance n j)
          ≤ 22 * M ^ 3 / (Real.sqrt (n : ℝ) / (Real.sqrt 2 * (Real.sqrt 2) ^ (j + 1))) :=
            div_le_div_of_nonneg_left (by positivity) hlo_pos hsqv_lo
        _ = (22 * M ^ 3 * Real.sqrt 2 / Real.sqrt (n : ℝ)) * (Real.sqrt 2) ^ (j + 1) := by
            field_simp
    have h2 : |E| ≤ (22 * M ^ 3 * Real.sqrt 2 / Real.sqrt (n : ℝ)) *
        ∑ j ∈ Finset.range (dim n), (Real.sqrt 2) ^ (j + 1) := by
      calc |E| ≤ ∑ j ∈ Finset.range (dim n), (22 * M ^ 3 / Real.sqrt (variance n j)) := h1
        _ ≤ ∑ j ∈ Finset.range (dim n), ((22 * M ^ 3 * Real.sqrt 2 / Real.sqrt (n : ℝ)) * (Real.sqrt 2) ^ (j + 1)) :=
            Finset.sum_le_sum hterm
        _ = _ := by rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range (dim n), (Real.sqrt 2) ^ (j + 1) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
      have hsum : (Real.sqrt 2 - 1) * ∑ j ∈ Finset.range (dim n), (Real.sqrt 2) ^ (j + 1) =
          Real.sqrt 2 * ((Real.sqrt 2) ^ dim n - 1) := by
        induction dim n with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ (Real.sqrt 2) d]
          ring
      have hrt2_gt : (1.4 : ℝ) ≤ Real.sqrt 2 := by
        have : (1.4 : ℝ) ^ 2 ≤ 2 := by norm_num
        calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
      have hrt2_lt : Real.sqrt 2 ≤ (1.5 : ℝ) := by
        have : (2 : ℝ) ≤ (1.5 : ℝ) ^ 2 := by norm_num
        calc Real.sqrt 2 ≤ Real.sqrt ((1.5 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
          _ = 1.5 := Real.sqrt_sq (by norm_num)
      have hpow_le : (Real.sqrt 2) ^ dim n ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
        have hsq : ((Real.sqrt 2) ^ dim n) ^ 2 = (2 : ℝ) ^ dim n := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        calc (Real.sqrt 2) ^ dim n = Real.sqrt (((Real.sqrt 2) ^ dim n) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt ((2 : ℝ) ^ dim n) := by rw [hsq]
          _ ≤ Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_le_sqrt h2dim_le
      nlinarith
    have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    calc |E| ≤ (22 * M ^ 3 * Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * Real.sqrt (Real.sqrt (n : ℝ))) :=
          h2.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ ≤ (22 * M ^ 3 * 2 / Real.sqrt (n : ℝ)) * (4 * Real.sqrt (Real.sqrt (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hsqn_pos.le
          nlinarith [show (0 : ℝ) ≤ M ^ 3 by positivity]
      _ = K / Real.sqrt (Real.sqrt (n : ℝ)) := by
          dsimp [K]
          have hsq : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt hsqn_pos.le
          rw [div_mul_eq_mul_div, div_eq_div_iff hsqn_pos.ne' hqtn_pos.ne']
          linear_combination (22 * M ^ 3 * 8) * hsq
  rw [hexp_eq]
  have hE_half : |E| ≤ 1 / 2 := hE_le.trans hK_half
  calc |Real.exp E - 1| ≤ 2 * |E| := abs_exp_sub_one_le hE_half
    _ ≤ 2 * (K / Real.sqrt (Real.sqrt (n : ℝ))) := by linarith
    _ = 2 * K / Real.sqrt (Real.sqrt (n : ℝ)) := by ring

end Mo190458H4

theorem OMA.solution : OMA.R_mo_190458_R1.H4 :=
  Mo190458H4.central_ratio_bound
