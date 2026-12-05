import OMAStatements.S_arxiv_1912_10971
import Mathlib

namespace OMA.P_arxiv_1912_10971

open OMA.S_arxiv_1912_10971

private theorem abs_weighted_le {a b x y X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) : |a * x + b * y| ≤ a * X + b * Y := by
  calc
    _ ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private theorem abs_advance_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ 1 - r)
    {v w : Trace n} (hvw : ∀ p, |v p| ≤ w p) (p : Fin (n + 2) × Bool) :
    |advance r v p| ≤ advance r w p := by
  rcases p with ⟨i, side⟩
  by_cases hfirst : i.val = 0
  · cases side
    · simp [advance, hfirst]
    · simpa [advance, hfirst, abs_mul, abs_of_nonneg hs] using
        mul_le_mul_of_nonneg_left (hvw (⟨1, by omega⟩, false)) hs
  · by_cases hnext : i.val + 1 < n + 2
    · cases side
      · simpa [advance, hfirst, hnext] using
          abs_weighted_le hs hr (hvw (previous i, true)) (hvw (⟨i.val + 1, hnext⟩, false))
      · simpa [advance, hfirst, hnext] using
          abs_weighted_le hr hs (hvw (previous i, true)) (hvw (⟨i.val + 1, hnext⟩, false))
    · cases side
      · simpa [advance, hfirst, hnext, abs_mul, abs_of_nonneg hs] using
          mul_le_mul_of_nonneg_left (hvw (previous i, true)) hs
      · simp [advance, hfirst, hnext]

private theorem edge_bounds {r x : ℝ} (hr : 0 < r) (hs : 0 < 1 - r)
    (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ (1 - r) * x ∧ (1 - r) * x ≤ 1 ∧ ((1 - r) * x = 1 ↔ False) := by
  have hlt : (1 - r) * x < 1 :=
    (mul_le_of_le_one_right hs.le hx.2).trans_lt (by linarith)
  exact ⟨mul_nonneg hs.le hx.1, hlt.le, iff_of_false hlt.ne id⟩

private theorem interior_bounds {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ a * x + b * y ∧ a * x + b * y ≤ 1 ∧ (a * x + b * y = 1 ↔ x = 1 ∧ y = 1) := by
  have hx' : a * x ≤ a := mul_le_of_le_one_right ha.le hx.2
  have hy' : b * y ≤ b := mul_le_of_le_one_right hb.le hy.2
  refine ⟨add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1), by linarith, ?_⟩
  constructor
  · intro h
    have hax : a * x = a * 1 := by linarith
    have hby : b * y = b * 1 := by linarith
    exact ⟨mul_left_cancel₀ ha.ne' hax, mul_left_cancel₀ hb.ne' hby⟩
  · rintro ⟨rfl, rfl⟩
    simpa using hab

-- Exactly the coordinates at least k blocks from both ends are still one.
private theorem profile {n : ℕ} (r : ℝ) (hr : 0 < r) (hr' : r < 1) (k : ℕ)
    (p : Fin (n + 2) × Bool) :
    0 ≤ power r (ones n) k p ∧ power r (ones n) k p ≤ 1 ∧
      (power r (ones n) k p = 1 ↔ k ≤ p.1.val ∧ p.1.val + k < n + 2) := by
  have hs : 0 < 1 - r := sub_pos.mpr hr'
  induction k generalizing p with
  | zero => simp [power, ones, p.1.isLt]
  | succ k ih =>
    rcases p with ⟨i, side⟩
    rw [power]
    let v := power r (ones n) k
    change 0 ≤ advance r v (i, side) ∧ advance r v (i, side) ≤ 1 ∧
      (advance r v (i, side) = 1 ↔ k + 1 ≤ i.val ∧ i.val + (k + 1) < n + 2)
    by_cases hfirst : i.val = 0
    · have hplace : ¬ (k + 1 ≤ i.val ∧ i.val + (k + 1) < n + 2) := by omega
      cases side
      · simp [advance, hfirst]
      · have h := ih (⟨1, by omega⟩, false)
        simpa [advance, hfirst, hplace, v] using edge_bounds hr hs ⟨h.1, h.2.1⟩
    · by_cases hnext : i.val + 1 < n + 2
      · let l := (previous i, true)
        let q : Fin (n + 2) × Bool := (⟨i.val + 1, hnext⟩, false)
        have hl := ih l
        have hq := ih q
        have hplace : (v l = 1 ∧ v q = 1) ↔
            k + 1 ≤ i.val ∧ i.val + (k + 1) < n + 2 := by
          change (power r (ones n) k l = 1 ∧ power r (ones n) k q = 1) ↔ _
          rw [hl.2.2, hq.2.2]
          simp only [l, q, previous, Prod.fst]
          omega
        have boundsL : 0 ≤ v l ∧ v l ≤ 1 := ⟨hl.1, hl.2.1⟩
        have boundsR : 0 ≤ v q ∧ v q ≤ 1 := ⟨hq.1, hq.2.1⟩
        cases side
        · have h := interior_bounds hs hr (by ring) boundsL boundsR
          simpa [advance, hfirst, hnext, l, q] using
            And.intro h.1 (And.intro h.2.1 (h.2.2.trans hplace))
        · have h := interior_bounds hr hs (by ring) boundsL boundsR
          simpa [advance, hfirst, hnext, l, q] using
            And.intro h.1 (And.intro h.2.1 (h.2.2.trans hplace))
      · have hplace : ¬ (k + 1 ≤ i.val ∧ i.val + (k + 1) < n + 2) := by omega
        simp only [hplace]
        cases side
        · have h := ih (previous i, true)
          simpa [advance, hfirst, hnext, v] using edge_bounds hr hs ⟨h.1, h.2.1⟩
        · simp [advance, hfirst, hnext]

private theorem abs_power_le {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ 1 - r)
    (v : Trace n) (hv : ‖v‖ ≤ 1) (k : ℕ) (p : Fin (n + 2) × Bool) :
    |power r v k p| ≤ power r (ones n) k p := by
  induction k generalizing p with
  | zero => simpa [power, ones, Real.norm_eq_abs] using (norm_le_pi_norm v p).trans hv
  | succ k ih => exact abs_advance_le hr hs ih p

end OMA.P_arxiv_1912_10971

open OMA.S_arxiv_1912_10971 OMA.P_arxiv_1912_10971 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10971.main := by
  intro n r hr hr' k
  dsimp only
  have shape := profile (n := n) r hr hr' k
  have hnorm : ‖power r (ones n) k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro p
    simpa only [Real.norm_eq_abs, abs_of_nonneg (shape p).1] using (shape p).2.1
  have hones : ‖ones n‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro p
    norm_num [ones]
  refine ⟨⟨?_, ?_⟩, hnorm, ?_⟩
  · exact ⟨ones n, hones, rfl⟩
  · rintro a ⟨v, hv, rfl⟩
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro p
    rw [Real.norm_eq_abs]
    calc
      _ ≤ power r (ones n) k p := abs_power_le r hr.le (sub_nonneg.mpr hr'.le) v hv k p
      _ ≤ ‖power r (ones n) k‖ := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (shape p).1] using
          norm_le_pi_norm (power r (ones n) k) p
  · rw [pi_norm_lt_iff zero_lt_one]
    constructor
    · intro h
      by_contra! hk
      have hk' : k < n + 2 := by omega
      let p : Fin (n + 2) × Bool := (⟨k, hk'⟩, false)
      have he := (shape p).2.2.mpr (by dsimp [p]; omega)
      simpa [he] using h p
    · intro hk p
      have hne : power r (ones n) k p ≠ 1 := by
        intro h
        obtain ⟨hl, hu⟩ := (shape p).2.2.mp h
        omega
      rw [Real.norm_eq_abs, abs_of_nonneg (shape p).1]
      exact lt_of_le_of_ne (shape p).2.1 hne
