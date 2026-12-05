import OMAStatements.S_mo_138866
import Mathlib

lemma mo138866_key (d p q : ℝ) (hd2 : 0 < d ^ 2) (hp1 : p ≤ d ^ 2 / 2)
    (hlag : p ^ 2 + q ^ 2 = d ^ 2 * d ^ 2) (hp0 : 0 < p) (hq2 : q ^ 2 < 3 / 4 * (d ^ 2 * d ^ 2)) :
    False := by
  have : d ^ 2 / 2 < p := by
    by_contra hc
    push Not at hc
    have : p ^ 2 ≤ (d ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hp0.le hc 2
    nlinarith
  linarith

lemma mo138866_low (d a1 b1 a2 b2 : ℝ) (hd : 0 < d) (h1 : a1 ^ 2 + b1 ^ 2 = d ^ 2)
    (h2 : a2 ^ 2 + b2 ^ 2 = d ^ 2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : a1 = 0 → 0 < b1)
    (hb2 : a2 = 0 → 0 < b2) (hp1 : a1 * a2 + b1 * b2 ≤ d ^ 2 / 2)
    (hlag : (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = d ^ 2 * d ^ 2)
    (c1 : b1 ≤ -d / 2) (c2 : b2 ≤ -d / 2) : False := by
  have hd2 : 0 < d ^ 2 := by positivity
  have ha1p : 0 < a1 := by
    rcases eq_or_lt_of_le ha1 with h | h
    · have := hb1 h.symm; linarith
    · exact h
  have ha2p : 0 < a2 := by
    rcases eq_or_lt_of_le ha2 with h | h
    · have := hb2 h.symm; linarith
    · exact h
  have hb1d : -d < b1 := by nlinarith
  have hb2d : -d < b2 := by nlinarith
  have hbb : 0 < b1 * b2 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hpp : 0 < a1 * a2 + b1 * b2 := by nlinarith [mul_pos ha1p ha2p]
  apply mo138866_key d _ (a1 * b2 - a2 * b1) hd2 hp1 hlag hpp
  have hq1 : a1 * b2 - a2 * b1 < a2 * d := by nlinarith [mul_pos ha1p ha2p]
  have hq2 : -(a1 * d) < a1 * b2 - a2 * b1 := by nlinarith [mul_pos ha1p ha2p]
  have ha1s : a1 ^ 2 ≤ 3 / 4 * d ^ 2 := by nlinarith
  have ha2s : a2 ^ 2 ≤ 3 / 4 * d ^ 2 := by nlinarith
  have f1 : (a1 * d) ^ 2 ≤ 3 / 4 * (d ^ 2 * d ^ 2) := by
    calc (a1 * d) ^ 2 = a1 ^ 2 * d ^ 2 := by ring
      _ ≤ 3 / 4 * d ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right ha1s (sq_nonneg d)
      _ = _ := by ring
  have f2 : (a2 * d) ^ 2 ≤ 3 / 4 * (d ^ 2 * d ^ 2) := by
    calc (a2 * d) ^ 2 = a2 ^ 2 * d ^ 2 := by ring
      _ ≤ 3 / 4 * d ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right ha2s (sq_nonneg d)
      _ = _ := by ring
  rcases le_total 0 (a1 * b2 - a2 * b1) with hq0 | hq0
  · have : (a1 * b2 - a2 * b1) ^ 2 < (a2 * d) ^ 2 := pow_lt_pow_left₀ hq1 hq0 (by norm_num)
    linarith
  · have h' : -(a1 * b2 - a2 * b1) < a1 * d := by linarith
    have : (-(a1 * b2 - a2 * b1)) ^ 2 < (a1 * d) ^ 2 :=
      pow_lt_pow_left₀ h' (by linarith) (by norm_num)
    rw [neg_sq] at this
    linarith

lemma mo138866_mid (d a1 b1 a2 b2 : ℝ) (hd : 0 < d) (h1 : a1 ^ 2 + b1 ^ 2 = d ^ 2)
    (h2 : a2 ^ 2 + b2 ^ 2 = d ^ 2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hp1 : a1 * a2 + b1 * b2 ≤ d ^ 2 / 2)
    (c1 : -d / 2 < b1) (c1' : b1 ≤ d / 2) (c2 : -d / 2 < b2) (c2' : b2 ≤ d / 2) : False := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hb1s : b1 ^ 2 ≤ d ^ 2 / 4 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d / 2 - b1) (by linarith : (0:ℝ) ≤ b1 + d / 2)]
  have hb2s : b2 ^ 2 ≤ d ^ 2 / 4 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d / 2 - b2) (by linarith : (0:ℝ) ≤ b2 + d / 2)]
  have ha1s : 3 / 4 * d ^ 2 ≤ a1 ^ 2 := by linarith
  have ha2s : 3 / 4 * d ^ 2 ≤ a2 ^ 2 := by linarith
  have hprod : 3 / 4 * d ^ 2 ≤ a1 * a2 := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ a1 * a2 := mul_nonneg ha1 ha2
    have e1 : (a1 * a2) ^ 2 < (3 / 4 * d ^ 2) ^ 2 := pow_lt_pow_left₀ hc h0 (by norm_num)
    have e2 : (3 / 4 * d ^ 2) * (3 / 4 * d ^ 2) ≤ a1 ^ 2 * a2 ^ 2 :=
      mul_le_mul ha1s ha2s (by positivity) (by positivity)
    have e3 : (a1 * a2) ^ 2 = a1 ^ 2 * a2 ^ 2 := by ring
    have e4 : (3 / 4 * d ^ 2) ^ 2 = (3 / 4 * d ^ 2) * (3 / 4 * d ^ 2) := by ring
    linarith
  have hbb : -(d ^ 2 / 4) < b1 * b2 := by
    rcases le_total 0 b1 with hb1' | hb1' <;> rcases le_total 0 b2 with hb2' | hb2'
    · linarith [mul_nonneg hb1' hb2']
    · have e : b1 * b2 + d ^ 2 / 4 = (b2 + d / 2) * b1 + d / 2 * (d / 2 - b1) := by ring
      have t1 : 0 ≤ (b2 + d / 2) * b1 := mul_nonneg (by linarith) hb1'
      rcases eq_or_lt_of_le c1' with h | h
      · have t2 : 0 < (b2 + d / 2) * b1 := mul_pos (by linarith) (by linarith)
        have t3 : 0 ≤ d / 2 * (d / 2 - b1) := mul_nonneg (by linarith) (by linarith)
        linarith
      · have t2 : 0 < d / 2 * (d / 2 - b1) := mul_pos (by linarith) (by linarith)
        linarith
    · have e : b1 * b2 + d ^ 2 / 4 = (b1 + d / 2) * b2 + d / 2 * (d / 2 - b2) := by ring
      have t1 : 0 ≤ (b1 + d / 2) * b2 := mul_nonneg (by linarith) hb2'
      rcases eq_or_lt_of_le c2' with h | h
      · have t2 : 0 < (b1 + d / 2) * b2 := mul_pos (by linarith) (by linarith)
        have t3 : 0 ≤ d / 2 * (d / 2 - b2) := mul_nonneg (by linarith) (by linarith)
        linarith
      · have t2 : 0 < d / 2 * (d / 2 - b2) := mul_pos (by linarith) (by linarith)
        linarith
    · linarith [mul_nonneg_of_nonpos_of_nonpos hb1' hb2']
  linarith

lemma mo138866_up (d a1 b1 a2 b2 : ℝ) (hd : 0 < d) (h1 : a1 ^ 2 + b1 ^ 2 = d ^ 2)
    (h2 : a2 ^ 2 + b2 ^ 2 = d ^ 2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hp1 : a1 * a2 + b1 * b2 ≤ d ^ 2 / 2)
    (hlag : (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = d ^ 2 * d ^ 2)
    (c1 : d / 2 < b1) (c2 : d / 2 < b2) : False := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hbb : 0 < b1 * b2 := mul_pos (by linarith) (by linarith)
  have hpp : 0 < a1 * a2 + b1 * b2 := by nlinarith [mul_nonneg ha1 ha2]
  apply mo138866_key d _ (a1 * b2 - a2 * b1) hd2 hp1 hlag hpp
  have hb1s : d ^ 2 / 4 < b1 ^ 2 := by nlinarith
  have hb2s : d ^ 2 / 4 < b2 ^ 2 := by nlinarith
  have ha1s : a1 ^ 2 < 3 / 4 * d ^ 2 := by linarith
  have ha2s : a2 ^ 2 < 3 / 4 * d ^ 2 := by linarith
  have hb1d : b1 ≤ d := by nlinarith
  have hb2d : b2 ≤ d := by nlinarith
  have hq1 : a1 * b2 - a2 * b1 ≤ a1 * d := by nlinarith [mul_nonneg ha2 (by linarith : (0:ℝ) ≤ b1)]
  have hq2 : -(a2 * d) ≤ a1 * b2 - a2 * b1 := by nlinarith [mul_nonneg ha1 (by linarith : (0:ℝ) ≤ b2)]
  have f1 : (a1 * d) ^ 2 < 3 / 4 * (d ^ 2 * d ^ 2) := by
    calc (a1 * d) ^ 2 = a1 ^ 2 * d ^ 2 := by ring
      _ < 3 / 4 * d ^ 2 * d ^ 2 := mul_lt_mul_of_pos_right ha1s hd2
      _ = _ := by ring
  have f2 : (a2 * d) ^ 2 < 3 / 4 * (d ^ 2 * d ^ 2) := by
    calc (a2 * d) ^ 2 = a2 ^ 2 * d ^ 2 := by ring
      _ < 3 / 4 * d ^ 2 * d ^ 2 := mul_lt_mul_of_pos_right ha2s hd2
      _ = _ := by ring
  rcases le_total 0 (a1 * b2 - a2 * b1) with hq0 | hq0
  · have : (a1 * b2 - a2 * b1) ^ 2 ≤ (a1 * d) ^ 2 := pow_le_pow_left₀ hq0 hq1 2
    linarith
  · have h' : -(a1 * b2 - a2 * b1) ≤ a2 * d := by linarith
    have : (-(a1 * b2 - a2 * b1)) ^ 2 ≤ (a2 * d) ^ 2 := pow_le_pow_left₀ (by linarith) h' 2
    rw [neg_sq] at this
    linarith

lemma mo138866_geom (d a1 b1 a2 b2 : ℝ) (hd : 0 < d) (h1 : a1 ^ 2 + b1 ^ 2 = d ^ 2)
    (h2 : a2 ^ 2 + b2 ^ 2 = d ^ 2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : a1 = 0 → 0 < b1)
    (hb2 : a2 = 0 → 0 < b2) (hsep : d ^ 2 ≤ (a1 - a2) ^ 2 + (b1 - b2) ^ 2)
    (hcls : (b1 ≤ -d / 2 ∧ b2 ≤ -d / 2) ∨ (-d / 2 < b1 ∧ b1 ≤ d / 2 ∧ -d / 2 < b2 ∧ b2 ≤ d / 2) ∨
      (d / 2 < b1 ∧ d / 2 < b2)) : False := by
  have hp1 : a1 * a2 + b1 * b2 ≤ d ^ 2 / 2 := by nlinarith
  have hlag : (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = d ^ 2 * d ^ 2 := by
    have : (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 =
      (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) := by ring
    rw [this, h1, h2]
  rcases hcls with ⟨c1, c2⟩ | ⟨c1, c1', c2, c2'⟩ | ⟨c1, c2⟩
  · exact mo138866_low d a1 b1 a2 b2 hd h1 h2 ha1 ha2 hb1 hb2 hp1 hlag c1 c2
  · exact mo138866_mid d a1 b1 a2 b2 hd h1 h2 ha1 ha2 hp1 c1 c1' c2 c2'
  · exact mo138866_up d a1 b1 a2 b2 hd h1 h2 ha1 ha2 hp1 hlag c1 c2

/-- the class of a neighbour direction -/
noncomputable def mo138866_cls (d : ℝ) (v : ℂ) : Fin 3 :=
  if v.im ≤ -d / 2 then 0 else if v.im ≤ d / 2 then 1 else 2

lemma mo138866_nbrs (S : Finset ℂ) (d : ℝ) (hd : 0 < d)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) (x : ℂ) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, x.re < y.re ∨ (x.re = y.re ∧ x.im ≤ y.im)) :
    ((S.erase x).filter (fun y => dist x y ≤ d)).card ≤ 3 := by
  classical
  set N := (S.erase x).filter (fun y => dist x y ≤ d)
  have hinj : Set.InjOn (fun y => mo138866_cls d (y - x)) N := by
    intro y hy z hz hyz
    simp only [N, Finset.coe_filter, Finset.mem_erase, Set.mem_ofPred_eq] at hy hz
    obtain ⟨⟨hyx, hyS⟩, hyd⟩ := hy
    obtain ⟨⟨hzx, hzS⟩, hzd⟩ := hz
    by_contra hne
    have hdy : dist x y = d := le_antisymm hyd (hS x hx y hyS (Ne.symm hyx))
    have hdz : dist x z = d := le_antisymm hzd (hS x hx z hzS (Ne.symm hzx))
    have hyz' := hS y hyS z hzS hne
    have e1 : (y - x).re ^ 2 + (y - x).im ^ 2 = d ^ 2 := by
      rw [← hdy, dist_comm, Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have e2 : (z - x).re ^ 2 + (z - x).im ^ 2 = d ^ 2 := by
      rw [← hdz, dist_comm, Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have e3 : d ^ 2 ≤ ((y - x).re - (z - x).re) ^ 2 + ((y - x).im - (z - x).im) ^ 2 := by
      have : d ^ 2 ≤ dist y z ^ 2 := pow_le_pow_left₀ hd.le hyz' 2
      rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
      simp only [Complex.sub_re, Complex.sub_im] at this ⊢
      nlinarith
    have hy0 : 0 ≤ (y - x).re := by
      rw [Complex.sub_re]
      rcases hmin y hyS with h | ⟨h, -⟩ <;> linarith
    have hz0 : 0 ≤ (z - x).re := by
      rw [Complex.sub_re]
      rcases hmin z hzS with h | ⟨h, -⟩ <;> linarith
    have hy1 : (y - x).re = 0 → 0 < (y - x).im := by
      intro h0
      simp only [Complex.sub_re, Complex.sub_im] at h0 ⊢
      rcases hmin y hyS with h | h
      · linarith
      · rcases eq_or_lt_of_le h.2 with h' | h'
        · exact absurd (Complex.ext (by linarith) h') (Ne.symm hyx)
        · linarith
    have hz1 : (z - x).re = 0 → 0 < (z - x).im := by
      intro h0
      simp only [Complex.sub_re, Complex.sub_im] at h0 ⊢
      rcases hmin z hzS with h | h
      · linarith
      · rcases eq_or_lt_of_le h.2 with h' | h'
        · exact absurd (Complex.ext (by linarith) h') (Ne.symm hzx)
        · linarith
    apply mo138866_geom d _ _ _ _ hd e1 e2 hy0 hz0 hy1 hz1 e3
    simp only [mo138866_cls] at hyz
    split_ifs at hyz with h1 h2 h3 h4 h5 h6 <;> first
      | (left; exact ⟨by linarith, by linarith⟩)
      | (right; left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
      | (right; right; exact ⟨by linarith, by linarith⟩)
      | exact absurd hyz (by decide)
  have := Finset.card_le_card_of_injOn _ (fun y _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_138866.main := by
  classical
  intro S d hd
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨fun _ => 0, by simp [hE]⟩
  obtain ⟨x, hx, hxmin⟩ := S.exists_min_image (fun z : ℂ => toLex (z.re, z.im)) hne
  have hmin : ∀ y ∈ S, x.re < y.re ∨ (x.re = y.re ∧ x.im ≤ y.im) := by
    intro y hy
    have := hxmin y hy
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases this with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨c', hc'⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
    (fun a ha b hb hab => hS a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
  set N := (S.erase x).filter (fun y => dist x y ≤ d)
  have hN : N.card ≤ 3 := mo138866_nbrs S d hd hS x hx hmin
  have hcard : (N.image c').card < (Finset.univ : Finset (Fin 4)).card := by
    have := Finset.card_image_le (s := N) (f := c')
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨Function.update c' x k, ?_⟩
  have key : ∀ z ∈ S, z ≠ x → Function.update c' x k z = k → d < dist x z := by
    intro z hz hzx hck
    rw [Function.update_of_ne hzx] at hck
    by_contra hle
    push Not at hle
    apply hk
    rw [← hck]
    exact Finset.mem_image_of_mem c' (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hzx, hz⟩, hle⟩)
  intro y hy z hz hyz hc
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self] at hc
    exact key z hz (Ne.symm hyz) hc.symm
  by_cases hzx : z = x
  · subst hzx
    rw [Function.update_self] at hc
    rw [dist_comm]
    exact key y hy hyx hc
  rw [Function.update_of_ne hyx, Function.update_of_ne hzx] at hc
  exact hc' y (Finset.mem_erase.2 ⟨hyx, hy⟩) z (Finset.mem_erase.2 ⟨hzx, hz⟩) hyz hc
