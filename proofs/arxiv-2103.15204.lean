import OMAStatements.S_arxiv_2103_15204

/-!
Proof (Doğa Özden and Claude) of Lemma 5.1 of arXiv:2103.15204 (Karpukhin–Métras).

Write `a = (1+q)²/(2q) ≥ 2`, so `4q/(1+q)² = 2/a`, and `k = coth T = 1 + 2/(e^{2T} − 1) > 1`.
* Monotonicity, as in the paper: the right-hand side `a(k + √(k² − 2/a))` of (5.2) is strictly
  increasing in `a` and non-decreasing in `k`, `coth` is antitone, and `a` is strictly decreasing
  on `(0,1]` and strictly increasing on `[1,∞)`.
* Lower bounds, as in the paper: `T = a(k+s) > ak > a`, and `2ak − T = 2/(k+s) < 2`, so
  `T > 2a − 2 = q + 1/q`.
* Upper bound: `T > a ≥ 2` gives `e^{2T} − 1 > 4a`, hence `k < 1 + 1/(2a)`, which is exactly
  `√(k² − 2/a) < 2 − k`, i.e. `T < 2a = (1+q)²/q`.
* Existence: `T − RHS(T)` is continuous on `[a, 2a]`, `≤ 0` at `a` and `≥ 0` at `2a` (previous
  item), so the intermediate value theorem gives a solution.
-/

namespace OMA.P2103_15204

open Real

lemma coth_eq (T : ℝ) (hT : 0 < T) :
    Real.cosh T / Real.sinh T = 1 + 2 / (Real.exp (2*T) - 1) := by
  have hE : 1 < Real.exp (2*T) := by rw [Real.one_lt_exp_iff]; linarith
  have hs : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  rw [Real.cosh_eq, Real.sinh_eq] at *
  have h2 : Real.exp (2*T) = Real.exp T * Real.exp T := by rw [← Real.exp_add]; ring_nf
  have he : Real.exp (-T) = (Real.exp T)⁻¹ := Real.exp_neg T
  rw [h2, he]
  have hpos : 0 < Real.exp T := Real.exp_pos T
  have h1 : 1 < Real.exp T := by rw [Real.one_lt_exp_iff]; linarith
  have hne : Real.exp T * Real.exp T - 1 ≠ 0 := by nlinarith
  have hne2 : Real.exp T - (Real.exp T)⁻¹ ≠ 0 := by
    have : (Real.exp T)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hne3 : -1 + Real.exp T ^ 2 ≠ 0 := by nlinarith
  field_simp
  have hne4 : Real.exp T ^ 2 - 1 ≠ 0 := by nlinarith
  rw [eq_comm, one_add_div hne4]
  ring

lemma one_lt_coth (T : ℝ) (hT : 0 < T) : 1 < Real.cosh T / Real.sinh T := by
  rw [coth_eq T hT]
  have hE : 1 < Real.exp (2*T) := by rw [Real.one_lt_exp_iff]; linarith
  have : 0 < 2 / (Real.exp (2*T) - 1) := by apply div_pos <;> linarith
  linarith

lemma coth_anti (T₁ T₂ : ℝ) (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    Real.cosh T₂ / Real.sinh T₂ ≤ Real.cosh T₁ / Real.sinh T₁ := by
  rw [coth_eq T₁ h1, coth_eq T₂ (by linarith)]
  have hE : 1 < Real.exp (2*T₁) := by rw [Real.one_lt_exp_iff]; linarith
  have hm : Real.exp (2*T₁) ≤ Real.exp (2*T₂) := Real.exp_le_exp.mpr (by linarith)
  have : 2 / (Real.exp (2*T₂) - 1) ≤ 2 / (Real.exp (2*T₁) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

lemma G_strict (a₁ a₂ k₁ k₂ : ℝ) (ha : 0 < a₁) (ha12 : a₁ < a₂) (hk : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) :
    a₁ * (k₁ + √(k₁^2 - 2/a₁)) < a₂ * (k₂ + √(k₂^2 - 2/a₂)) := by
  have hs : √(k₁^2 - 2/a₁) ≤ √(k₂^2 - 2/a₂) := by
    apply Real.sqrt_le_sqrt
    have : 2/a₂ ≤ 2/a₁ := div_le_div_of_nonneg_left (by norm_num) ha ha12.le
    nlinarith
  have h0 : 0 < k₁ + √(k₁^2 - 2/a₁) := by positivity
  calc a₁ * (k₁ + √(k₁^2 - 2/a₁)) < a₂ * (k₁ + √(k₁^2 - 2/a₁)) :=
        mul_lt_mul_of_pos_right ha12 h0
    _ ≤ a₂ * (k₂ + √(k₂^2 - 2/a₂)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith

lemma c_eq (q : ℝ) (hq : 0 < q) : 4*q/(1+q)^2 = 2 / ((1+q)^2/(2*q)) := by
  field_simp; ring

lemma a_anti (q₁ q₂ : ℝ) (h1 : 0 < q₁) (h12 : q₁ < q₂) (h2 : q₂ ≤ 1) :
    (1+q₂)^2/(2*q₂) < (1+q₁)^2/(2*q₁) := by
  have hq2 : 0 < q₂ := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr (show q₁*q₂ < 1 by nlinarith))]

lemma a_mono (q₁ q₂ : ℝ) (h1 : 1 ≤ q₁) (h12 : q₁ < q₂) :
    (1+q₁)^2/(2*q₁) < (1+q₂)^2/(2*q₂) := by
  have hq1 : 0 < q₁ := by linarith
  have hq2 : 0 < q₂ := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr (show 1 < q₁*q₂ by nlinarith))]

lemma a_ge (q : ℝ) (hq : 0 < q) : 2 ≤ (1+q)^2/(2*q) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (q-1)]

lemma rad_pos (a T : ℝ) (ha : 2 ≤ a) (hT : 0 < T) :
    0 < (Real.cosh T / Real.sinh T)^2 - 2/a := by
  have hk1 := one_lt_coth T hT
  have : 2/a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  nlinarith

/-- for `T > a ≥ 2` the right-hand side of (5.2) is below `2a`. -/
lemma upper (a T : ℝ) (ha2 : 2 ≤ a) (hTa : a < T) :
    a * (Real.cosh T / Real.sinh T + √((Real.cosh T / Real.sinh T)^2 - 2/a)) < 2*a := by
  have hT : 0 < T := by linarith
  have hrad := rad_pos a T ha2 hT
  set k := Real.cosh T / Real.sinh T with hk_def
  have hkup : k < 1 + 1/(2*a) := by
    rw [hk_def, coth_eq T hT]
    have hE := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2*T by linarith)
    have hE1 : 4*a < Real.exp (2*T) - 1 := by nlinarith
    have : 2 / (Real.exp (2*T) - 1) < 1/(2*a) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  have h2k : 0 < 2 - k := by
    have : 1/(2*a) ≤ 1/4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hsk : √(k^2 - 2/a) < 2 - k := by
    rw [Real.sqrt_lt' h2k]
    have : k * (2*a) < 2*a + 1 := by
      have := (lt_div_iff₀ (show (0:ℝ) < 2*a by linarith)).mp (show k - 1 < 1/(2*a) by linarith)
      nlinarith
    have h2a : 2/a = 4 * (1/(2*a)) := by field_simp; ring
    nlinarith
  nlinarith

theorem main_proof : type_of% @OMA.S_arxiv_2103_15204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp_rw [c_eq q hq]
    set a := (1+q)^2/(2*q) with ha_def
    have ha2 : 2 ≤ a := a_ge q hq
    let f : ℝ → ℝ := fun T => T - a * (Real.cosh T / Real.sinh T +
        √((Real.cosh T / Real.sinh T)^2 - 2/a))
    have hcont : ContinuousOn f (Set.Icc a (2*a)) := by
      have hsinh : ∀ T ∈ Set.Icc a (2*a), Real.sinh T ≠ 0 := fun T hT =>
        (Real.sinh_pos_iff.mpr (by linarith [hT.1])).ne'
      have hc : ContinuousOn (fun T => Real.cosh T / Real.sinh T) (Set.Icc a (2*a)) :=
        Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn hsinh
      exact continuousOn_id.sub (continuousOn_const.mul (hc.add
        ((hc.pow 2).sub continuousOn_const).sqrt))
    have hfa : f a ≤ 0 := by
      have hk1 := one_lt_coth a (by linarith)
      have := Real.sqrt_nonneg ((Real.cosh a / Real.sinh a)^2 - 2/a)
      show a - _ ≤ 0
      nlinarith
    have hfb : 0 ≤ f (2*a) := by
      have := upper a (2*a) ha2 (by linarith)
      show 0 ≤ 2*a - _
      linarith
    obtain ⟨T, hT, hfT⟩ := intermediate_value_Icc (by linarith) hcont ⟨hfa, hfb⟩
    refine ⟨T, by linarith [hT.1], ?_⟩
    have : f T = 0 := hfT
    simp only [f] at this
    linarith
  · intro q₁ q₂ T₁ T₂ hq₁ h12 hT₁ hT₂ e₁ e₂
    have hq₂ : 0 < q₂ := by linarith
    rw [c_eq q₁ hq₁] at e₁
    rw [c_eq q₂ hq₂] at e₂
    have ha₁ : 0 < (1+q₁)^2/(2*q₁) := by positivity
    have ha₂ : 0 < (1+q₂)^2/(2*q₂) := by positivity
    refine ⟨fun h2 => ?_, fun h1 => ?_⟩
    · by_contra hlt
      push Not at hlt
      have hk := coth_anti T₁ T₂ hT₁ hlt
      have := G_strict _ _ _ _ ha₂ (a_anti q₁ q₂ hq₁ h12 h2) (one_lt_coth T₂ hT₂).le hk
      linarith
    · by_contra hlt
      push Not at hlt
      have hk := coth_anti T₂ T₁ hT₂ hlt
      have := G_strict _ _ _ _ ha₁ (a_mono q₁ q₂ h1 h12) (one_lt_coth T₁ hT₁).le hk
      linarith
  · intro q T hq hT e
    rw [c_eq q hq] at e
    have ha2 : 2 ≤ (1+q)^2/(2*q) := a_ge q hq
    have hup := upper ((1+q)^2/(2*q)) T ha2
    set a := (1+q)^2/(2*q) with ha_def
    have hrad := rad_pos a T ha2 hT
    set k := Real.cosh T / Real.sinh T with hk_def
    have hk1 : 1 < k := one_lt_coth T hT
    set s := √(k^2 - 2/a) with hs_def
    have hs : 0 < s := Real.sqrt_pos.mpr hrad
    have hs2 : s^2 = k^2 - 2/a := Real.sq_sqrt hrad.le
    have b1 : a < a * k := by nlinarith
    have b2 : a * k < T := by rw [e]; nlinarith
    have hdiff : (2*a*k - T) * (k + s) = 2 := by
      rw [e]
      have : a * (k^2 - s^2) = 2 := by rw [hs2]; field_simp; try ring
      nlinarith
    have b4' : 2*a*k - T < 2 := by
      by_contra hc; push Not at hc
      nlinarith
    have hq' : (1+q)^2/q = 2*a := by rw [ha_def]; field_simp
    have hq'' : q + 1/q = 2*a - 2 := by rw [← hq']; field_simp; ring
    have hTa : a < T := by linarith
    refine ⟨b1, b2, ?_, ?_⟩
    · rw [hq']; have := hup hTa; rw [← e] at this; exact this
    · rw [hq'']; nlinarith

end OMA.P2103_15204

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15204.main := OMA.P2103_15204.main_proof
