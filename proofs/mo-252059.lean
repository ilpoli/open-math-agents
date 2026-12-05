import OMAStatements.S_mo_252059

-- ℚ ⊆ X: for q = a/b take φ = π/(|a|+1) and θ = qφ; both e^{iθ}, e^{iφ} are roots of unity.
-- X ≠ ℚ: θ = arccos(3/5) gives e^{iθ} = (3+4i)/5, algebraic but not a root of unity
-- (it is not an algebraic integer, since z + z⁻¹ = 6/5), so θ/(π/2) is irrational.
-- X ≠ ℝ: X is the image of pairs of algebraic numbers under (z, w) ↦ arg z / arg w, so it
-- is countable.

namespace OMA.P_mo_252059

open Real

lemma alg_of_pow {z : ℂ} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) : IsAlgebraic ℚ z := by
  refine IsAlgebraic.of_pow hN ?_
  rw [h]
  exact isAlgebraic_one

lemma rat_pow (c : ℝ) (n : ℕ) (m : ℤ) (hc : c * n = 2 * π * m) :
    Complex.exp (((c : ℝ) : ℂ) * Complex.I) ^ n = 1 := by
  rw [← Complex.exp_nat_mul]
  have : (n : ℂ) * (((c : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (2 * π * Complex.I) := by
    have e : ((c * n : ℝ) : ℂ) = ((2 * π * m : ℝ) : ℂ) := by rw [hc]
    push_cast at e
    linear_combination Complex.I * e
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma arg_eq {θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π) : Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I hθ

/-- `z = (3 + 4i)/5` is not a root of unity. -/
lemma not_root (N : ℕ) (hN : 0 < N) :
    ((3 / 5 : ℂ) + 4 / 5 * Complex.I) ^ N ≠ 1 := by
  intro h
  set z : ℂ := (3 / 5 : ℂ) + 4 / 5 * Complex.I with hz
  have hz1 : IsIntegral ℤ z := by
    refine IsIntegral.of_pow hN ?_
    rw [h]; exact isIntegral_one
  have hinv : z * ((3 / 5 : ℂ) - 4 / 5 * Complex.I) = 1 := by
    rw [hz]; ring_nf; rw [Complex.I_sq]; ring
  have hw : (3 / 5 : ℂ) - 4 / 5 * Complex.I = z ^ (N - 1) := by
    have : z ^ (N - 1) * z = 1 := by rw [← pow_succ, Nat.sub_add_cancel hN, h]
    calc (3 / 5 : ℂ) - 4 / 5 * Complex.I
        = (z ^ (N - 1) * z) * ((3 / 5 : ℂ) - 4 / 5 * Complex.I) := by rw [this, one_mul]
      _ = z ^ (N - 1) := by rw [mul_assoc, hinv, mul_one]
  have hsum : IsIntegral ℤ (z + ((3 / 5 : ℂ) - 4 / 5 * Complex.I)) := by
    rw [hw]; exact hz1.add (hz1.pow _)
  have h65 : z + ((3 / 5 : ℂ) - 4 / 5 * Complex.I) = algebraMap ℚ ℂ (6 / 5) := by
    rw [hz, show (6 / 5 : ℚ) = 6 * 5⁻¹ by norm_num, map_mul, map_inv₀, map_ofNat, map_ofNat]
    ring
  rw [h65] at hsum
  have hq : IsIntegral ℤ (6 / 5 : ℚ) := by
    have := (isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ)
      (algebraMap ℚ ℂ).injective (x := (6 / 5 : ℚ))).1
    exact this hsum
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  have : (5 * y : ℚ) = 6 := by
    simp only [algebraMap_int_eq, eq_intCast] at hy
    rw [hy]; norm_num
  have : 5 * y = 6 := by exact_mod_cast this
  omega

lemma z_alg : IsAlgebraic ℚ ((3 / 5 : ℂ) + 4 / 5 * Complex.I) := by
  rw [isAlgebraic_iff_isIntegral]
  have hI : IsIntegral ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
    · simp
  have h3 : IsIntegral ℚ (3 / 5 : ℂ) := by
    have := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 3 / 5)
    simpa using this
  have h4 : IsIntegral ℚ (4 / 5 : ℂ) := by
    have := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 4 / 5)
    simpa using this
  exact h3.add (h4.mul hI)

end OMA.P_mo_252059

open OMA.P_mo_252059 Real in
theorem OMA.solution : type_of% @OMA.S_mo_252059.main := by
  intro X hX
  subst hX
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {r : ℝ | ∃ θ φ : ℝ,
      IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧
      IsAlgebraic ℚ (Complex.exp (φ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π ∧
      φ ∈ Set.Ioc (-π) π ∧ φ ≠ 0 ∧ r = θ / φ} := by
    rintro _ ⟨q, rfl⟩
    set M : ℕ := q.num.natAbs + 1 with hMdef
    have hM : (0 : ℝ) < M := by positivity
    have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; push_cast; linarith [abs_nonneg (q.num : ℝ)]
    have hqd : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have hqM : |(q : ℝ)| < M := by
      have h1 : |(q : ℝ)| * q.den = |(q.num : ℝ)| := by
        rw [← hqd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
      have h2 : (M : ℝ) = |(q.num : ℝ)| + 1 := by
        simp [hMdef, Nat.cast_natAbs]
      nlinarith [abs_nonneg (q : ℝ)]
    have hθ : |(q : ℝ) * π / M| < π := by
      rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hM, div_lt_iff₀ hM]
      nlinarith [pi_pos]
    refine ⟨(q : ℝ) * π / M, π / M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine alg_of_pow (N := 2 * M * q.den) (by positivity) ?_
      exact rat_pow _ _ q.num (by push_cast; field_simp; exact hqd)
    · refine alg_of_pow (N := 2 * M) (by positivity) ?_
      exact rat_pow _ _ 1 (by push_cast; field_simp)
    · exact ⟨(abs_lt.1 hθ).1, (abs_lt.1 hθ).2.le⟩
    · exact ⟨by linarith [div_pos pi_pos hM, pi_pos], div_le_self pi_pos.le hM1⟩
    · exact (div_pos pi_pos hM).ne'
    · field_simp
  rw [Set.ssubset_def, Set.ssubset_def]
  refine ⟨⟨hsub, fun h => ?_⟩, ⟨Set.subset_univ _, fun h => ?_⟩⟩
  · have hc : Real.cos (Real.arccos (3 / 5)) = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
      rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hexp : Complex.exp ((Real.arccos (3 / 5) : ℝ) * Complex.I) =
        (3 / 5 : ℂ) + 4 / 5 * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
      push_cast; ring
    have hmem : Real.arccos (3 / 5) / (π / 2) ∈ {r : ℝ | ∃ θ φ : ℝ,
        IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧
        IsAlgebraic ℚ (Complex.exp (φ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π ∧
        φ ∈ Set.Ioc (-π) π ∧ φ ≠ 0 ∧ r = θ / φ} := by
      refine ⟨Real.arccos (3 / 5), π / 2, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [hexp]; exact z_alg
      · refine alg_of_pow (N := 4) (by norm_num) ?_
        exact rat_pow _ _ 1 (by push_cast; ring)
      · exact ⟨by linarith [Real.arccos_nonneg (3 / 5), pi_pos], Real.arccos_le_pi _⟩
      · exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      · exact (div_pos pi_pos two_pos).ne'
    obtain ⟨q, hq⟩ := h hmem
    have hθq : Real.arccos (3 / 5) = q * π / 2 := by
      have := hq.symm
      field_simp at this
      linarith
    have hqd : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have hpow := rat_pow (Real.arccos (3 / 5)) (4 * q.den) q.num (by
      rw [hθq]; push_cast; rw [← hqd]; ring)
    rw [hexp] at hpow
    exact not_root _ (by positivity) hpow
  · have hcount : ({r : ℝ | ∃ θ φ : ℝ,
        IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧
        IsAlgebraic ℚ (Complex.exp (φ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π ∧
        φ ∈ Set.Ioc (-π) π ∧ φ ≠ 0 ∧ r = θ / φ}).Countable := by
      refine (((Algebraic.countable ℚ ℂ).prod (Algebraic.countable ℚ ℂ)).image
        (fun p : ℂ × ℂ => Complex.arg p.1 / Complex.arg p.2)).mono ?_
      rintro _ ⟨θ, φ, h1, h2, h3, h4, -, rfl⟩
      exact ⟨(Complex.exp (θ * Complex.I), Complex.exp (φ * Complex.I)), ⟨h1, h2⟩,
        by simp only [arg_eq h3, arg_eq h4]⟩
    exact Cardinal.not_countable_real (hcount.mono h)
