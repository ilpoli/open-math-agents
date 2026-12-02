import OMAStatements.S_mo_242404

open OMA.S_mo_242404

namespace OMA.MahlerMeasure

/-- Reduce the columns by first clearing the lower left entry with Bézout's identity,
then reducing the upper right entry modulo the upper left entry. -/
private theorem bounded_columns (D : Mat) (hD : D.det ≠ 0) :
    ∃ V : Unimod, ∀ j : Fin 2, |(D * (V : Mat)) 0 j| + |(D * (V : Mat)) 1 j| ≤ |D.det| := by
  have hgcd : 0 < Int.gcd (D 1 0) (D 1 1) := by
    by_contra! h
    have hg : Int.gcd (D 1 0) (D 1 1) = 0 := by omega
    have hx := Int.gcd_dvd_left (D 1 0) (D 1 1)
    have hy := Int.gcd_dvd_right (D 1 0) (D 1 1)
    rw [hg] at hx hy
    simp at hx hy
    exact hD (by simp [Matrix.det_fin_two, hx, hy])
  obtain ⟨g, x, y, hg, hxy, hx, hy⟩ := Int.exists_gcd_one' hgcd
  have hbez : x * Int.gcdA x y + y * Int.gcdB x y = 1 := by
    simpa [hxy] using (Int.gcd_eq_gcd_ab x y).symm
  let P : Mat := !![y, Int.gcdA x y; -x, Int.gcdB x y]
  have hP : P.det = 1 := by
    simp [P, Matrix.det_fin_two]
    linear_combination hbez
  let H : Mat := D * P
  have hHdet : H.det = D.det := by simp [H, Matrix.det_mul, hP]
  have hH10 : H 1 0 = 0 := by
    simp [H, P, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    ring
  have hH11 : H 1 1 = g := by
    simp [H, P, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    linear_combination (g : ℤ) * hbez
  let a := H 0 0
  let b := H 0 1
  have hDdet : D.det = a * (g : ℤ) := by
    rw [← hHdet]
    simp [Matrix.det_fin_two, a, hH10, hH11]
  have ha : a ≠ 0 := by
    intro h
    apply hD
    simp [hDdet, h]
  let Q : Mat := !![1, -(b / a); 0, 1]
  have hQ : Q.det = 1 := by simp [Q, Matrix.det_fin_two]
  have hPQ : IsUnit (P * Q) := by
    apply (Matrix.isUnit_iff_isUnit_det (P * Q)).2
    simp [Matrix.det_mul, hP, hQ]
  obtain ⟨V, hV⟩ := hPQ
  refine ⟨V, ?_⟩
  have hprod : D * (V : Mat) = H * Q := by rw [hV, ← mul_assoc]
  have hdetAbs : |D.det| = |a| * (g : ℤ) := by
    rw [hDdet, abs_mul, abs_of_nonneg (show 0 ≤ (g : ℤ) by positivity)]
  have ha₁ : 1 ≤ |a| := by
    have := abs_pos.mpr ha
    omega
  have hg₁ : 1 ≤ (g : ℤ) := by exact_mod_cast hg
  have hrem₀ : 0 ≤ b % a := Int.emod_nonneg _ ha
  have hrem : b % a < |a| := Int.emod_lt_abs _ ha
  have hsum : b % a + (g : ℤ) ≤ |a| * (g : ℤ) := by
    have hmul := mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hg₁)
    nlinarith
  intro j
  fin_cases j
  · rw [hprod, hdetAbs]
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hH10, ← show a = H 0 0 from rfl]
    exact le_mul_of_one_le_right (abs_nonneg _) hg₁
  · have htop : (H * Q) 0 1 = b % a := by
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, ← show a = H 0 0 from rfl,
        ← show b = H 0 1 from rfl]
      linear_combination -(Int.emod_add_mul_ediv b a)
    have hbottom : (H * Q) 1 1 = (g : ℤ) := by
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11]
    simpa [hprod, htop, hbottom, hdetAbs, abs_of_nonneg hrem₀,
      abs_of_nonneg (show 0 ≤ (g : ℤ) by positivity)] using hsum

private def coefficient (z : ℂ) (C : Mat) (j : Fin 2) : ℂ :=
  (C 0 j : ℂ) - z * (C 1 j : ℂ)

private theorem coefficient_mul (z : ℂ) (C H : Mat) (j : Fin 2) :
    coefficient z (C * H) j =
      coefficient z C 0 * (H 0 j : ℂ) + coefficient z C 1 * (H 1 j : ℂ) := by
  simp [coefficient, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem factor_bound (z : ℂ) (C H : Mat) {N : ℝ}
    (hH : ∀ j : Fin 2, (|H 0 j| : ℝ) + (|H 1 j| : ℝ) ≤ N) :
    max ‖coefficient z (C * H) 0‖ ‖coefficient z (C * H) 1‖ ≤
      N * max ‖coefficient z C 0‖ ‖coefficient z C 1‖ := by
  let m := max ‖coefficient z C 0‖ ‖coefficient z C 1‖
  have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hcol (j : Fin 2) : ‖coefficient z (C * H) j‖ ≤ N * m := by
    rw [coefficient_mul]
    calc
      _ ≤ ‖coefficient z C 0 * (H 0 j : ℂ)‖ +
          ‖coefficient z C 1 * (H 1 j : ℂ)‖ := norm_add_le _ _
      _ = ‖coefficient z C 0‖ * (|H 0 j| : ℝ) +
          ‖coefficient z C 1‖ * (|H 1 j| : ℝ) := by
        simp [Complex.norm_intCast]
      _ ≤ m * (|H 0 j| : ℝ) + m * (|H 1 j| : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = ((|H 0 j| : ℝ) + (|H 1 j| : ℝ)) * m := by ring
      _ ≤ N * m := mul_le_mul_of_nonneg_right (hH j) hm
  exact max_le (hcol 0) (hcol 1)

private theorem measure_bound {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (C H : Mat)
    {N : ℝ} (hH : ∀ j : Fin 2, (|H 0 j| : ℝ) + (|H 1 j| : ℝ) ≤ N) :
    measure a z (C * H) ≤ N ^ d * measure a z C := by
  let m (M : Mat) (i : Fin d) :=
    max ‖coefficient (z i) M 0‖ ‖coefficient (z i) M 1‖
  change ‖a‖ * (∏ i, m (C * H) i) ≤ N ^ d * (‖a‖ * ∏ i, m C i)
  have hprod : (∏ i, m (C * H) i) ≤ ∏ i, N * m C i :=
    Finset.prod_le_prod (fun i _ ↦ (norm_nonneg _).trans (le_max_left _ _))
      (fun i _ ↦ factor_bound (z i) C H hH)
  rw [Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc
    _ ≤ ‖a‖ * (N ^ d * ∏ i, m C i) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := by ring

end OMA.MahlerMeasure

open OMA.MahlerMeasure

theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d _ a _ z _ B hB
  have hBne : B.det ≠ 0 := by
    intro h
    simp [h] at hB
  have hN : 0 < ((|B.det| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr hBne
  have hpow : 0 < ((|B.det| : ℤ) : ℝ) ^ d := pow_pos hN d
  rw [mul_comm]
  apply (div_le_iff₀ hpow).1
  unfold reduced
  refine le_ciInf fun U ↦ (div_le_iff₀ hpow).2 ?_
  have hbound : BddBelow (Set.range fun V : Unimod ↦ S_mo_242404.measure a z (B * (V : Mat))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V, rfl⟩
    unfold S_mo_242404.measure
    positivity
  let D : Mat := ((U⁻¹ : Unimod) : Mat) * B
  have hDabs : |D.det| = |B.det| := by
    rw [show |D.det| = |(((U⁻¹ : Unimod) : Mat)).det * B.det| by simp [D, Matrix.det_mul]]
    rw [abs_mul, Int.isUnit_iff_abs_eq.mp (Matrix.isUnits_det_units U⁻¹), one_mul]
  have hD : D.det ≠ 0 := by
    intro h
    have := abs_pos.mpr hBne
    simp [h] at hDabs
    linarith
  obtain ⟨V, hV⟩ := bounded_columns D hD
  have hcol (j : Fin 2) :
      (|(D * (V : Mat)) 0 j| : ℝ) + (|(D * (V : Mat)) 1 j| : ℝ) ≤ (|B.det| : ℤ) := by
    exact_mod_cast (hDabs ▸ hV j)
  have hchange : (U : Mat) * (D * (V : Mat)) = B * (V : Mat) := by
    dsimp only [D]
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hmeasure := measure_bound a z (U : Mat) (D * (V : Mat)) hcol
  rw [hchange] at hmeasure
  simpa [one_mul, mul_comm] using (ciInf_le hbound V).trans hmeasure
