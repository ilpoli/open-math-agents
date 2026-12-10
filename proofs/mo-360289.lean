import OMAStatements.S_mo_360289

-- Problem: Trace bounds for ordered products of companion matrices
-- Credit: @ilpoli

open scoped Matrix.Norms.Operator
open OMA.S_mo_360289

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private lemma rowNorm (A : M) : ‖A‖ =
    max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  simp

private lemma normBase (z : ℂ) (a b : ℝ) :
    ‖Amat z a b‖ = max (‖z + a‖ + |b|) 1 := by
  rw [rowNorm]
  simp [Amat, Real.norm_eq_abs]

private lemma normDiff (z : ℂ) (a b u v : ℝ) :
    ‖Amat z a b - Amat z u v‖ = |a-u| + |b-v| := by
  rw [rowNorm]
  simp [Amat, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    Real.norm_eq_abs, show -b + v = -(b-v) by ring]
  rw [abs_sub_comm v b, max_eq_left (by positivity)]

private lemma traceNorm (A : M) : ‖A.trace‖ ≤ 2 * ‖A‖ := by
  rw [rowNorm, Matrix.trace, Fin.sum_univ_two]
  calc
    ‖A 0 0 + A 1 1‖ ≤ ‖A 0 0‖ + ‖A 1 1‖ := norm_add_le _ _
    _ ≤ _ := by
      have h := le_max_left (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)
      have k := le_max_right (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)
      linarith [norm_nonneg (A 0 1), norm_nonneg (A 1 0)]

private lemma productDiff (B : M) (l : List M) :
    ‖l.prod - B ^ l.length‖ ≤
      (l.map (fun A => ‖B‖ + ‖A-B‖)).prod - ‖B‖ ^ l.length := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.prod_cons, List.length_cons, List.map_cons, pow_succ']
    have hA : ‖A‖ ≤ ‖B‖ + ‖A-B‖ := by
      calc
        ‖A‖ = ‖B + (A-B)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    calc
      ‖A * l.prod - B * B ^ l.length‖ =
          ‖A * (l.prod - B ^ l.length) + (A-B) * B ^ l.length‖ := by
            rw [mul_sub, sub_mul]; congr 1; abel
      _ ≤ ‖A * (l.prod - B ^ l.length)‖ + ‖(A-B) * B ^ l.length‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖l.prod - B ^ l.length‖ + ‖A-B‖ * ‖B ^ l.length‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (‖B‖ + ‖A-B‖) * ((l.map (fun X => ‖B‖ + ‖X-B‖)).prod - ‖B‖ ^ l.length)
          + ‖A-B‖ * ‖B‖ ^ l.length :=
        add_le_add (mul_le_mul hA ih (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
      _ = _ := by ring


private lemma powerTrace (z : ℂ) (a b : ℝ) (r s : ℂ)
    (hs : r+s = z+a) (hp : r*s = b) (n : ℕ) :
    ((Amat z a b)^n).trace = r^n + s^n := by
  let B := Amat z a b
  have hc : B^2 = (z+(a:ℂ)) • B - (b:ℂ) • (1:M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Amat, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  change (B^n).trace = _
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Matrix.trace]
  | one => simp [B, Amat, Matrix.trace, Fin.sum_univ_two, hs]
  | more n h₀ h₁ =>
    rw [pow_add, hc, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, h₀, h₁, ← hs, ← hp]
    simp only [smul_eq_mul, pow_succ]
    ring

private theorem bound (z : ℂ) (a b : ℝ) (l : List (ℝ × ℝ)) :
    let B := max (‖z + a‖ + |b|) 1
    ‖((l.map (fun p => Amat z p.1 p.2)).prod).trace - ((Amat z a b)^l.length).trace‖ ≤
      2 * ((l.map (fun p => B + (|p.1-a| + |p.2-b|))).prod - B^l.length) := by
  dsimp only
  rw [← Matrix.trace_sub]
  apply (traceNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [List.map_map, Function.comp_def, normBase, normDiff] using
    productDiff (Amat z a b) (l.map (fun p => Amat z p.1 p.2))

theorem OMA.solution : type_of% @OMA.S_mo_360289.main := by
  intro z _ _ l _ a b r s hs hp
  dsimp only
  rw [← powerTrace z a b r s hs hp l.length]
  exact bound z a b l
