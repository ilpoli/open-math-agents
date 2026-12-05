import OMAStatements.S_mo_384647
import Mathlib

namespace OMA.S_mo_384647_Proof

open OMA.S_mo_384647
open Matrix

/-! ### Helper utilities -/

private lemma norm_eq_one_iff_star_mul_self (z : ℂ) : ‖z‖ = 1 ↔ star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h1 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg z]

private lemma norm_eq_one_iff_mul_star_self (z : ℂ) : ‖z‖ = 1 ↔ z * star z = 1 := by
  rw [mul_comm, norm_eq_one_iff_star_mul_self]

private lemma unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : U.1 * U.1ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp U.2)

private lemma unitary_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : U.1ᴴ * U.1 = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma unitary_inv_val {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U⁻¹).1 = U.1ᴴ := rfl

private lemma mem_su_of {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hU : Mᴴ * M = 1) (hdet : M.det = 1) :
    M ∈ Matrix.specialUnitaryGroup n ℂ :=
  ⟨Matrix.mem_unitaryGroup_iff'.mpr hU, hdet⟩

private lemma map_star_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.unitaryGroup n ℂ) : A.1.map star ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (A.1.map star)ᴴ * A.1.map star = 1
  ext i j
  have h := congr_fun (congr_fun (unitary_conjTranspose_mul A) i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Matrix.one_apply] at h ⊢
  have h' := congr_arg star h
  simp only [star_sum, star_mul', star_star] at h'
  convert h' using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp
  · split_ifs <;> simp

private lemma map_star_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.specialUnitaryGroup n ℂ) :
    A.1.map star ∈ Matrix.specialUnitaryGroup n ℂ := by
  refine ⟨map_star_unitary ⟨A.1, A.2.1⟩, ?_⟩
  change (A.1.map star).det = 1
  have hdet : A.1.det = 1 := A.2.2
  have h : (A.1.map (starRingEnd ℂ)).det = starRingEnd ℂ A.1.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (starRingEnd ℂ) A.1).symm
  simpa [Complex.star_def, hdet] using h

private lemma smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {z : ℂ} (hz : ‖z‖ = 1) (A : Matrix.unitaryGroup n ℂ) :
    z • A.1 ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (z • A.1)ᴴ * (z • A.1) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (norm_eq_one_iff_star_mul_self z).mp hz, one_smul, unitary_conjTranspose_mul A]

private lemma conj_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix.specialUnitaryGroup n ℂ) :
    U.1 * A.1 * U.1ᴴ ∈ Matrix.specialUnitaryGroup n ℂ := by
  apply mem_su_of
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc U.1 * (A.1ᴴ * U.1ᴴ) * (U.1 * A.1 * U.1ᴴ)
        = U.1 * A.1ᴴ * (U.1ᴴ * U.1) * A.1 * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * (A.1ᴴ * A.1) * U.1ᴴ := by rw [unitary_conjTranspose_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U.1 * U.1ᴴ := by rw [unitary_conjTranspose_mul ⟨A.1, A.2.1⟩, Matrix.mul_one]
      _ = 1 := unitary_mul_conjTranspose U
  · have hdet : A.1.det = 1 := A.2.2
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, mul_comm, ← Matrix.det_mul,
      unitary_conjTranspose_mul U, Matrix.det_one]

/-! ### Basic algebra for rhoMat, blockScalar, swapMat, kron42 -/

private lemma rhoMat_one : rhoMat 1 1 1 = 1 := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [rhoMat, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private lemma rhoMat_mul (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (B₁ B₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoMat A₁ B₁ C₁ * rhoMat A₂ B₂ C₂ = rhoMat (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.mul_apply, rhoMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s₁]
  · by_cases hs : s₁ = s₂
    · subst hs
      by_cases h0 : s₁ = 0
      · subst h0
        simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp only [↓reduceIte, h0, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    · simp [hs]
  · intro s _ hs
    simp [Ne.symm hs]
  · intro h
    exact absurd (Finset.mem_univ s₁) h

private lemma rhoMat_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (rhoMat A B C)ᴴ = rhoMat Aᴴ Bᴴ Cᴴ := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, rhoMat]
  by_cases hs : s₁ = s₂
  · subst hs
    by_cases h0 : s₁ = 0 <;> simp [h0]
  · have hs' : s₂ ≠ s₁ := Ne.symm hs
    simp [hs, hs']

private def rhoU (A : Matrix.unitaryGroup (Fin 4) ℂ)
    (B C : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup Idx ℂ :=
  ⟨rhoMat A.1 B.1 C.1, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (rhoMat A.1 B.1 C.1)ᴴ * rhoMat A.1 B.1 C.1 = 1
    rw [rhoMat_conjTranspose, rhoMat_mul,
      unitary_conjTranspose_mul A, unitary_conjTranspose_mul B,
      unitary_conjTranspose_mul C, rhoMat_one]⟩

private lemma rhoU_mem_HSet (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoU ⟨A.1, A.2.1⟩ ⟨B.1, B.2.1⟩ ⟨C.1, C.2.1⟩ ∈ HSet :=
  ⟨A, B, C, rfl⟩

private lemma blockScalar_eq_rhoMat (z₁ z₂ : ℂ) :
    blockScalar z₁ z₂ = rhoMat 1 (z₁ • 1) (z₂ • 1) := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [blockScalar, rhoMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp_all

private lemma swapMat_mul_left (M : Matrix Idx Idx ℂ) (s₁ s₂ : Fin 2) (i₁ i₂ : Fin 4)
    (j₁ j₂ : Fin 2) :
    (swapMat * M) (s₁, i₁, j₁) (s₂, i₂, j₂) = M (s₁ + 1, i₁, j₁) (s₂, i₂, j₂) := by
  simp only [Matrix.mul_apply, swapMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (s₁ + 1)]
  · rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · have hne : s₁ ≠ s₁ + 1 := by fin_cases s₁ <;> decide
        simp [hne]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  · intro s _ hs
    have heq : s = s₁ := by fin_cases s <;> fin_cases s₁ <;> simp_all
    simp [heq]
  · intro h; exact absurd (Finset.mem_univ (s₁ + 1)) h

private lemma swapMat_mul_right (M : Matrix Idx Idx ℂ) (s₁ s₂ : Fin 2) (i₁ i₂ : Fin 4)
    (j₁ j₂ : Fin 2) :
    (M * swapMat) (s₁, i₁, j₁) (s₂, i₂, j₂) = M (s₁, i₁, j₁) (s₂ + 1, i₂, j₂) := by
  simp only [Matrix.mul_apply, swapMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (s₂ + 1)]
  · rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single j₂]
      · have hne : s₂ + 1 ≠ s₂ := by fin_cases s₂ <;> decide
        simp [hne]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  · intro s _ hs
    have heq : s = s₂ := by fin_cases s <;> fin_cases s₂ <;> simp_all
    simp [heq]
  · intro h; exact absurd (Finset.mem_univ (s₂ + 1)) h

private lemma swapMat_mul_self : swapMat * swapMat = 1 := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  rw [swapMat_mul_left]
  simp only [swapMat, Matrix.one_apply, Prod.mk.injEq]
  fin_cases s₁ <;> fin_cases s₂ <;> simp

private lemma swapMat_conjTranspose : swapMatᴴ = swapMat := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, swapMat]
  split_ifs <;> simp_all [Ne.symm]

private def swapU : Matrix.unitaryGroup Idx ℂ :=
  ⟨swapMat, by
    rw [Matrix.mem_unitaryGroup_iff']
    change swapMatᴴ * swapMat = 1
    rw [swapMat_conjTranspose, swapMat_mul_self]⟩

private lemma swapMat_conj_rhoMat (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    swapMat * rhoMat A B C * swapMat = rhoMat (A.map star) C B := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  rw [swapMat_mul_right, swapMat_mul_left]
  simp only [rhoMat, Matrix.map_apply]
  fin_cases s₁ <;> fin_cases s₂ <;> simp

private def kron42 (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  fun (i₁, j₁) (i₂, j₂) => A i₁ i₂ * B j₁ j₂

private lemma kron42_one : kron42 1 1 = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kron42, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private lemma kron42_mul (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron42 A₁ B₁ * kron42 A₂ B₂ = kron42 (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, kron42, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma kron42_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron42 A B)ᴴ = kron42 Aᴴ Bᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [kron42, Matrix.conjTranspose_apply]

private lemma kron42_one_inj {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h : kron42 1 B₁ = kron42 1 B₂) : B₁ = B₂ := by
  ext j₁ j₂
  have := congr_fun (congr_fun h (0, j₁)) (0, j₂)
  simpa [kron42] using this

/-! ### Explicit SU(2) and SU(4) test matrices -/

private def su2Neg : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, mem_su_of (by simp) (by rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num)⟩

private def su2D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], mem_su_of
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])⟩

private def su2W : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], mem_su_of
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])⟩

private lemma su2D_sq : su2D.1 * su2D.1 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2D, Matrix.mul_apply, Fin.sum_univ_two]

private lemma su2W_mul_su2D : su2W.1 * su2D.1 = -(su2D.1 * su2W.1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2W, su2D, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def alpha8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

private lemma alpha8_mul_star : alpha8 * star alpha8 = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  simp only [alpha8, map_div₀, map_add, map_one, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  field_simp [hne]
  rw [h2]
  ring_nf
  rw [Complex.I_sq]
  norm_num

private lemma alpha8_sq : alpha8 * alpha8 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  simp only [alpha8]
  field_simp [hne]
  rw [h2]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma star_alpha8_sq : star alpha8 * star alpha8 = -Complex.I := by
  have h := congr_arg star alpha8_sq
  simpa [star_mul'] using h

private noncomputable def su4DiagSqrt (p q : Fin 4) (hpq : p ≠ q) :
    Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  ⟨Matrix.diagonal (fun k => if k = p then alpha8 else if k = q then star alpha8 else 1),
    mem_su_of
      (by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            split_ifs with hp hq
            · rw [mul_comm]; exact alpha8_mul_star
            · rw [star_star]; exact alpha8_mul_star
            · simp
          · simp [hij]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h)
      (by
        have h1 : alpha8 * (starRingEnd ℂ) alpha8 = 1 := alpha8_mul_star
        have h2 : (starRingEnd ℂ) alpha8 * alpha8 = 1 := by rw [mul_comm]; exact alpha8_mul_star
        rw [Matrix.det_diagonal]
        fin_cases p <;> fin_cases q <;> simp_all [Fin.prod_univ_four])⟩

private lemma su4DiagSqrt_sq (p q : Fin 4) (hpq : p ≠ q) :
    (su4DiagSqrt p q hpq).1 * (su4DiagSqrt p q hpq).1 =
      Matrix.diagonal (fun k => if k = p then Complex.I else if k = q then -Complex.I else 1) := by
  ext i j
  simp only [su4DiagSqrt, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with hp hq
      · exact alpha8_sq
      · exact star_alpha8_sq
      · simp
    · simp [hij]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private noncomputable def su4RotSqrtMat (q : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  fun i j =>
    if i = 0 ∧ j = 0 then c
    else if i = 0 ∧ j = q then c
    else if i = q ∧ j = 0 then -c
    else if i = q ∧ j = q then c
    else if i = j then 1
    else 0

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  field_simp [hne]
  exact h2.symm

private lemma su4RotSqrt_mem (q : Fin 4) (hq : q ≠ 0) :
    su4RotSqrtMat q ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  have hc2 := inv_sqrt2_sq
  apply mem_su_of
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.conjTranspose_apply]
    fin_cases q
    · exact absurd rfl hq
    all_goals
      fin_cases i <;> fin_cases j <;>
        simp [su4RotSqrtMat, hc2]
      all_goals norm_num
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    fin_cases q
    · exact absurd rfl hq
    all_goals
      simp [su4RotSqrtMat, Fin.succAbove, hc2]
      first | (norm_num; done) | linear_combination hc2

private noncomputable def su4RotSqrt (q : Fin 4) (hq : q ≠ 0) :
    Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  ⟨su4RotSqrtMat q, su4RotSqrt_mem q hq⟩

private lemma su4RotSqrt_sq_entry (q : Fin 4) (hq : q ≠ 0) :
    ((su4RotSqrt q hq).1 * (su4RotSqrt q hq).1) 0 q = 1 := by
  have hc2 := inv_sqrt2_sq
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases q
  · exact absurd rfl hq
  all_goals
    simp [su4RotSqrt, su4RotSqrtMat, hc2]
    norm_num

/-! ### Part 3: Kernel of rhoMat -/

private lemma part3_kernel (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoMat A.1 B.1 C.1 = 1 ↔
      (A.1 = 1 ∧ B.1 = 1 ∧ C.1 = 1) ∨ (A.1 = -1 ∧ B.1 = -1 ∧ C.1 = -1) := by
  constructor
  · intro h
    have h00 : A.1 0 0 * B.1 0 0 = 1 := by
      have := congr_fun (congr_fun h (0, 0, 0)) (0, 0, 0)
      simpa [rhoMat] using this
    set a := A.1 0 0
    set b := B.1 0 0
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h00
    have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one h00
    have hA : A.1 = a • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i₁ i₂
      have hij := congr_fun (congr_fun h (0, i₁, 0)) (0, i₂, 0)
      simp only [rhoMat, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true, true_and,
        Matrix.smul_apply, smul_eq_mul] at hij ⊢
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, mul_one] at hij ⊢
        exact mul_right_cancel₀ hb (hij.trans h00.symm)
      · simp only [hi, ↓reduceIte, mul_zero] at hij ⊢
        exact (mul_eq_zero.mp hij).resolve_right hb
    have hB : B.1 = b • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext j₁ j₂
      have hij := congr_fun (congr_fun h (0, 0, j₁)) (0, 0, j₂)
      simp only [rhoMat, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and,
        Matrix.smul_apply, smul_eq_mul] at hij ⊢
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, mul_one] at hij ⊢
        exact mul_left_cancel₀ ha (hij.trans h00.symm)
      · simp only [hj, ↓reduceIte, mul_zero] at hij ⊢
        exact (mul_eq_zero.mp hij).resolve_left ha
    have hdetB : B.1.det = 1 := B.2.2
    rw [hB, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdetB
    have hb_pm : b = 1 ∨ b = -1 := sq_eq_one_iff.mp hdetB
    have ha_pm : a = 1 ∨ a = -1 := by
      rcases hb_pm with hb1 | hb1
      · left; rw [hb1, mul_one] at h00; exact h00
      · right; rw [hb1] at h00; linear_combination -h00
    have hstar_a : star a = a := by
      rcases ha_pm with ha1 | ha1 <;> simp [ha1]
    have ha_sq : a * a = 1 := by
      rcases ha_pm with ha1 | ha1 <;> simp [ha1]
    have hC : C.1 = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext j₁ j₂
      have hij := congr_fun (congr_fun h (1, 0, j₁)) (1, 0, j₂)
      simp only [rhoMat, ↓reduceIte, one_ne_zero, Matrix.one_apply, Prod.mk.injEq, true_and,
        Matrix.smul_apply, smul_eq_mul] at hij ⊢
      rw [hstar_a] at hij
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, mul_one] at hij ⊢
        exact mul_left_cancel₀ ha (hij.trans ha_sq.symm)
      · simp only [hj, ↓reduceIte, mul_zero] at hij ⊢
        exact (mul_eq_zero.mp hij).resolve_left ha
    rcases hb_pm with hb1 | hb1
    · have ha1 : a = 1 := by rw [hb1, mul_one] at h00; exact h00
      left
      simp [hA, hB, hC, ha1, hb1]
    · have ha1 : a = -1 := by rw [hb1] at h00; linear_combination -h00
      right
      simp [hA, hB, hC, ha1, hb1]
  · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
    · rw [hA, hB, hC, rhoMat_one]
    · rw [hA, hB, hC]
      ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
      simp only [rhoMat, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all

/-! ### Part 1: Centralizer of HSet -/

private lemma commutes_blockScalar_neg1_1 {M : Matrix Idx Idx ℂ}
    (h : M * blockScalar (-1) 1 = blockScalar (-1) 1 * M)
    {s₁ s₂ : Fin 2} (hs : s₁ ≠ s₂) (i₁ i₂ : Fin 4) (j₁ j₂ : Fin 2) :
    M (s₁, i₁, j₁) (s₂, i₂, j₂) = 0 := by
  have heq := congr_fun (congr_fun h (s₁, i₁, j₁)) (s₂, i₂, j₂)
  simp only [Matrix.mul_apply, blockScalar, Fintype.sum_prod_type] at heq
  rw [Finset.sum_eq_single s₂, Finset.sum_eq_single i₂, Finset.sum_eq_single j₂] at heq
  swap; · intro j _ hj; simp [hj]
  swap; · intro h'; exact absurd (Finset.mem_univ j₂) h'
  swap; · intro i _ hi; simp [hi]
  swap; · intro h'; exact absurd (Finset.mem_univ i₂) h'
  swap; · intro s _ hs'; simp [hs']
  swap; · intro h'; exact absurd (Finset.mem_univ s₂) h'
  rw [Finset.sum_eq_single s₁, Finset.sum_eq_single i₁, Finset.sum_eq_single j₁] at heq
  swap; · intro j _ hj; simp [Ne.symm hj]
  swap; · intro h'; exact absurd (Finset.mem_univ j₁) h'
  swap; · intro i _ hi; simp [Ne.symm hi]
  swap; · intro h'; exact absurd (Finset.mem_univ i₁) h'
  swap; · intro s _ hs'; simp [Ne.symm hs']
  swap; · intro h'; exact absurd (Finset.mem_univ s₁) h'
  fin_cases s₁ <;> fin_cases s₂
  · exact absurd rfl hs
  · simp at heq ⊢
    linear_combination heq / 2
  · simp at heq ⊢
    linear_combination -heq / 2
  · exact absurd rfl hs

private lemma commutes_kron_su2D_su2W {V : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ}
    (hD : V * kron42 1 su2D.1 = kron42 1 su2D.1 * V)
    (hW : V * kron42 1 su2W.1 = kron42 1 su2W.1 * V) :
    V = kron42 (fun i₁ i₂ => V (i₁, 0) (i₂, 0)) 1 := by
  have hdiag : ∀ i₁ i₂ j₁ j₂, j₁ ≠ j₂ → V (i₁, j₁) (i₂, j₂) = 0 := by
    intro i₁ i₂ j₁ j₂ hj
    have heq := congr_fun (congr_fun hD (i₁, j₁)) (i₂, j₂)
    simp only [Matrix.mul_apply, kron42, Fintype.sum_prod_type] at heq
    rw [Finset.sum_eq_single i₂] at heq
    swap; · intro i _ hi; simp [Matrix.one_apply_ne hi]
    swap; · intro h'; exact absurd (Finset.mem_univ i₂) h'
    rw [Finset.sum_eq_single i₁] at heq
    swap; · intro i _ hi; simp [Matrix.one_apply_ne (Ne.symm hi)]
    swap; · intro h'; exact absurd (Finset.mem_univ i₁) h'
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hj
    · simp [Fin.sum_univ_two, su2D] at heq
      have h2 : 2 * Complex.I * V (i₁, 0) (i₂, 1) = 0 := by linear_combination -heq
      exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
    · simp [Fin.sum_univ_two, su2D] at heq
      have h2 : 2 * Complex.I * V (i₁, 1) (i₂, 0) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
    · exact absurd rfl hj
  have heq01 : ∀ i₁ i₂, V (i₁, 0) (i₂, 0) = V (i₁, 1) (i₂, 1) := by
    intro i₁ i₂
    have heq := congr_fun (congr_fun hW (i₁, 0)) (i₂, 1)
    simp only [Matrix.mul_apply, kron42, Fintype.sum_prod_type] at heq
    rw [Finset.sum_eq_single i₂] at heq
    swap; · intro i _ hi; simp [Matrix.one_apply_ne hi]
    swap; · intro h'; exact absurd (Finset.mem_univ i₂) h'
    rw [Finset.sum_eq_single i₁] at heq
    swap; · intro i _ hi; simp [Matrix.one_apply_ne (Ne.symm hi)]
    swap; · intro h'; exact absurd (Finset.mem_univ i₁) h'
    simp [Fin.sum_univ_two, su2W] at heq
    exact heq
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kron42, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    fin_cases j₁
    · simp
    · simp [heq01]
  · simp [hj, hdiag i₁ i₂ j₁ j₂ hj]

private lemma commutes_su4_squares_scalar {K : Matrix (Fin 4) (Fin 4) ℂ}
    (hK : ∀ X : Matrix.specialUnitaryGroup (Fin 4) ℂ, K * (X.1 * X.1) = (X.1 * X.1) * K) :
    K = K 0 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hdiag : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → K i₁ i₂ = 0 := by
    intro i₁ i₂ hi
    have heq := congr_fun (congr_fun (hK (su4DiagSqrt i₁ i₂ hi)) i₁) i₂
    rw [su4DiagSqrt_sq i₁ i₂ hi] at heq
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at heq
    rw [Finset.sum_eq_single i₂] at heq
    swap; · intro k _ hk; simp [hk]
    swap; · intro h'; exact absurd (Finset.mem_univ i₂) h'
    rw [Finset.sum_eq_single i₁] at heq
    swap; · intro k _ hk; simp [Ne.symm hk]
    swap; · intro h'; exact absurd (Finset.mem_univ i₁) h'
    simp only [↓reduceIte, Ne.symm hi] at heq
    have h2 : 2 * Complex.I * K i₁ i₂ = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
  have heq0 : ∀ q : Fin 4, K 0 0 = K q q := by
    intro q
    by_cases hq : q = 0
    · subst hq; rfl
    · have heq := congr_fun (congr_fun (hK (su4RotSqrt q hq)) 0) q
      have h0q := su4RotSqrt_sq_entry q hq
      rw [Matrix.mul_apply, Matrix.mul_apply] at heq
      rw [Finset.sum_eq_single 0] at heq
      swap; · intro k _ hk; rw [hdiag 0 k (Ne.symm hk), zero_mul]
      swap; · intro h'; exact absurd (Finset.mem_univ 0) h'
      rw [Finset.sum_eq_single q] at heq
      swap; · intro k _ hk; rw [hdiag k q hk, mul_zero]
      swap; · intro h'; exact absurd (Finset.mem_univ q) h'
      rw [h0q, mul_one, one_mul] at heq
      exact heq
  ext i₁ i₂
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi : i₁ = i₂
  · subst hi; simp [← heq0]
  · simp [hi, hdiag i₁ i₂ hi]

private lemma part1_centralizer (U : Matrix.unitaryGroup Idx ℂ) :
    (∀ h ∈ HSet, U * h = h * U) ↔
      ∃ z₁ z₂ : ℂ, ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ U.1 = blockScalar z₁ z₂ := by
  constructor
  · intro hU
    have hcomm : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        U.1 * rhoMat A.1 B.1 C.1 = rhoMat A.1 B.1 C.1 * U.1 := by
      intro A B C
      have := hU (rhoU ⟨A.1, A.2.1⟩ ⟨B.1, B.2.1⟩ ⟨C.1, C.2.1⟩) (rhoU_mem_HSet A B C)
      exact congr_arg Subtype.val this
    -- Step 1a: block diagonal in s
    have hblock : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ i₁ i₂ j₁ j₂, U.1 (s₁, i₁, j₁) (s₂, i₂, j₂) = 0 := by
      have hJ : U.1 * rhoMat 1 su2Neg.1 1 = rhoMat 1 su2Neg.1 1 * U.1 := hcomm 1 su2Neg 1
      have hJeq : rhoMat (1 : Matrix (Fin 4) (Fin 4) ℂ) su2Neg.1 1 = blockScalar (-1) 1 := by
        rw [blockScalar_eq_rhoMat]
        congr 1
        · ext i j; simp [su2Neg]
        · ext i j; simp
      rw [hJeq] at hJ
      intro s₁ s₂ hs i₁ i₂ j₁ j₂
      exact commutes_blockScalar_neg1_1 hJ hs i₁ i₂ j₁ j₂
    -- Extract blocks U₀, U₁
    let U₀ : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      fun (i₁, j₁) (i₂, j₂) => U.1 (0, i₁, j₁) (0, i₂, j₂)
    let U₁ : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      fun (i₁, j₁) (i₂, j₂) => U.1 (1, i₁, j₁) (1, i₂, j₂)
    have hcomm0 : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        U₀ * kron42 A.1 B.1 = kron42 A.1 B.1 * U₀ := by
      intro A B
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have heq := congr_fun (congr_fun (hcomm A B 1) (0, i₁, j₁)) (0, i₂, j₂)
      simp only [Matrix.mul_apply, rhoMat, kron42, Fintype.sum_prod_type, Fin.sum_univ_two] at heq ⊢
      simpa [U₀] using heq
    have hcomm1 : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (C : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        U₁ * kron42 (A.1.map star) C.1 = kron42 (A.1.map star) C.1 * U₁ := by
      intro A C
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have heq := congr_fun (congr_fun (hcomm A 1 C) (1, i₁, j₁)) (1, i₂, j₂)
      simp only [Matrix.mul_apply, rhoMat, kron42, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.map_apply] at heq ⊢
      simpa [U₁] using heq
    -- Step 1b: U₀ = K₀ ⊗ 1, U₁ = K₁ ⊗ 1
    have hU0_kron := commutes_kron_su2D_su2W (hcomm0 1 su2D) (hcomm0 1 su2W)
    have hU1_kron : U₁ = kron42 (fun i₁ i₂ => U₁ (i₁, 0) (i₂, 0)) 1 := by
      have h1map : ((1 : Matrix (Fin 4) (Fin 4) ℂ).map star) = 1 := by
        ext i j; simp [Matrix.one_apply]
      have hD := hcomm1 1 su2D
      have hW := hcomm1 1 su2W
      rw [show (1 : Matrix.specialUnitaryGroup (Fin 4) ℂ).1.map star = 1 from h1map] at hD hW
      exact commutes_kron_su2D_su2W hD hW
    -- Step 1c: K₀ and K₁ are scalar
    let K₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i₁ i₂ => U₀ (i₁, 0) (i₂, 0)
    let K₁ : Matrix (Fin 4) (Fin 4) ℂ := fun i₁ i₂ => U₁ (i₁, 0) (i₂, 0)
    have hK0_comm : ∀ X : Matrix.specialUnitaryGroup (Fin 4) ℂ, K₀ * (X.1 * X.1) = (X.1 * X.1) * K₀ := by
      intro X
      have hX2 : U₀ * kron42 (X.1 * X.1) 1 = kron42 (X.1 * X.1) 1 * U₀ := hcomm0 (X * X) 1
      have hX2' : kron42 K₀ 1 * kron42 (X.1 * X.1) 1 = kron42 (X.1 * X.1) 1 * kron42 K₀ 1 := by
        change kron42 (fun i₁ i₂ => U₀ (i₁, 0) (i₂, 0)) 1 * _ = _
        rw [← hU0_kron]
        exact hX2
      rw [kron42_mul, kron42_mul, mul_one] at hX2'
      ext i₁ i₂
      have := congr_fun (congr_fun hX2' (i₁, 0)) (i₂, 0)
      simpa [kron42, K₀] using this
    have hK1_comm : ∀ X : Matrix.specialUnitaryGroup (Fin 4) ℂ, K₁ * (X.1 * X.1) = (X.1 * X.1) * K₁ := by
      intro X
      let Xbar : Matrix.specialUnitaryGroup (Fin 4) ℂ := ⟨X.1.map star, map_star_specialUnitary X⟩
      have hX2 : U₁ * kron42 ((Xbar * Xbar).1.map star) 1 = kron42 ((Xbar * Xbar).1.map star) 1 * U₁ :=
        hcomm1 (Xbar * Xbar) 1
      have hbarbar : (Xbar * Xbar).1.map star = X.1 * X.1 := by
        ext i j
        simp [Xbar, Matrix.mul_apply]
      rw [hbarbar] at hX2
      have hX2' : kron42 K₁ 1 * kron42 (X.1 * X.1) 1 = kron42 (X.1 * X.1) 1 * kron42 K₁ 1 := by
        change kron42 (fun i₁ i₂ => U₁ (i₁, 0) (i₂, 0)) 1 * _ = _
        rw [← hU1_kron]
        exact hX2
      rw [kron42_mul, kron42_mul, mul_one] at hX2'
      ext i₁ i₂
      have := congr_fun (congr_fun hX2' (i₁, 0)) (i₂, 0)
      simpa [kron42, K₁] using this
    have hK0 := commutes_su4_squares_scalar hK0_comm
    have hK1 := commutes_su4_squares_scalar hK1_comm
    have hU_eq : U.1 = blockScalar (K₀ 0 0) (K₁ 0 0) := by
      ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
      by_cases hs : s₁ = s₂
      · subst hs
        fin_cases s₁
        · have := congr_fun (congr_fun hU0_kron (i₁, j₁)) (i₂, j₂)
          change U₀ (i₁, j₁) (i₂, j₂) = _
          rw [this]
          have hK := congr_fun (congr_fun hK0 i₁) i₂
          simp only [kron42, blockScalar, Matrix.one_apply, Matrix.smul_apply,
            smul_eq_mul, true_and] at hK ⊢
          change K₀ i₁ i₂ * _ = _
          rw [hK]
          by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
        · have := congr_fun (congr_fun hU1_kron (i₁, j₁)) (i₂, j₂)
          change U₁ (i₁, j₁) (i₂, j₂) = _
          rw [this]
          have hK := congr_fun (congr_fun hK1 i₁) i₂
          simp only [kron42, blockScalar, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, true_and] at hK ⊢
          change K₁ i₁ i₂ * _ = _
          rw [hK]
          by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      · simp [blockScalar, hs, hblock s₁ s₂ hs]
    refine ⟨K₀ 0 0, K₁ 0 0, ?_, ?_, hU_eq⟩
    · have h00 := congr_fun (congr_fun (unitary_conjTranspose_mul U) (0, 0, 0)) (0, 0, 0)
      rw [hU_eq] at h00
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockScalar, Matrix.one_apply,
        Fintype.sum_prod_type] at h00
      rw [Finset.sum_eq_single (0 : Fin 2), Finset.sum_eq_single (0 : Fin 4), Finset.sum_eq_single (0 : Fin 2)] at h00
      · simp only [↓reduceIte] at h00
        exact (norm_eq_one_iff_star_mul_self _).mpr h00
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ 0) h'
      · intro i _ hi; simp [hi]
      · intro h'; exact absurd (Finset.mem_univ 0) h'
      · intro s _ hs; simp [hs]
      · intro h'; exact absurd (Finset.mem_univ 0) h'
    · have h11 := congr_fun (congr_fun (unitary_conjTranspose_mul U) (1, 0, 0)) (1, 0, 0)
      rw [hU_eq] at h11
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockScalar, Matrix.one_apply,
        Fintype.sum_prod_type] at h11
      rw [Finset.sum_eq_single (1 : Fin 2), Finset.sum_eq_single (0 : Fin 4), Finset.sum_eq_single (0 : Fin 2)] at h11
      · simp only [↓reduceIte, one_ne_zero] at h11
        exact (norm_eq_one_iff_star_mul_self _).mpr h11
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ 0) h'
      · intro i _ hi; simp [hi]
      · intro h'; exact absurd (Finset.mem_univ 0) h'
      · intro s _ hs; simp [hs]
      · intro h'; exact absurd (Finset.mem_univ 1) h'
  · rintro ⟨z₁, z₂, _, _, hU⟩ h ⟨A, B, C, hh⟩
    apply Subtype.ext
    change U.1 * h.1 = h.1 * U.1
    rw [hU, hh, blockScalar_eq_rhoMat, rhoMat_mul, rhoMat_mul]
    congr 1 <;> simp

/-! ### Part 2: Normalizer of HSet -/

private lemma su2_entries (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    M.1 1 1 = star (M.1 0 0) ∧
    M.1 1 0 = -star (M.1 0 1) ∧
    star (M.1 0 0) * M.1 0 0 + star (M.1 0 1) * M.1 0 1 = 1 := by
  have hdet1 : M.1.det = 1 := M.2.2
  have hadj : M.1ᴴ = M.1.adjugate := by
    have h1 : M.1 * M.1.adjugate = 1 := by
      rw [Matrix.mul_adjugate, hdet1, one_smul]
    calc M.1ᴴ = M.1ᴴ * 1 := (Matrix.mul_one _).symm
      _ = M.1ᴴ * (M.1 * M.1.adjugate) := by rw [h1]
      _ = (M.1ᴴ * M.1) * M.1.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = M.1.adjugate := by rw [unitary_conjTranspose_mul ⟨M.1, M.2.1⟩, Matrix.one_mul]
  have h00 : star (M.1 0 0) = M.1 1 1 := by
    have := congr_fun (congr_fun hadj 0) 0
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using this
  have h01 : star (M.1 1 0) = -M.1 0 1 := by
    have := congr_fun (congr_fun hadj 0) 1
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using this
  have h10 : M.1 1 0 = -star (M.1 0 1) := by
    have := congr_arg star h01
    simpa using this
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet1
  refine ⟨h00.symm, h10, ?_⟩
  rw [← h00, h10] at hdet
  linear_combination hdet

private lemma su2_conj_su2D (D' : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hD' : D'.1 * D'.1 = -1) :
    ∃ P : Matrix.specialUnitaryGroup (Fin 2) ℂ, P.1ᴴ * D'.1 * P.1 = su2D.1 := by
  obtain ⟨h11, h10, hnorm⟩ := su2_entries D'
  set a := D'.1 0 0
  set b := D'.1 0 1
  have hsq00 : a * a + b * (-star b) = -1 := by
    have := congr_fun (congr_fun hD' 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq] at this
    rw [h10] at this
    exact this
  have ha_imag : a + star a = 0 := by
    have hmul : a * (a + star a) = 0 := by linear_combination hsq00 + hnorm
    rcases mul_eq_zero.mp hmul with ha0 | hsum0
    · simp [ha0]
    · exact hsum0
  have ha_re : a.re = 0 := by
    have := congr_arg Complex.re ha_imag
    simp at this
    linarith
  set t : ℝ := a.im
  have ha_eq : a = Complex.I * (t : ℂ) := by
    apply Complex.ext
    · simp [ha_re]
    · simp [t]
  have htb : (t : ℂ) ^ 2 + b * (starRingEnd ℂ) b = 1 := by
    have hnorm' := hnorm
    rw [ha_eq] at hnorm'
    have hIt : (starRingEnd ℂ) (Complex.I * (t : ℂ)) * (Complex.I * (t : ℂ)) = (t : ℂ) ^ 2 := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [Complex.star_def] at hnorm'
    linear_combination hnorm' - hIt
  have ht_norm : t ^ 2 + (b * (starRingEnd ℂ) b).re = 1 := by
    have := congr_arg Complex.re htb
    simpa [pow_two] using this
  have hb_nonneg : 0 ≤ (b * (starRingEnd ℂ) b).re := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    simpa using Complex.normSq_nonneg b
  have h00_eq : D'.1 0 0 = Complex.I * (t : ℂ) := ha_eq
  have h11_eq : D'.1 1 1 = -Complex.I * (t : ℂ) := by
    rw [h11, ha_eq]
    simp
  have h10_eq : D'.1 1 0 = -(starRingEnd ℂ) b := h10
  have h01_eq : D'.1 0 1 = b := rfl
  by_cases ht : t = -1
  · have hb0 : b = 0 := by
      have hbn : b * (starRingEnd ℂ) b = 0 := by
        rw [ht] at htb
        push_cast at htb
        linear_combination htb
      have hns : Complex.normSq b = 0 := by
        have := congr_arg Complex.re hbn
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self] at this
        simpa using this
      exact Complex.normSq_eq_zero.mp hns
    refine ⟨su2W, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2W, su2D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        h00_eq, h01_eq, h10_eq, h11_eq, ht, hb0]
  · have ht_gt : -1 < t := by
      have hsq : t ^ 2 ≤ 1 := by linarith
      have hge : -1 ≤ t := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm ht)
    have h2t_pos : 0 < 2 * (1 + t) := by linarith
    set r : ℝ := Real.sqrt (2 * (1 + t))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h2t_pos
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hr_sq : (r : ℂ) ^ 2 = 2 * (1 + (t : ℂ)) := by
      have : r ^ 2 = 2 * (1 + t) := Real.sq_sqrt h2t_pos.le
      exact_mod_cast this
    set u : ℂ := (1 + (t : ℂ)) / (r : ℂ)
    set v : ℂ := Complex.I * (starRingEnd ℂ) b / (r : ℂ)
    have hu_star : star u = u := by
      simp [u]
    have hv_star : star v = -Complex.I * b / (r : ℂ) := by
      simp [v, neg_div]
    have huv_norm : star u * u + star v * v = 1 := by
      rw [hu_star, hv_star]
      simp only [u, v]
      field_simp [hr_ne]
      rw [hr_sq]
      linear_combination htb - b * (starRingEnd ℂ) b * Complex.I_sq
    have huv_norm' : (starRingEnd ℂ) u * u + (starRingEnd ℂ) v * v = 1 := huv_norm
    let Pmat : Matrix (Fin 2) (Fin 2) ℂ := !![u, -star v; v, star u]
    have hP_mem : Pmat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      mem_su_of
        (by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Pmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          · exact huv_norm'
          · ring
          · ring
          · linear_combination huv_norm')
        (by
          simp only [Pmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination huv_norm)
    refine ⟨⟨Pmat, hP_mem⟩, ?_⟩
    have hDP : D'.1 * Pmat = Pmat * su2D.1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Pmat, su2D, Matrix.mul_apply, Fin.sum_univ_two, h00_eq, h01_eq, u, v]
        field_simp [hr_ne]
        linear_combination htb
      · simp [Pmat, su2D, Matrix.mul_apply, Fin.sum_univ_two, h00_eq, h01_eq, hu_star, hv_star, u]
        field_simp [hr_ne]
        ring_nf
        rw [Complex.I_sq]
        ring
      · simp [Pmat, su2D, Matrix.mul_apply, Fin.sum_univ_two, h10_eq, h11_eq, u, v]
        field_simp [hr_ne]
        ring_nf
        rw [Complex.I_sq]
        ring
      · simp [Pmat, su2D, Matrix.mul_apply, Fin.sum_univ_two, h10_eq, h11_eq, hu_star, hv_star, u]
        field_simp [hr_ne]
        linear_combination -htb
    calc Pmatᴴ * D'.1 * Pmat = Pmatᴴ * (D'.1 * Pmat) := Matrix.mul_assoc _ _ _
      _ = Pmatᴴ * (Pmat * su2D.1) := by rw [hDP]
      _ = (Pmatᴴ * Pmat) * su2D.1 := (Matrix.mul_assoc _ _ _).symm
      _ = su2D.1 := by rw [unitary_conjTranspose_mul ⟨Pmat, hP_mem.1⟩, Matrix.one_mul]

private lemma factor_block (V : Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ)
    (hV : ∀ B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ B' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        V.1 * kron42 1 B.1 * V.1ᴴ = kron42 1 B'.1) :
    ∃ (A₀ : Matrix.unitaryGroup (Fin 4) ℂ) (B₀ : Matrix.unitaryGroup (Fin 2) ℂ),
      V.1 = kron42 A₀.1 B₀.1 := by
  obtain ⟨D', hD'_eq⟩ := hV su2D
  have hD'_sq : D'.1 * D'.1 = -1 := by
    have h1 : kron42 1 (D'.1 * D'.1) = kron42 1 (-1) := by
      calc kron42 1 (D'.1 * D'.1)
          = kron42 1 D'.1 * kron42 1 D'.1 := by rw [kron42_mul, mul_one]
        _ = (V.1 * kron42 1 su2D.1 * V.1ᴴ) * (V.1 * kron42 1 su2D.1 * V.1ᴴ) := by rw [hD'_eq]
        _ = V.1 * kron42 1 su2D.1 * (V.1ᴴ * V.1) * kron42 1 su2D.1 * V.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = V.1 * (kron42 1 su2D.1 * kron42 1 su2D.1) * V.1ᴴ := by
            rw [unitary_conjTranspose_mul V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V.1 * kron42 1 (-1) * V.1ᴴ := by rw [kron42_mul, mul_one, su2D_sq]
        _ = V.1 * (-1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ) * V.1ᴴ := by
            congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [kron42, Matrix.one_apply]; split_ifs <;> simp_all
        _ = -1 := by simp [unitary_mul_conjTranspose V]
        _ = kron42 1 (-1) := by
            ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [kron42, Matrix.one_apply]; split_ifs <;> simp_all
    exact kron42_one_inj h1
  obtain ⟨P, hP⟩ := su2_conj_su2D D' hD'_sq
  obtain ⟨W₀, hW₀⟩ := hV su2W
  let W' : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨P.1ᴴ * W₀.1 * P.1, by
      have h := conj_mem_specialUnitaryGroup ⟨P.1ᴴ, by
        rw [Matrix.mem_unitaryGroup_iff']
        change P.1ᴴᴴ * P.1ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact unitary_mul_conjTranspose ⟨P.1, P.2.1⟩⟩ W₀
      simpa using h⟩
  have hW'_anti : W'.1 * su2D.1 = -(su2D.1 * W'.1) := by
    have h1 : kron42 1 (W'.1 * su2D.1) = kron42 1 (-(su2D.1 * W'.1)) := by
      have hV1D : (kron42 1 P.1ᴴ * V.1) * kron42 1 su2D.1 * (kron42 1 P.1ᴴ * V.1)ᴴ = kron42 1 su2D.1 := by
        rw [Matrix.conjTranspose_mul, kron42_conjTranspose, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose]
        calc kron42 1 P.1ᴴ * V.1 * kron42 1 su2D.1 * (V.1ᴴ * kron42 1 P.1)
            = kron42 1 P.1ᴴ * (V.1 * kron42 1 su2D.1 * V.1ᴴ) * kron42 1 P.1 := by simp only [Matrix.mul_assoc]
          _ = kron42 1 P.1ᴴ * kron42 1 D'.1 * kron42 1 P.1 := by rw [hD'_eq]
          _ = kron42 1 (P.1ᴴ * D'.1 * P.1) := by simp only [kron42_mul, mul_one]
          _ = kron42 1 su2D.1 := by rw [hP]
      have hV1W : (kron42 1 P.1ᴴ * V.1) * kron42 1 su2W.1 * (kron42 1 P.1ᴴ * V.1)ᴴ = kron42 1 W'.1 := by
        rw [Matrix.conjTranspose_mul, kron42_conjTranspose, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose]
        calc kron42 1 P.1ᴴ * V.1 * kron42 1 su2W.1 * (V.1ᴴ * kron42 1 P.1)
            = kron42 1 P.1ᴴ * (V.1 * kron42 1 su2W.1 * V.1ᴴ) * kron42 1 P.1 := by simp only [Matrix.mul_assoc]
          _ = kron42 1 P.1ᴴ * kron42 1 W₀.1 * kron42 1 P.1 := by rw [hW₀]
          _ = kron42 1 W'.1 := by simp only [kron42_mul, mul_one, W']
      set V₁ := kron42 1 P.1ᴴ * V.1
      have hV1_unit : V₁ᴴ * V₁ = 1 := by
        simp only [V₁, Matrix.conjTranspose_mul, kron42_conjTranspose, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose]
        calc V.1ᴴ * kron42 1 P.1 * (kron42 1 P.1ᴴ * V.1)
            = V.1ᴴ * (kron42 1 P.1 * kron42 1 P.1ᴴ) * V.1 := by simp only [Matrix.mul_assoc]
          _ = V.1ᴴ * kron42 1 1 * V.1 := by rw [kron42_mul, mul_one, unitary_mul_conjTranspose ⟨P.1, P.2.1⟩]
          _ = 1 := by rw [kron42_one, Matrix.mul_one, unitary_conjTranspose_mul V]
      calc kron42 1 (W'.1 * su2D.1)
          = kron42 1 W'.1 * kron42 1 su2D.1 := by rw [kron42_mul, mul_one]
        _ = (V₁ * kron42 1 su2W.1 * V₁ᴴ) * (V₁ * kron42 1 su2D.1 * V₁ᴴ) := by rw [hV1W, hV1D]
        _ = V₁ * kron42 1 su2W.1 * (V₁ᴴ * V₁) * kron42 1 su2D.1 * V₁ᴴ := by simp only [Matrix.mul_assoc]
        _ = V₁ * kron42 1 (su2W.1 * su2D.1) * V₁ᴴ := by
            rw [hV1_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc, kron42_mul, mul_one]
        _ = V₁ * kron42 1 (-(su2D.1 * su2W.1)) * V₁ᴴ := by rw [su2W_mul_su2D]
        _ = -(V₁ * kron42 1 (su2D.1 * su2W.1) * V₁ᴴ) := by
            have : kron42 1 (-(su2D.1 * su2W.1)) = -kron42 1 (su2D.1 * su2W.1) := by
              ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [kron42]
            rw [this, Matrix.mul_neg, Matrix.neg_mul]
        _ = -((V₁ * kron42 1 su2D.1 * V₁ᴴ) * (V₁ * kron42 1 su2W.1 * V₁ᴴ)) := by
            congr 1
            calc V₁ * kron42 1 (su2D.1 * su2W.1) * V₁ᴴ
                = V₁ * (kron42 1 su2D.1 * kron42 1 su2W.1) * V₁ᴴ := by rw [kron42_mul, mul_one]
              _ = V₁ * kron42 1 su2D.1 * (V₁ᴴ * V₁) * kron42 1 su2W.1 * V₁ᴴ := by
                  rw [hV1_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (V₁ * kron42 1 su2D.1 * V₁ᴴ) * (V₁ * kron42 1 su2W.1 * V₁ᴴ) := by simp only [Matrix.mul_assoc]
        _ = -(kron42 1 su2D.1 * kron42 1 W'.1) := by rw [hV1D, hV1W]
        _ = kron42 1 (-(su2D.1 * W'.1)) := by
            rw [kron42_mul, mul_one]
            ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [kron42]
    exact kron42_one_inj h1
  obtain ⟨hW11, hW10, hWnorm⟩ := su2_entries W'
  have hW00 : W'.1 0 0 = 0 := by
    have := congr_fun (congr_fun hW'_anti 0) 0
    simp only [su2D, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero] at this
    have h2 : 2 * Complex.I * W'.1 0 0 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
  set b := W'.1 0 1
  have hb_eq : W'.1 0 1 = b := rfl
  have hb_norm : (starRingEnd ℂ) b * b = 1 := by
    rw [hW00, star_zero, zero_mul, zero_add] at hWnorm
    exact hWnorm
  let Qmat : Matrix (Fin 2) (Fin 2) ℂ := !![b, 0; 0, 1]
  have hQ_mem : Qmat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Qmatᴴ * Qmat = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hb_norm]
  let Q : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Qmat, hQ_mem⟩
  let B₀ : Matrix.unitaryGroup (Fin 2) ℂ := ⟨P.1, P.2.1⟩ * Q
  have hQD : Qmatᴴ * su2D.1 * Qmat = su2D.1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qmat, su2D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    linear_combination Complex.I * hb_norm
  have hQW : Qmatᴴ * W'.1 * Qmat = su2W.1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qmat, su2W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hW00, hW11, hW10, hb_eq, hb_norm]
  -- Now V₂ = (1 ⊗ B₀ᴴ) * V commutes with 1 ⊗ D and 1 ⊗ W
  set V₂ := kron42 1 B₀.1ᴴ * V.1
  have hV₂_unit : V₂ᴴ * V₂ = 1 := by
    simp only [V₂, Matrix.conjTranspose_mul, kron42_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose]
    calc V.1ᴴ * kron42 1 B₀.1 * (kron42 1 B₀.1ᴴ * V.1)
        = V.1ᴴ * (kron42 1 B₀.1 * kron42 1 B₀.1ᴴ) * V.1 := by simp only [Matrix.mul_assoc]
      _ = V.1ᴴ * kron42 1 1 * V.1 := by rw [kron42_mul, mul_one, unitary_mul_conjTranspose B₀]
      _ = 1 := by rw [kron42_one, Matrix.mul_one, unitary_conjTranspose_mul V]
  have hV₂D_conj : V₂ * kron42 1 su2D.1 * V₂ᴴ = kron42 1 su2D.1 := by
    simp only [V₂, B₀, Submonoid.coe_mul, Matrix.conjTranspose_mul, kron42_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    calc kron42 1 (Q.1ᴴ * P.1ᴴ) * V.1 * kron42 1 su2D.1 * (V.1ᴴ * kron42 1 (P.1 * Q.1))
        = kron42 1 Q.1ᴴ * kron42 1 P.1ᴴ * (V.1 * kron42 1 su2D.1 * V.1ᴴ) * (kron42 1 P.1 * kron42 1 Q.1) := by
            simp only [kron42_mul, mul_one, Matrix.mul_assoc]
      _ = kron42 1 (Q.1ᴴ * (P.1ᴴ * D'.1 * P.1) * Q.1) := by
            rw [hD'_eq]; simp only [kron42_mul, mul_one, Matrix.mul_assoc]
      _ = kron42 1 su2D.1 := by rw [hP, hQD]
  have hV₂W_conj : V₂ * kron42 1 su2W.1 * V₂ᴴ = kron42 1 su2W.1 := by
    simp only [V₂, B₀, Submonoid.coe_mul, Matrix.conjTranspose_mul, kron42_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    calc kron42 1 (Q.1ᴴ * P.1ᴴ) * V.1 * kron42 1 su2W.1 * (V.1ᴴ * kron42 1 (P.1 * Q.1))
        = kron42 1 Q.1ᴴ * kron42 1 P.1ᴴ * (V.1 * kron42 1 su2W.1 * V.1ᴴ) * (kron42 1 P.1 * kron42 1 Q.1) := by
            simp only [kron42_mul, mul_one, Matrix.mul_assoc]
      _ = kron42 1 (Q.1ᴴ * W'.1 * Q.1) := by
            rw [hW₀]; simp only [kron42_mul, mul_one, Matrix.mul_assoc, W']
      _ = kron42 1 su2W.1 := by rw [hQW]
  have hV₂D : V₂ * kron42 1 su2D.1 = kron42 1 su2D.1 * V₂ := by
    calc V₂ * kron42 1 su2D.1
        = V₂ * kron42 1 su2D.1 * (V₂ᴴ * V₂) := by rw [hV₂_unit, Matrix.mul_one]
      _ = (V₂ * kron42 1 su2D.1 * V₂ᴴ) * V₂ := by simp only [Matrix.mul_assoc]
      _ = kron42 1 su2D.1 * V₂ := by rw [hV₂D_conj]
  have hV₂W : V₂ * kron42 1 su2W.1 = kron42 1 su2W.1 * V₂ := by
    calc V₂ * kron42 1 su2W.1
        = V₂ * kron42 1 su2W.1 * (V₂ᴴ * V₂) := by rw [hV₂_unit, Matrix.mul_one]
      _ = (V₂ * kron42 1 su2W.1 * V₂ᴴ) * V₂ := by simp only [Matrix.mul_assoc]
      _ = kron42 1 su2W.1 * V₂ := by rw [hV₂W_conj]
  have hV₂_kron := commutes_kron_su2D_su2W hV₂D hV₂W
  let A₀mat : Matrix (Fin 4) (Fin 4) ℂ := fun i₁ i₂ => V₂ (i₁, 0) (i₂, 0)
  have hA₀_mem : A₀mat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change A₀matᴴ * A₀mat = 1
    have h1 : (kron42 A₀mat 1)ᴴ * kron42 A₀mat 1 = 1 := by
      rw [← hV₂_kron]
      exact hV₂_unit
    rw [kron42_conjTranspose, Matrix.conjTranspose_one, kron42_mul, mul_one] at h1
    ext i₁ i₂
    have := congr_fun (congr_fun h1 (i₁, 0)) (i₂, 0)
    simpa [kron42, A₀mat, Matrix.one_apply] using this
  refine ⟨⟨A₀mat, hA₀_mem⟩, B₀, ?_⟩
  calc V.1 = kron42 1 1 * V.1 := by rw [kron42_one, Matrix.one_mul]
    _ = (kron42 1 B₀.1 * kron42 1 B₀.1ᴴ) * V.1 := by rw [kron42_mul, mul_one, unitary_mul_conjTranspose B₀]
    _ = kron42 1 B₀.1 * V₂ := by rw [Matrix.mul_assoc]
    _ = kron42 1 B₀.1 * kron42 A₀mat 1 := by rw [hV₂_kron]
    _ = kron42 A₀mat B₀.1 := by rw [kron42_mul, one_mul, mul_one]

private lemma kron42_eq_one_right {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ)
    {A' : Matrix.specialUnitaryGroup (Fin 4) ℂ}
    {B' : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (heq : kron42 X 1 = kron42 A'.1 B'.1) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ A'.1 = s • X := by
  have hX_ne : ∃ i₁ i₂, X i₁ i₂ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : X = 0 := by ext i j; exact h i j
    have hdet : X.det = 1 := hX.2
    rw [h0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  obtain ⟨i₁, i₂, hXi⟩ := hX_ne
  have hA0 : A'.1 i₁ i₂ * B'.1 0 0 = X i₁ i₂ := by
    have := congr_fun (congr_fun heq (i₁, 0)) (i₂, 0)
    simpa [kron42] using this.symm
  have hA_ne : A'.1 i₁ i₂ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hA0; exact hXi hA0.symm
  set b := B'.1 0 0
  have hB : B'.1 = b • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext j₁ j₂
    have hij := congr_fun (congr_fun heq (i₁, j₁)) (i₂, j₂)
    simp only [kron42, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte, mul_one] at hij ⊢
      exact mul_left_cancel₀ hA_ne (hij.symm.trans hA0.symm)
    · simp only [hj, ↓reduceIte, mul_zero] at hij ⊢
      exact (mul_eq_zero.mp hij.symm).resolve_left hA_ne
  have hdetB : B'.1.det = 1 := B'.2.2
  rw [hB, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdetB
  have hb_pm : b = 1 ∨ b = -1 := sq_eq_one_iff.mp hdetB
  refine ⟨b, hb_pm, ?_⟩
  ext k₁ k₂
  have hk := congr_fun (congr_fun heq (k₁, 0)) (k₂, 0)
  simp only [kron42, Matrix.one_apply_eq, mul_one, Matrix.smul_apply, smul_eq_mul] at hk ⊢
  change X k₁ k₂ = A'.1 k₁ k₂ * b at hk
  rcases hb_pm with hb1 | hb1
  · rw [hb1, mul_one] at hk; rw [hb1, one_mul]; exact hk.symm
  · rw [hb1] at hk ⊢; linear_combination hk

private lemma rhoU_normalizes (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (B C : Matrix.unitaryGroup (Fin 2) ℂ) (h : Matrix.unitaryGroup Idx ℂ) :
    rhoU ⟨A.1, A.2.1⟩ B C * h * (rhoU ⟨A.1, A.2.1⟩ B C)⁻¹ ∈ HSet ↔ h ∈ HSet := by
  have hfwd : ∀ (A' : Matrix.specialUnitaryGroup (Fin 4) ℂ)
      (B' C' : Matrix.unitaryGroup (Fin 2) ℂ) (k : Matrix.unitaryGroup Idx ℂ),
      k ∈ HSet → rhoU ⟨A'.1, A'.2.1⟩ B' C' * k * (rhoU ⟨A'.1, A'.2.1⟩ B' C')⁻¹ ∈ HSet := by
    intro A' B' C' k ⟨Ak, Bk, Ck, hk⟩
    refine ⟨⟨A'.1 * Ak.1 * A'.1ᴴ, conj_mem_specialUnitaryGroup ⟨A'.1, A'.2.1⟩ Ak⟩,
            ⟨B'.1 * Bk.1 * B'.1ᴴ, conj_mem_specialUnitaryGroup B' Bk⟩,
            ⟨C'.1 * Ck.1 * C'.1ᴴ, conj_mem_specialUnitaryGroup C' Ck⟩, ?_⟩
    change rhoMat A'.1 B'.1 C'.1 * k.1 * (rhoMat A'.1 B'.1 C'.1)ᴴ = _
    rw [hk, rhoMat_conjTranspose, rhoMat_mul, rhoMat_mul]
  constructor
  · intro hmem
    have hinv := hfwd A⁻¹ B⁻¹ C⁻¹ (rhoU ⟨A.1, A.2.1⟩ B C * h * (rhoU ⟨A.1, A.2.1⟩ B C)⁻¹) hmem
    have hUinv : rhoU ⟨(A⁻¹).1, (A⁻¹).2.1⟩ B⁻¹ C⁻¹ = (rhoU ⟨A.1, A.2.1⟩ B C)⁻¹ := by
      apply Subtype.ext
      change rhoMat (A⁻¹).1 B.1ᴴ C.1ᴴ = (rhoMat A.1 B.1 C.1)ᴴ
      have hAinv : (A⁻¹).1 = A.1ᴴ := rfl
      rw [hAinv, rhoMat_conjTranspose]
    rw [hUinv] at hinv
    have hsimp : (rhoU ⟨A.1, A.2.1⟩ B C)⁻¹ * (rhoU ⟨A.1, A.2.1⟩ B C * h * (rhoU ⟨A.1, A.2.1⟩ B C)⁻¹) *
        ((rhoU ⟨A.1, A.2.1⟩ B C)⁻¹)⁻¹ = h := by group
    rwa [hsimp] at hinv
  · exact hfwd A B C h

private lemma swapU_normalizes (h : Matrix.unitaryGroup Idx ℂ) :
    swapU * h * swapU⁻¹ ∈ HSet ↔ h ∈ HSet := by
  have hfwd : ∀ k : Matrix.unitaryGroup Idx ℂ, k ∈ HSet → swapU * k * swapU⁻¹ ∈ HSet := by
    intro k ⟨Ak, Bk, Ck, hk⟩
    refine ⟨⟨Ak.1.map star, map_star_specialUnitary Ak⟩, Ck, Bk, ?_⟩
    change swapMat * k.1 * swapMatᴴ = _
    rw [swapMat_conjTranspose, hk, swapMat_conj_rhoMat]
  have hswap_inv : swapU⁻¹ = swapU := by
    apply Subtype.ext
    exact swapMat_conjTranspose
  constructor
  · intro hmem
    have h2 := hfwd (swapU * h * swapU⁻¹) hmem
    have hmul : swapU * (swapU * h * swapU⁻¹) * swapU⁻¹ = h := by
      rw [hswap_inv]
      apply Subtype.ext
      change swapMat * (swapMat * h.1 * swapMat) * swapMat = h.1
      calc swapMat * (swapMat * h.1 * swapMat) * swapMat
          = (swapMat * swapMat) * h.1 * (swapMat * swapMat) := by simp only [Matrix.mul_assoc]
        _ = h.1 := by rw [swapMat_mul_self, Matrix.one_mul, Matrix.mul_one]
    rwa [hmul] at h2
  · exact hfwd h

private lemma normalizer_block_diag (U : Matrix.unitaryGroup Idx ℂ)
    (hU : ∀ h : Matrix.unitaryGroup Idx ℂ, U * h * U⁻¹ ∈ HSet ↔ h ∈ HSet)
    (hblock : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ i₁ i₂ j₁ j₂, U.1 (s₁, i₁, j₁) (s₂, i₂, j₂) = 0) :
    ∃ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ) (B C : Matrix.unitaryGroup (Fin 2) ℂ),
      U.1 = rhoMat A.1 B.1 C.1 := by
  let U₀mat : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
    fun (i₁, j₁) (i₂, j₂) => U.1 (0, i₁, j₁) (0, i₂, j₂)
  let U₁mat : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
    fun (i₁, j₁) (i₂, j₂) => U.1 (1, i₁, j₁) (1, i₂, j₂)
  have hU₀_mem : U₀mat ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change U₀matᴴ * U₀mat = 1
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have h := congr_fun (congr_fun (unitary_conjTranspose_mul U) (0, i₁, j₁)) (0, i₂, j₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.sum_prod_type] at h ⊢
    rw [Finset.sum_eq_single 0] at h
    · simpa [U₀mat] using h
    · intro s _ hs; simp [hblock s 0 hs]
    · intro h'; exact absurd (Finset.mem_univ 0) h'
  have hU₁_mem : U₁mat ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change U₁matᴴ * U₁mat = 1
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have h := congr_fun (congr_fun (unitary_conjTranspose_mul U) (1, i₁, j₁)) (1, i₂, j₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.sum_prod_type] at h ⊢
    rw [Finset.sum_eq_single 1] at h
    · simpa [U₁mat] using h
    · intro s _ hs; simp [hblock s 1 hs]
    · intro h'; exact absurd (Finset.mem_univ 1) h'
  let U₀ : Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := ⟨U₀mat, hU₀_mem⟩
  let U₁ : Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := ⟨U₁mat, hU₁_mem⟩
  have hconj_blocks : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
      (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∃ (A' : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B' C' : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        U₀.1 * kron42 A.1 B.1 * U₀.1ᴴ = kron42 A'.1 B'.1 ∧
        U₁.1 * kron42 (A.1.map star) C.1 * U₁.1ᴴ = kron42 (A'.1.map star) C'.1 := by
    intro A B C
    have hmem : U * rhoU ⟨A.1, A.2.1⟩ ⟨B.1, B.2.1⟩ ⟨C.1, C.2.1⟩ * U⁻¹ ∈ HSet :=
      (hU _).mpr (rhoU_mem_HSet A B C)
    obtain ⟨A', B', C', hEq⟩ := hmem
    refine ⟨A', B', C', ?_, ?_⟩
    · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have h := congr_fun (congr_fun hEq (0, i₁, j₁)) (0, i₂, j₂)
      change (U.1 * rhoMat A.1 B.1 C.1 * U.1ᴴ) (0, i₁, j₁) (0, i₂, j₂) = _ at h
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rhoMat, kron42,
        Fintype.sum_prod_type, Fin.sum_univ_two] at h ⊢
      have hb01 : ∀ i j, U.1 (0, i₁, j₁) (1, i, j) = 0 := fun i j => hblock 0 1 (by decide) i₁ i j₁ j
      have hb01' : ∀ i j, U.1 (0, i₂, j₂) (1, i, j) = 0 := fun i j => hblock 0 1 (by decide) i₂ i j₂ j
      simpa [U₀, U₀mat, hb01, hb01'] using h
    · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have h := congr_fun (congr_fun hEq (1, i₁, j₁)) (1, i₂, j₂)
      change (U.1 * rhoMat A.1 B.1 C.1 * U.1ᴴ) (1, i₁, j₁) (1, i₂, j₂) = _ at h
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rhoMat, kron42,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.map_apply] at h ⊢
      have hb10 : ∀ i j, U.1 (1, i₁, j₁) (0, i, j) = 0 := fun i j => hblock 1 0 (by decide) i₁ i j₁ j
      have hb10' : ∀ i j, U.1 (1, i₂, j₂) (0, i, j) = 0 := fun i j => hblock 1 0 (by decide) i₂ i j₂ j
      simpa [U₁, U₁mat, hb10, hb10'] using h
  -- Step 2b: Factor U₀ = A₀ ⊗ B₀ and U₁ = A₁ ⊗ C₀
  have hU0_norm : ∀ B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ B'' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        U₀.1 * kron42 1 B.1 * U₀.1ᴴ = kron42 1 B''.1 := by
    intro B
    obtain ⟨A', B', C', h0, h1⟩ := hconj_blocks 1 B 1
    have h1map : (1 : Matrix (Fin 4) (Fin 4) ℂ).map star = 1 := by
      ext i j; simp [Matrix.one_apply]
    simp only [OneMemClass.coe_one, h1map, kron42_one, Matrix.mul_one,
      unitary_mul_conjTranspose U₁] at h1
    have h1' : kron42 (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 = kron42 (A'.1.map star) C'.1 := by
      rw [kron42_one]; exact h1
    obtain ⟨s, hs, hA'bar⟩ := kron42_eq_one_right (1 : Matrix.specialUnitaryGroup (Fin 4) ℂ).2
      (A' := ⟨A'.1.map star, map_star_specialUnitary A'⟩) (B' := C') h1'
    have hA' : A'.1 = s • 1 := by
      have hstar_s : star s = s := by rcases hs with rfl | rfl <;> simp
      ext i j
      have := congr_arg star (congr_fun (congr_fun hA'bar i) j)
      by_cases hij : i = j <;> simpa [hij, hstar_s, Matrix.one_apply] using this
    refine ⟨⟨s • B'.1, ?_⟩, ?_⟩
    · refine ⟨smul_mem_unitaryGroup (by rcases hs with rfl | rfl <;> simp) ⟨B'.1, B'.2.1⟩, ?_⟩
      change (s • B'.1).det = 1
      have hdetB' : B'.1.det = 1 := B'.2.2
      rw [Matrix.det_smul, Fintype.card_fin, hdetB', mul_one]
      rcases hs with rfl | rfl <;> norm_num
    · simp only [OneMemClass.coe_one] at h0
      change U₀.1 * kron42 1 B.1 * U₀.1ᴴ = kron42 1 (s • B'.1)
      rw [h0, hA']
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [kron42]; ring
  have hU1_norm : ∀ C : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ C'' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        U₁.1 * kron42 1 C.1 * U₁.1ᴴ = kron42 1 C''.1 := by
    intro C
    obtain ⟨A', B', C', h0, h1⟩ := hconj_blocks 1 1 C
    have h1map : (1 : Matrix (Fin 4) (Fin 4) ℂ).map star = 1 := by
      ext i j; simp [Matrix.one_apply]
    simp only [OneMemClass.coe_one, kron42_one, Matrix.mul_one,
      unitary_mul_conjTranspose U₀] at h0
    have h0' : kron42 (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 = kron42 A'.1 B'.1 := by
      rw [kron42_one]; exact h0
    obtain ⟨s, hs, hA'⟩ := kron42_eq_one_right (1 : Matrix.specialUnitaryGroup (Fin 4) ℂ).2 h0'
    have hA'bar : A'.1.map star = s • 1 := by
      have hstar_s : star s = s := by rcases hs with rfl | rfl <;> simp
      ext i j
      have := congr_arg star (congr_fun (congr_fun hA' i) j)
      by_cases hij : i = j <;> simpa [hij, hstar_s, Matrix.one_apply] using this
    rw [show (1 : Matrix.specialUnitaryGroup (Fin 4) ℂ).1.map star = 1 from h1map] at h1
    refine ⟨⟨s • C'.1, ?_⟩, ?_⟩
    · refine ⟨smul_mem_unitaryGroup (by rcases hs with rfl | rfl <;> simp) ⟨C'.1, C'.2.1⟩, ?_⟩
      change (s • C'.1).det = 1
      have hdetC' : C'.1.det = 1 := C'.2.2
      rw [Matrix.det_smul, Fintype.card_fin, hdetC', mul_one]
      rcases hs with rfl | rfl <;> norm_num
    · change U₁.1 * kron42 1 C.1 * U₁.1ᴴ = kron42 1 (s • C'.1)
      rw [h1, hA'bar]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [kron42]; ring
  obtain ⟨A₀, B₀, hU₀_fac⟩ := factor_block U₀ hU0_norm
  obtain ⟨A₁, C₀, hU₁_fac⟩ := factor_block U₁ hU1_norm
  -- Step 2c: K = A₀barᴴ * A₁ commutes with all squares in SU(4)
  let A₀bar : Matrix.unitaryGroup (Fin 4) ℂ := ⟨A₀.1.map star, map_star_unitary A₀⟩
  let K : Matrix.unitaryGroup (Fin 4) ℂ := A₀bar⁻¹ * A₁
  have hK_comm_sq : ∀ X : Matrix.specialUnitaryGroup (Fin 4) ℂ,
      K.1 * (X.1 * X.1) = (X.1 * X.1) * K.1 := by
    intro X
    let Xbar : Matrix.specialUnitaryGroup (Fin 4) ℂ := ⟨X.1.map star, map_star_specialUnitary X⟩
    obtain ⟨A', B', C', h0, h1⟩ := hconj_blocks Xbar 1 1
    simp only [OneMemClass.coe_one] at h0 h1
    rw [hU₀_fac, kron42_conjTranspose, kron42_mul, kron42_mul, mul_one,
      unitary_mul_conjTranspose B₀] at h0
    rw [hU₁_fac, kron42_conjTranspose, kron42_mul, kron42_mul, mul_one,
      unitary_mul_conjTranspose C₀] at h1
    have hXbarbar : Xbar.1.map star = X.1 := by ext i j; simp [Xbar]
    rw [hXbarbar] at h1
    obtain ⟨s₀, hs₀, hA'0⟩ := kron42_eq_one_right (conj_mem_specialUnitaryGroup A₀ Xbar) h0
    obtain ⟨s₁, hs₁, hA'1⟩ := kron42_eq_one_right (conj_mem_specialUnitaryGroup A₁ X)
      (A' := ⟨A'.1.map star, map_star_specialUnitary A'⟩) (B' := C') h1
    have hA'0bar : A'.1.map star = s₀ • (A₀bar.1 * X.1 * A₀bar.1ᴴ) := by
      have hstar_s₀ : star s₀ = s₀ := by rcases hs₀ with rfl | rfl <;> simp
      ext i j
      have := congr_arg star (congr_fun (congr_fun hA'0 i) j)
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul', hstar_s₀, Matrix.map_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, A₀bar, Xbar] at this ⊢
      convert this using 2
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_star]
    have hconj_pm : A₁.1 * X.1 * A₁.1ᴴ = (s₁ * s₀) • (A₀bar.1 * X.1 * A₀bar.1ᴴ) := by
      have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> simp
      change A'.1.map star = s₁ • (A₁.1 * X.1 * A₁.1ᴴ) at hA'1
      have h := congr_arg (s₁ • ·) hA'1
      rw [smul_smul, hs₁_sq, one_smul, hA'0bar, smul_smul] at h
      exact h.symm
    have hKX : K.1 * X.1 * K.1ᴴ = (s₁ * s₀) • X.1 := by
      change A₀bar.1ᴴ * A₁.1 * X.1 * (A₀bar.1ᴴ * A₁.1)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc A₀bar.1ᴴ * A₁.1 * X.1 * (A₁.1ᴴ * A₀bar.1)
          = A₀bar.1ᴴ * (A₁.1 * X.1 * A₁.1ᴴ) * A₀bar.1 := by simp only [Matrix.mul_assoc]
        _ = A₀bar.1ᴴ * ((s₁ * s₀) • (A₀bar.1 * X.1 * A₀bar.1ᴴ)) * A₀bar.1 := by rw [hconj_pm]
        _ = (s₁ * s₀) • ((A₀bar.1ᴴ * A₀bar.1) * X.1 * (A₀bar.1ᴴ * A₀bar.1)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (s₁ * s₀) • X.1 := by rw [unitary_conjTranspose_mul A₀bar, Matrix.one_mul, Matrix.mul_one]
    have hsq_sign : (s₁ * s₀) * (s₁ * s₀) = 1 := by
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> norm_num
    have hKX2 : K.1 * (X.1 * X.1) * K.1ᴴ = X.1 * X.1 := by
      calc K.1 * (X.1 * X.1) * K.1ᴴ
          = K.1 * X.1 * (K.1ᴴ * K.1) * X.1 * K.1ᴴ := by
              rw [unitary_conjTranspose_mul K, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (K.1 * X.1 * K.1ᴴ) * (K.1 * X.1 * K.1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = ((s₁ * s₀) • X.1) * ((s₁ * s₀) • X.1) := by rw [hKX]
        _ = ((s₁ * s₀) * (s₁ * s₀)) • (X.1 * X.1) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = X.1 * X.1 := by rw [hsq_sign, one_smul]
    calc K.1 * (X.1 * X.1)
        = K.1 * (X.1 * X.1) * (K.1ᴴ * K.1) := by rw [unitary_conjTranspose_mul K, Matrix.mul_one]
      _ = (K.1 * (X.1 * X.1) * K.1ᴴ) * K.1 := by simp only [Matrix.mul_assoc]
      _ = (X.1 * X.1) * K.1 := by rw [hKX2]
  have hK_scal := commutes_su4_squares_scalar hK_comm_sq
  set lam : ℂ := K.1 0 0
  have hlam_norm : ‖lam‖ = 1 := by
    have h00 := congr_fun (congr_fun (unitary_conjTranspose_mul K) 0) 0
    rw [hK_scal, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.one_mul] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact (norm_eq_one_iff_star_mul_self lam).mpr h00
  have hA₁_eq : A₁.1 = lam • A₀bar.1 := by
    calc A₁.1 = (A₀bar.1 * A₀bar.1ᴴ) * A₁.1 := by rw [unitary_mul_conjTranspose A₀bar, Matrix.one_mul]
      _ = A₀bar.1 * K.1 := by rw [Matrix.mul_assoc]; rfl
      _ = A₀bar.1 * (lam • 1) := by rw [hK_scal]
      _ = lam • A₀bar.1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  -- Step 2d: Rescale A₀ to SU(4) via 4th root of det A₀
  set d : ℂ := A₀.1.det
  have hd_norm : ‖d‖ = 1 := by
    have h1 : star d * d = 1 := by
      have : A₀.1ᴴ.det * A₀.1.det = 1 := by
        rw [← Matrix.det_mul, unitary_conjTranspose_mul A₀, Matrix.det_one]
      simpa [d, Matrix.det_conjTranspose] using this
    exact (norm_eq_one_iff_star_mul_self d).mpr h1
  set ω : ℂ := Complex.exp (Complex.I * ((Complex.arg d / 4 : ℝ) : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_ne : ω ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hω_norm; exact zero_ne_one hω_norm
  have hω4 : ω ^ 4 = d := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : ((4 : ℕ) : ℂ) * (Complex.I * ((Complex.arg d / 4 : ℝ) : ℂ)) = (Complex.arg d : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have hpol := Complex.norm_mul_exp_arg_mul_I d
    rw [hd_norm, Complex.ofReal_one, one_mul] at hpol
    exact hpol
  have hωinv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
  let A : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
    ⟨ω⁻¹ • A₀.1, by
      refine ⟨smul_mem_unitaryGroup hωinv_norm A₀, ?_⟩
      change (ω⁻¹ • A₀.1).det = 1
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hω4, inv_mul_cancel₀]
      intro h0; rw [h0, norm_zero] at hd_norm; exact zero_ne_one hd_norm⟩
  let B : Matrix.unitaryGroup (Fin 2) ℂ := ⟨ω • B₀.1, smul_mem_unitaryGroup hω_norm B₀⟩
  have hstar_ωlam_norm : ‖star ω * lam‖ = 1 := by
    rw [norm_mul, norm_star, hω_norm, hlam_norm, mul_one]
  let C : Matrix.unitaryGroup (Fin 2) ℂ := ⟨(star ω * lam) • C₀.1, smul_mem_unitaryGroup hstar_ωlam_norm C₀⟩
  refine ⟨A, B, C, ?_⟩
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    fin_cases s₁
    · have h0 := congr_fun (congr_fun hU₀_fac (i₁, j₁)) (i₂, j₂)
      change U₀.1 (i₁, j₁) (i₂, j₂) = _
      rw [h0]
      simp only [kron42, rhoMat, ↓reduceIte, A, B, Matrix.smul_apply, smul_eq_mul]
      calc A₀.1 i₁ i₂ * B₀.1 j₁ j₂
          = (ω⁻¹ * ω) * (A₀.1 i₁ i₂ * B₀.1 j₁ j₂) := by rw [inv_mul_cancel₀ hω_ne, one_mul]
        _ = ω⁻¹ * A₀.1 i₁ i₂ * (ω * B₀.1 j₁ j₂) := by ring
    · have h1 := congr_fun (congr_fun hU₁_fac (i₁, j₁)) (i₂, j₂)
      change U₁.1 (i₁, j₁) (i₂, j₂) = _
      rw [h1, hA₁_eq]
      have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
      simp only [kron42, rhoMat, ↓reduceIte, h10, A, C, A₀bar, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, star_mul']
      have hstar_inv : star ω⁻¹ * star ω = 1 := by
        rw [← star_mul', inv_mul_cancel₀ hω_ne, star_one]
      calc lam * star (A₀.1 i₁ i₂) * C₀.1 j₁ j₂
          = (star ω⁻¹ * star ω) * (lam * star (A₀.1 i₁ i₂) * C₀.1 j₁ j₂) := by rw [hstar_inv, one_mul]
        _ = star ω⁻¹ * star (A₀.1 i₁ i₂) * (star ω * lam * C₀.1 j₁ j₂) := by ring
  · simp [rhoMat, hs, hblock s₁ s₂ hs]

private lemma part2_normalizer (U : Matrix.unitaryGroup Idx ℂ) :
    (∀ h : Matrix.unitaryGroup Idx ℂ, U * h * U⁻¹ ∈ HSet ↔ h ∈ HSet) ↔
      ∃ (swap : Bool) (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.unitaryGroup (Fin 2) ℂ),
        U.1 = (if swap then swapMat else 1) * rhoMat A.1 B.1 C.1 := by
  constructor
  · intro hU
    -- Step 2a: J = rhoU 1 (-1) 1 is central in HSet, so U * J * U⁻¹ is central in HSet
    let J : Matrix.unitaryGroup Idx ℂ := rhoU 1 ⟨su2Neg.1, su2Neg.2.1⟩ 1
    have hJ_val : J.1 = blockScalar (-1) 1 := by
      rw [blockScalar_eq_rhoMat]
      change rhoMat 1 su2Neg.1 1 = _
      congr 1
      · ext i j; simp [su2Neg]
      · ext i j; simp
    have hJ_cent : ∀ h ∈ HSet, J * h = h * J := by
      rw [part1_centralizer]
      exact ⟨-1, 1, by norm_num, by norm_num, hJ_val⟩
    have hUJU_cent : ∀ h' ∈ HSet, (U * J * U⁻¹) * h' = h' * (U * J * U⁻¹) := by
      intro h' hh'
      have hh : U⁻¹ * h' * U ∈ HSet := by
        rw [← hU]
        simpa [mul_assoc] using hh'
      have hc := hJ_cent (U⁻¹ * h' * U) hh
      calc (U * J * U⁻¹) * h'
          = U * (J * (U⁻¹ * h' * U)) * U⁻¹ := by group
        _ = U * ((U⁻¹ * h' * U) * J) * U⁻¹ := by rw [hc]
        _ = h' * (U * J * U⁻¹) := by group
    obtain ⟨z₁, z₂, _, _, hUJU_val⟩ := (part1_centralizer (U * J * U⁻¹)).mp hUJU_cent
    have hJ_sq : J * J = 1 := by
      apply Subtype.ext
      change J.1 * J.1 = 1
      rw [hJ_val, blockScalar_eq_rhoMat, rhoMat_mul, ← rhoMat_one]
      congr 1 <;> simp
    have hUJU_sq : (U * J * U⁻¹) * (U * J * U⁻¹) = 1 := by
      calc (U * J * U⁻¹) * (U * J * U⁻¹)
          = U * (J * J) * U⁻¹ := by group
        _ = 1 := by rw [hJ_sq, mul_one, mul_inv_cancel]
    have hz₁_sq : z₁ * z₁ = 1 := by
      have h := congr_fun (congr_fun (congr_arg Subtype.val hUJU_sq) (0, 0, 0)) (0, 0, 0)
      change ((U * J * U⁻¹).1 * (U * J * U⁻¹).1) (0, 0, 0) (0, 0, 0) = 1 at h
      rw [hUJU_val, blockScalar_eq_rhoMat, rhoMat_mul] at h
      simpa [rhoMat] using h
    have hz₂_sq : z₂ * z₂ = 1 := by
      have h := congr_fun (congr_fun (congr_arg Subtype.val hUJU_sq) (1, 0, 0)) (1, 0, 0)
      change ((U * J * U⁻¹).1 * (U * J * U⁻¹).1) (1, 0, 0) (1, 0, 0) = 1 at h
      rw [hUJU_val, blockScalar_eq_rhoMat, rhoMat_mul] at h
      simpa [rhoMat] using h
    have hz₁_pm : z₁ = 1 ∨ z₁ = -1 := sq_eq_one_iff.mp (by simpa [sq] using hz₁_sq)
    have hz₂_pm : z₂ = 1 ∨ z₂ = -1 := sq_eq_one_iff.mp (by simpa [sq] using hz₂_sq)
    have hne_one : ¬(z₁ = 1 ∧ z₂ = 1) := by
      rintro ⟨rfl, rfl⟩
      have h1 : U * J * U⁻¹ = 1 := by
        apply Subtype.ext
        rw [hUJU_val, blockScalar_eq_rhoMat]
        simpa using rhoMat_one
      have hJ1 : J = 1 := by
        calc J = U⁻¹ * (U * J * U⁻¹) * U := by group
          _ = 1 := by rw [h1, mul_one, inv_mul_cancel]
      have h0 := congr_fun (congr_fun (congr_arg Subtype.val hJ1) (0, 0, 0)) (0, 0, 0)
      rw [hJ_val] at h0
      simp [blockScalar] at h0
      norm_num at h0
    have hne_neg : ¬(z₁ = -1 ∧ z₂ = -1) := by
      rintro ⟨rfl, rfl⟩
      have h1 : (U * J * U⁻¹).1 = -1 := by
        rw [hUJU_val]
        ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
        simp only [blockScalar, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
        split_ifs <;> simp_all
      have hJ1 : J.1 = -1 := by
        calc J.1 = U.1ᴴ * (U * J * U⁻¹).1 * U.1 := by
              change J.1 = U.1ᴴ * (U.1 * J.1 * U.1ᴴ) * U.1
              simp only [Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
              rw [← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]
          _ = -1 := by rw [h1, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, unitary_conjTranspose_mul U]
      have h0 := congr_fun (congr_fun hJ1 (1, 0, 0)) (1, 0, 0)
      rw [hJ_val] at h0
      simp [blockScalar] at h0
      norm_num at h0
    rcases hz₁_pm with rfl | rfl <;> rcases hz₂_pm with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hne_one
    · -- Case z₁ = 1, z₂ = -1: swapU * U commutes with J
      let U' : Matrix.unitaryGroup Idx ℂ := swapU * U
      have hU'_norm : ∀ h : Matrix.unitaryGroup Idx ℂ, U' * h * U'⁻¹ ∈ HSet ↔ h ∈ HSet := by
        intro h
        have : U' * h * U'⁻¹ = swapU * (U * h * U⁻¹) * swapU⁻¹ := by
          simp [U', mul_assoc]
        rw [this, swapU_normalizes, hU]
      have hU'_commJ : U'.1 * blockScalar (-1) 1 = blockScalar (-1) 1 * U'.1 := by
        have hswap_bs : swapMat * blockScalar 1 (-1) = blockScalar (-1) 1 * swapMat := by
          ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
          rw [swapMat_mul_left, swapMat_mul_right]
          simp only [blockScalar]
          fin_cases s₁ <;> fin_cases s₂ <;> simp
        calc U'.1 * blockScalar (-1) 1
            = swapMat * (U.1 * J.1) := by rw [← hJ_val]; exact Matrix.mul_assoc _ _ _
          _ = swapMat * ((U * J * U⁻¹).1 * U.1) := by
              congr 1
              change U.1 * J.1 = U.1 * J.1 * U.1ᴴ * U.1
              rw [Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
          _ = (swapMat * blockScalar 1 (-1)) * U.1 := by rw [hUJU_val, Matrix.mul_assoc]
          _ = blockScalar (-1) 1 * U'.1 := by rw [hswap_bs, Matrix.mul_assoc]; rfl
      obtain ⟨A, B, C, hU'_eq⟩ := normalizer_block_diag U' hU'_norm
        (fun s₁ s₂ hs => commutes_blockScalar_neg1_1 hU'_commJ hs)
      refine ⟨true, A, B, C, ?_⟩
      simp only [↓reduceIte]
      calc U.1 = (swapMat * swapMat) * U.1 := by rw [swapMat_mul_self, Matrix.one_mul]
        _ = swapMat * U'.1 := Matrix.mul_assoc _ _ _
        _ = swapMat * rhoMat A.1 B.1 C.1 := by rw [hU'_eq]
    · -- Case z₁ = -1, z₂ = 1: U commutes with J
      have hU_commJ : U.1 * blockScalar (-1) 1 = blockScalar (-1) 1 * U.1 := by
        calc U.1 * blockScalar (-1) 1
            = (U * J * U⁻¹).1 * U.1 := by
              rw [← hJ_val]
              change U.1 * J.1 = U.1 * J.1 * U.1ᴴ * U.1
              rw [Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
          _ = blockScalar (-1) 1 * U.1 := by rw [hUJU_val]
      obtain ⟨A, B, C, hU_eq⟩ := normalizer_block_diag U hU
        (fun s₁ s₂ hs => commutes_blockScalar_neg1_1 hU_commJ hs)
      refine ⟨false, A, B, C, ?_⟩
      simp [hU_eq]
    · exact absurd ⟨rfl, rfl⟩ hne_neg
  · rintro ⟨swap, A, B, C, hU⟩ h
    cases swap
    · have hUeq : U = rhoU ⟨A.1, A.2.1⟩ B C := by
        apply Subtype.ext
        change U.1 = rhoMat A.1 B.1 C.1
        simpa using hU
      rw [hUeq]
      exact rhoU_normalizes A B C h
    · have hUeq : U = swapU * rhoU ⟨A.1, A.2.1⟩ B C := by
        apply Subtype.ext
        change U.1 = swapMat * rhoMat A.1 B.1 C.1
        simpa using hU
      rw [hUeq]
      have : (swapU * rhoU ⟨A.1, A.2.1⟩ B C) * h * (swapU * rhoU ⟨A.1, A.2.1⟩ B C)⁻¹ =
          swapU * (rhoU ⟨A.1, A.2.1⟩ B C * h * (rhoU ⟨A.1, A.2.1⟩ B C)⁻¹) * swapU⁻¹ := by
        group
      rw [this, swapU_normalizes, rhoU_normalizes]

end OMA.S_mo_384647_Proof

theorem OMA.solution : type_of% @OMA.S_mo_384647.main :=
  ⟨OMA.S_mo_384647_Proof.part1_centralizer,
   OMA.S_mo_384647_Proof.part2_normalizer,
   OMA.S_mo_384647_Proof.part3_kernel⟩
