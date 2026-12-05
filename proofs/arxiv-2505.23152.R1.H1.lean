import OMAReductions.R_arxiv_2505_23152_R1

/-!
# Proof of `arxiv-2505.23152.R1.H1`

Relates the expected squared norm of random-permutation coordinate descent sweeps to the
iterated symmetric covariance operator `C` via `CFC.sqrt A` conjugation and spectral analysis.
-/

-- Step arxiv-2505.23152.R1.H1: hypothesis H1 of reduction arxiv-2505.23152.R1
-- Credit: @go6602

namespace OMA.P_arxiv_2505_23152_R1_H1

open Filter Matrix
open scoped BigOperators Kronecker MatrixOrder Topology RealInnerProductSpace

private def sweepStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    Fin n → ℝ :=
  Function.update v i (v i - (A *ᵥ v) i)

private def sweep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (List.ofFn fun i => p i).foldl (sweepStep A) y

private def squaredNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

private noncomputable def Pmat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let u := CFC.sqrt A *ᵥ Pi.single i 1
  1 - vecMulVec u u

private noncomputable def Tmat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn fun i => Pmat A (p i)).reverse.prod

private noncomputable def Cmat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, Tmat A p ⊗ₖ Tmat A p

private def vecProd {n : ℕ} (z : Fin n → ℝ) : Fin n × Fin n → ℝ :=
  fun ij => z ij.1 * z ij.2

private def toMat {n : ℕ} (v : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v (i, j)

private def revPermFin (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private def snocEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun f := (Fin.init f, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := Prod.ext (by simp) (by simp)

private lemma list_ofFn_snoc {α : Type*} {k : ℕ} (g : Fin k → α) (a : α) :
    List.ofFn (Fin.snoc g a) = List.ofFn g ++ [a] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hik : i < k + 1 := by simpa using hi1
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
  split_ifs with h
  · have : (⟨i, hik⟩ : Fin (k + 1)) = (⟨i, h⟩ : Fin k).castSucc := rfl
    rw [this, Fin.snoc_castSucc]
  · have hi_eq : i = k := by omega
    have : (⟨i, hik⟩ : Fin (k + 1)) = Fin.last k := by ext; exact hi_eq
    rw [this, Fin.snoc_last]

private lemma list_ofFn_rev_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn fun i : Fin n => f (Fin.rev i)).reverse = List.ofFn f := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hin : i < n := by simpa using hi1
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.rev]
  omega

private lemma prod_transpose_of_symm {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ M ∈ L, Mᵀ = M) : (L.prod)ᵀ = L.reverse.prod := by
  induction L with
  | nil => simp
  | cons M t ih =>
    rw [List.prod_cons, Matrix.transpose_mul, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [hL M List.mem_cons_self, ih (fun X hX => hL X (List.mem_cons_of_mem _ hX))]

private lemma Pmat_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Pmat A i)ᵀ = Pmat A i := by
  unfold Pmat
  ext j k
  simp [vecMulVec, Matrix.one_apply, eq_comm, mul_comm]

private lemma Tmat_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    (Tmat A p)ᵀ = Tmat A ((revPermFin n).trans p) := by
  unfold Tmat
  rw [prod_transpose_of_symm]
  · rw [List.reverse_reverse]
    congr 1
    exact (list_ofFn_rev_reverse (fun i => Pmat A (p i))).symm
  · intro M hM
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨i, rfl⟩ := hM
    exact Pmat_transpose A (p i)

private lemma Cmat_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Cmat A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold Cmat
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  have hterm : ∀ p : Equiv.Perm (Fin n),
      (Tmat A p ⊗ₖ Tmat A p)ᵀ = Tmat A ((revPermFin n).trans p) ⊗ₖ Tmat A ((revPermFin n).trans p) := by
    intro p
    rw [← Matrix.kroneckerMap_transpose, Tmat_transpose]
  simp_rw [hterm]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun p => (revPermFin n).trans p
      invFun := fun p => (revPermFin n).trans p
      left_inv := fun p => by
        ext i
        simp [revPermFin]
      right_inv := fun p => by
        ext i
        simp [revPermFin] }
  exact Equiv.sum_comp e (fun p => Tmat A p ⊗ₖ Tmat A p)

private lemma sqrt_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have hH : (CFC.sqrt A).IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH

private lemma sqrt_mul_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

private lemma sqrt_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdet : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
    rw [← Matrix.det_mul, sqrt_mul_sqrt hA]
  exact isUnit_iff_ne_zero.mpr fun h0 => by
    rw [h0, zero_mul] at hdet
    exact isUnit_iff_ne_zero.mp hdetA hdet.symm

private lemma sqrt_inv_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  set B := CFC.sqrt A
  have hBB : B * B = A := sqrt_mul_sqrt hA
  have hBu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hA)
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hmul : (B⁻¹ * B⁻¹) * A = 1 := by
    rw [← hBB, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹ B,
      Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul, Matrix.nonsing_inv_mul _ hBu]
  calc B⁻¹ * B⁻¹
      = (B⁻¹ * B⁻¹) * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
    _ = ((B⁻¹ * B⁻¹) * A) * A⁻¹ := by rw [← Matrix.mul_assoc]
    _ = 1 * A⁻¹ := by rw [hmul]
    _ = A⁻¹ := Matrix.one_mul _

private lemma sqrt_mul_inv_mul_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
  have hBu : IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hA)
  rw [← sqrt_inv_mul_self hA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hBu]

private lemma sweepStep_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (v : Fin n → ℝ) (i : Fin n) :
    CFC.sqrt A *ᵥ sweepStep A v i = Pmat A i *ᵥ (CFC.sqrt A *ᵥ v) := by
  set B := CFC.sqrt A
  have hBt : Bᵀ = B := sqrt_transpose
  have hBB : B * B = A := sqrt_mul_sqrt hA
  have hupd : sweepStep A v i = v - ((A *ᵥ v) i) • Pi.single i 1 := by
    ext k
    unfold sweepStep
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [hupd, Matrix.mulVec_sub, Matrix.mulVec_smul]
  unfold Pmat
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  set u := B *ᵥ Pi.single i 1
  have hu_eq : ∀ k : Fin n, u k = B i k := by
    intro k
    dsimp [u]
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    have := congrFun (congrFun hBt k) i
    simpa using this.symm
  have hAv : (A *ᵥ v) i = dotProduct u (B *ᵥ v) := by
    rw [← hBB, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu_eq k]
  ext j
  rw [Pi.smul_apply, smul_eq_mul, hAv]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma foldl_sweepStep_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (l : List (Fin n)) (y : Fin n → ℝ) :
    CFC.sqrt A *ᵥ l.foldl (sweepStep A) y = (l.map (Pmat A)).reverse.prod *ᵥ (CFC.sqrt A *ᵥ y) := by
  induction l generalizing y with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih (sweepStep A y a), sweepStep_conj hA y a, Matrix.mulVec_mulVec,
      List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

private lemma sweep_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (y : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :
    CFC.sqrt A *ᵥ sweep A y p = Tmat A p *ᵥ (CFC.sqrt A *ᵥ y) := by
  unfold sweep Tmat
  rw [foldl_sweepStep_conj hA, List.map_ofFn]
  rfl

private lemma kronecker_mulVec_vecProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M ⊗ₖ M) *ᵥ vecProd z = vecProd (M *ᵥ z) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, vecProd]
  rw [Fintype.sum_prod_type]
  have h1 : ∑ a : Fin n, ∑ b : Fin n, M i a * M j b * (z a * z b) =
      (∑ a : Fin n, M i a * z a) * (∑ b : Fin n, M j b * z b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  exact h1

private lemma Cmat_pow_mulVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x : Fin n → ℝ) (k : ℕ) :
    (Cmat A) ^ k *ᵥ vecProd (CFC.sqrt A *ᵥ x) =
      ((n.factorial : ℝ) ^ k)⁻¹ •
        ∑ order : Fin k → Equiv.Perm (Fin n),
          vecProd (CFC.sqrt A *ᵥ ((List.ofFn order).foldl (sweep A) x)) := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, inv_one, one_smul]
    rw [Fintype.sum_unique]
    simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    unfold Cmat
    rw [Matrix.smul_mulVec, smul_smul, Fintype.card_perm, Fintype.card_fin]
    have hfac : ((n.factorial : ℝ) ^ k)⁻¹ * ((n.factorial : ℝ))⁻¹ =
        ((n.factorial : ℝ) ^ (k + 1))⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hfac]
    congr 1
    rw [Matrix.sum_mulVec]
    simp_rw [Matrix.mulVec_sum, kronecker_mulVec_vecProd]
    rw [Finset.sum_comm]
    have hsum_eq :
        ∑ order : Fin (k + 1) → Equiv.Perm (Fin n),
          vecProd (CFC.sqrt A *ᵥ ((List.ofFn order).foldl (sweep A) x)) =
        ∑ pair : (Fin k → Equiv.Perm (Fin n)) × Equiv.Perm (Fin n),
          vecProd (Tmat A pair.2 *ᵥ (CFC.sqrt A *ᵥ ((List.ofFn pair.1).foldl (sweep A) x))) := by
      refine Fintype.sum_equiv (snocEquiv (Equiv.Perm (Fin n)) k) _ _ fun order => ?_
      have hord : order = Fin.snoc (Fin.init order) (order (Fin.last k)) :=
        (Fin.snoc_init_self order).symm
      conv_lhs => rw [hord]
      rw [list_ofFn_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, sweep_conj hA]
      rfl
    rw [hsum_eq, Fintype.sum_prod_type]

private lemma dot_inv_vecProd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (v : Fin n → ℝ) :
    dotProduct (fun ij : Fin n × Fin n => A⁻¹ ij.1 ij.2) (vecProd (CFC.sqrt A *ᵥ v)) =
      squaredNorm v := by
  set B := CFC.sqrt A
  have hBt : Bᵀ = B := sqrt_transpose
  have hBAB : B * A⁻¹ * B = 1 := sqrt_mul_inv_mul_sqrt hA
  have h1 : dotProduct (fun ij : Fin n × Fin n => A⁻¹ ij.1 ij.2) (vecProd (B *ᵥ v)) =
      dotProduct (B *ᵥ v) (A⁻¹ *ᵥ (B *ᵥ v)) := by
    simp only [dotProduct, vecProd, Matrix.mulVec]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmove : dotProduct (B *ᵥ v) (A⁻¹ *ᵥ (B *ᵥ v)) = dotProduct v (Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ v))) := by
    conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, hmove, hBt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBAB, Matrix.one_mulVec]
  simp only [dotProduct, squaredNorm, sq]

private lemma expected_eq_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x : Fin n → ℝ) (k : ℕ) :
    (∑ order : Fin k → Equiv.Perm (Fin n),
        squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k =
      dotProduct (fun ij : Fin n × Fin n => A⁻¹ ij.1 ij.2)
        ((Cmat A) ^ k *ᵥ vecProd (CFC.sqrt A *ᵥ x)) := by
  rw [Cmat_pow_mulVec_eq hA x k, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun order _ => ?_
  exact (dot_inv_vecProd hA _).symm

private lemma toMat_Cmat_pow_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x : Fin n → ℝ) (k : ℕ) :
    (toMat ((Cmat A) ^ k *ᵥ vecProd (CFC.sqrt A *ᵥ x))).PosSemidef := by
  rw [Cmat_pow_mulVec_eq hA x k]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, toMat, Pi.smul_apply, Finset.sum_apply, vecProd]
    congr 1
    refine Finset.sum_congr rfl fun order _ => mul_comm _ _
  · intro u
    have hcoeff : 0 ≤ ((n.factorial : ℝ) ^ k)⁻¹ := by positivity
    have hval : star u ⬝ᵥ toMat (((n.factorial : ℝ) ^ k)⁻¹ •
          ∑ order : Fin k → Equiv.Perm (Fin n),
            vecProd (CFC.sqrt A *ᵥ ((List.ofFn order).foldl (sweep A) x))) *ᵥ u =
        ((n.factorial : ℝ) ^ k)⁻¹ *
          ∑ order : Fin k → Equiv.Perm (Fin n),
            (dotProduct u (CFC.sqrt A *ᵥ ((List.ofFn order).foldl (sweep A) x))) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, toMat, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, vecProd]
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, u i * ∑ j : Fin n,
              (((n.factorial : ℝ) ^ k)⁻¹ *
                ∑ order : Fin k → Equiv.Perm (Fin n),
                  (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) i *
                  (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) j) * u j
          = ∑ i : Fin n, ∑ j : Fin n, ∑ order : Fin k → Equiv.Perm (Fin n),
              ((n.factorial : ℝ) ^ k)⁻¹ *
                ((u i * (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) i) *
                 (u j * (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun order _ => ?_
            ring
        _ = ∑ order : Fin k → Equiv.Perm (Fin n),
              ((n.factorial : ℝ) ^ k)⁻¹ *
                (∑ i : Fin n, u i * (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) i) ^ 2 := by
            rw [Finset.sum_comm]
            trans ∑ j : Fin n, ∑ order : Fin k → Equiv.Perm (Fin n), ∑ i : Fin n,
                ((n.factorial : ℝ) ^ k)⁻¹ *
                  ((u i * (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) i) *
                   (u j * (CFC.sqrt A *ᵥ (List.ofFn order).foldl (sweep A) x) j))
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun order _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hval]
    exact mul_nonneg hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma dot_inv_pos_of_posSemidef_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {Y : Fin n × Fin n → ℝ} (hY_psd : (toMat Y).PosSemidef) (hY_ne : Y ≠ 0) :
    0 < dotProduct (fun ij : Fin n × Fin n => A⁻¹ ij.1 ij.2) Y := by
  set B := CFC.sqrt A
  have hBt : Bᵀ = B := sqrt_transpose
  have hBi_t : (B⁻¹)ᵀ = B⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hBt]
  have hBiBi : B⁻¹ * B⁻¹ = A⁻¹ := sqrt_inv_mul_self hA
  have hBu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hA)
  have hsum_eq :
      dotProduct (fun ij : Fin n × Fin n => A⁻¹ ij.1 ij.2) Y =
        ∑ k : Fin n, star (B⁻¹ k) ⬝ᵥ toMat Y *ᵥ (B⁻¹ k) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, toMat]
    rw [Fintype.sum_prod_type]
    have hAi : ∀ i j : Fin n, A⁻¹ i j = ∑ k : Fin n, B⁻¹ k i * B⁻¹ k j := by
      intro i j
      rw [← hBiBi, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : B⁻¹ i k = B⁻¹ k i := by
        have := congrFun (congrFun hBi_t k) i
        simpa using this
      rw [hk]
    simp_rw [hAi, Finset.sum_mul]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, B⁻¹ k i * B⁻¹ k j * Y (i, j)
        = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, B⁻¹ k i * (Y (i, j) * B⁻¹ k j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ k : Fin n, ∑ i : Fin n, B⁻¹ k i * ∑ j : Fin n, Y (i, j) * B⁻¹ k j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [hsum_eq]
  have hnn : ∀ k : Fin n, 0 ≤ star (B⁻¹ k) ⬝ᵥ toMat Y *ᵥ (B⁻¹ k) := fun k =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY_psd).2 (B⁻¹ k)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hnn k) ?_
  intro hzero
  have hall : ∀ k : Fin n, star (B⁻¹ k) ⬝ᵥ toMat Y *ᵥ (B⁻¹ k) = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hzero.symm k (Finset.mem_univ k)
  have hmv : ∀ k : Fin n, toMat Y *ᵥ (B⁻¹ k) = 0 := fun k =>
    (hY_psd.dotProduct_mulVec_zero_iff (B⁻¹ k)).mp (hall k)
  have hYB : toMat Y * B⁻¹ = 0 := by
    ext i k
    have hki : (toMat Y *ᵥ B⁻¹ k) i = 0 := congrFun (hmv k) i
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have : ∑ j : Fin n, toMat Y i j * B⁻¹ j k = (toMat Y *ᵥ B⁻¹ k) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : B⁻¹ j k = B⁻¹ k j := by
        have := congrFun (congrFun hBi_t k) j
        simpa using this
      rw [hj]
    rw [this, hki]
  have hY0 : toMat Y = 0 := by
    calc toMat Y = toMat Y * (B⁻¹ * B) := by rw [Matrix.nonsing_inv_mul _ hBu, Matrix.mul_one]
      _ = (toMat Y * B⁻¹) * B := by rw [Matrix.mul_assoc]
      _ = 0 * B := by rw [hYB]
      _ = 0 := Matrix.zero_mul _
  apply hY_ne
  ext ⟨i, j⟩
  exact congrFun (congrFun hY0 i) j

private lemma tendsto_const_rpow_inv_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => a ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 := (Real.continuousAt_const_rpow (b := (0 : ℝ)) ha.ne').tendsto.comp h1
  simpa [Function.comp_def, Real.rpow_zero] using h2

private lemma pow_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (α : ι) (k : ℕ) :
    M ^ k *ᵥ ⇑(hM.eigenvectorBasis α) = (hM.eigenvalues α) ^ k • ⇑(hM.eigenvectorBasis α) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis,
      smul_smul, ← pow_succ]

private lemma abs_eigenvalue_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (α : ι) :
    |hM.eigenvalues α| ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  let v := hM.eigenvectorBasis α
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 α
  have happly : M.toEuclideanLin.toContinuousLinearMap v = (hM.eigenvalues α) • v := by
    apply PiLp.ext fun i => ?_
    change (M *ᵥ ⇑v) i = ((hM.eigenvalues α) • v) i
    rw [hM.mulVec_eigenvectorBasis]
    rfl
  have hle := M.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  rw [happly, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at hle
  exact hle

private lemma tendsto_abs_div_lt_one {lam R : ℝ} (hR : 0 < R) (hlt : |lam| < R) :
    Tendsto (fun k : ℕ => (lam / R) ^ k) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_abs_lt_one ?_
  rw [abs_div, abs_of_pos hR]
  exact (div_lt_one hR).mpr hlt

end OMA.P_arxiv_2505_23152_R1_H1

theorem OMA.solution : OMA.R_arxiv_2505_23152_R1.H1 := by
  open Filter Matrix OMA.P_arxiv_2505_23152_R1_H1 in
  open scoped BigOperators Kronecker MatrixOrder Topology RealInnerProductSpace in
  intro n A hA x hx
  have hsq_pos : 0 < squaredNorm x := by
    unfold squaredNorm
    have hex : ∃ i : Fin n, x i ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨i0, hi0⟩ := hex
    have hpos : 0 < (x i0) ^ 2 := sq_pos_of_ne_zero hi0
    have hle : (x i0) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i0)
    linarith
  set w : Fin n × Fin n → ℝ := fun ij => A⁻¹ ij.1 ij.2
  set v0 : Fin n × Fin n → ℝ := vecProd (CFC.sqrt A *ᵥ x)
  have hC : (Cmat A).IsHermitian := Cmat_isHermitian A
  let b := hC.eigenvectorBasis
  let lam := hC.eigenvalues
  let v0E : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 v0
  let c : Fin n × Fin n → ℝ := fun α => inner ℝ (b α) v0E
  have hv0_decomp : v0 = ∑ α : Fin n × Fin n, c α • (⇑(b α) : Fin n × Fin n → ℝ) := by
    have hE : v0E = ∑ α : Fin n × Fin n, c α • b α := (b.sum_repr' v0E).symm
    ext ij
    have hij := congrFun (congrArg WithLp.ofLp hE) ij
    simpa [v0E, Finset.sum_apply, Pi.smul_apply] using hij
  have hCk_decomp : ∀ k : ℕ,
      (Cmat A) ^ k *ᵥ v0 = ∑ α : Fin n × Fin n, (c α * (lam α) ^ k) • (⇑(b α) : Fin n × Fin n → ℝ) := by
    intro k
    conv_lhs => rw [hv0_decomp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.mulVec_smul, pow_mulVec_eigenvector hC α k, smul_smul]
  set S : Finset (Fin n × Fin n) := Finset.univ.filter (fun α => c α ≠ 0 ∧ lam α ≠ 0)
  by_cases hS : S.Nonempty
  · set R : ℝ := S.sup' hS (fun α => |lam α|) with hR_def
    obtain ⟨α0, hα0_mem, hα0_eq⟩ := Finset.exists_mem_eq_sup' hS (fun α => |lam α|)
    rw [← hR_def] at hα0_eq
    have hα0_prop : c α0 ≠ 0 ∧ lam α0 ≠ 0 := (Finset.mem_filter.mp hα0_mem).2
    have hR_pos : 0 < R := by
      rw [hα0_eq]
      exact abs_pos.mpr hα0_prop.2
    have hR_le_norm : R ≤ ‖(Cmat A).toEuclideanLin.toContinuousLinearMap‖ := by
      rw [hα0_eq]
      exact abs_eigenvalue_le_opNorm hC α0
    let Splus : Finset (Fin n × Fin n) := Finset.univ.filter (fun α => lam α = R)
    let Sminus : Finset (Fin n × Fin n) := Finset.univ.filter (fun α => lam α = -R)
    let Xplus : Fin n × Fin n → ℝ := ∑ α ∈ Splus, c α • (⇑(b α) : Fin n × Fin n → ℝ)
    let Xminus : Fin n × Fin n → ℝ := ∑ α ∈ Sminus, c α • (⇑(b α) : Fin n × Fin n → ℝ)
    let M : ℕ → Fin n × Fin n → ℝ := fun k => (R ^ k)⁻¹ • ((Cmat A) ^ k *ᵥ v0)
    have hM_coord : ∀ (k : ℕ) (ij : Fin n × Fin n),
        M k ij = ∑ α : Fin n × Fin n, c α * (lam α / R) ^ k * b α ij := by
      intro k ij
      dsimp [M]
      rw [hCk_decomp k]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [div_pow, div_eq_mul_inv]
      ring
    have hM_even : ∀ ij : Fin n × Fin n,
        Tendsto (fun m : ℕ => M (2 * m) ij) atTop (𝓝 ((Xplus + Xminus) ij)) := by
      intro ij
      have hterm_lim : ∀ α : Fin n × Fin n,
          Tendsto (fun m : ℕ => c α * (lam α / R) ^ (2 * m) * b α ij) atTop
            (𝓝 (if lam α = R ∨ lam α = -R then c α * b α ij else 0)) := by
        intro α
        by_cases htop : lam α = R ∨ lam α = -R
        · rw [if_pos htop]
          have hconst : ∀ m : ℕ, c α * (lam α / R) ^ (2 * m) * b α ij = c α * b α ij := by
            intro m
            rcases htop with h | h
            · rw [h, div_self hR_pos.ne', one_pow, mul_one]
            · rw [h, neg_div, div_self hR_pos.ne', pow_mul, neg_one_sq, one_pow, mul_one]
          simp_rw [hconst]
          exact tendsto_const_nhds
        · rw [if_neg htop]
          by_cases hc0 : c α = 0
          · simp [hc0]
          · have hlt : |lam α| < R := by
              by_cases hl0 : lam α = 0
              · simpa [hl0] using hR_pos
              · have hmemS : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hl0⟩
                have hle : |lam α| ≤ R := Finset.le_sup' (fun β => |lam β|) hmemS
                refine lt_of_le_of_ne hle fun heq => htop ?_
                exact eq_or_eq_neg_of_abs_eq heq
            have hpow : Tendsto (fun m : ℕ => (lam α / R) ^ (2 * m)) atTop (𝓝 0) :=
              (tendsto_abs_div_lt_one hR_pos hlt).comp
                (tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega) tendsto_id)
            have hmul := (hpow.const_mul (c α)).mul_const (b α ij)
            simpa using hmul
      have hsum_lim := tendsto_finsetSum Finset.univ fun α _ => hterm_lim α
      have hrhs : ∑ α : Fin n × Fin n, (if lam α = R ∨ lam α = -R then c α * b α ij else 0) =
          (Xplus + Xminus) ij := by
        have hdisj : Disjoint Splus Sminus := by
          rw [Finset.disjoint_left]
          intro α h1 h2
          have e1 : lam α = R := (Finset.mem_filter.mp h1).2
          have e2 : lam α = -R := (Finset.mem_filter.mp h2).2
          linarith
        have hunion : Finset.univ.filter (fun α => lam α = R ∨ lam α = -R) = Splus ∪ Sminus := by
          ext α; simp [Splus, Sminus]
        rw [← Finset.sum_filter, hunion, Finset.sum_union hdisj]
        simp only [Xplus, Xminus, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrhs] at hsum_lim
      exact hsum_lim.congr fun m => (hM_coord (2 * m) ij).symm
    have hM_odd : ∀ ij : Fin n × Fin n,
        Tendsto (fun m : ℕ => M (2 * m + 1) ij) atTop (𝓝 ((Xplus - Xminus) ij)) := by
      intro ij
      have hterm_lim : ∀ α : Fin n × Fin n,
          Tendsto (fun m : ℕ => c α * (lam α / R) ^ (2 * m + 1) * b α ij) atTop
            (𝓝 (if lam α = R then c α * b α ij else if lam α = -R then -(c α * b α ij) else 0)) := by
        intro α
        by_cases hp : lam α = R
        · rw [if_pos hp]
          have hconst : ∀ m : ℕ, c α * (lam α / R) ^ (2 * m + 1) * b α ij = c α * b α ij := by
            intro m
            rw [hp, div_self hR_pos.ne', one_pow, mul_one]
          simp_rw [hconst]
          exact tendsto_const_nhds
        · rw [if_neg hp]
          by_cases hm : lam α = -R
          · rw [if_pos hm]
            have hconst : ∀ m : ℕ, c α * (lam α / R) ^ (2 * m + 1) * b α ij = -(c α * b α ij) := by
              intro m
              rw [hm, neg_div, div_self hR_pos.ne', pow_succ, pow_mul, neg_one_sq, one_pow]
              ring
            simp_rw [hconst]
            exact tendsto_const_nhds
          · rw [if_neg hm]
            by_cases hc0 : c α = 0
            · simp [hc0]
            · have hlt : |lam α| < R := by
                by_cases hl0 : lam α = 0
                · simpa [hl0] using hR_pos
                · have hmemS : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hl0⟩
                  have hle : |lam α| ≤ R := Finset.le_sup' (fun β => |lam β|) hmemS
                  refine lt_of_le_of_ne hle fun heq => ?_
                  rcases eq_or_eq_neg_of_abs_eq heq with h | h
                  · exact hp h
                  · exact hm h
              have hpow : Tendsto (fun m : ℕ => (lam α / R) ^ (2 * m + 1)) atTop (𝓝 0) :=
                (tendsto_abs_div_lt_one hR_pos hlt).comp
                  (tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m + 1 by omega) tendsto_id)
              have hmul := (hpow.const_mul (c α)).mul_const (b α ij)
              simpa using hmul
      have hsum_lim := tendsto_finsetSum Finset.univ fun α _ => hterm_lim α
      have hrhs : ∑ α : Fin n × Fin n,
            (if lam α = R then c α * b α ij else if lam α = -R then -(c α * b α ij) else 0) =
          (Xplus - Xminus) ij := by
        have hsplit : ∀ α : Fin n × Fin n,
            (if lam α = R then c α * b α ij else if lam α = -R then -(c α * b α ij) else 0) =
              (if lam α = R then c α * b α ij else 0) -
                (if lam α = -R then c α * b α ij else 0) := by
          intro α
          by_cases hp : lam α = R
          · have hnm : lam α ≠ -R := by linarith
            simp only [if_pos hp, if_neg hnm, sub_zero]
          · by_cases hm : lam α = -R
            · simp only [if_neg hp, if_pos hm, zero_sub]
            · simp only [if_neg hp, if_neg hm, sub_self]
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp only [Xplus, Xminus, Splus, Sminus, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [hrhs] at hsum_lim
      exact hsum_lim.congr fun m => (hM_coord (2 * m + 1) ij).symm
    have hM_psd : ∀ k : ℕ, (toMat (M k)).PosSemidef := by
      intro k
      have hbase := toMat_Cmat_pow_posSemidef hA x k
      have hRinv : 0 ≤ (R ^ k)⁻¹ := by positivity
      have heq : toMat (M k) = (R ^ k)⁻¹ • toMat ((Cmat A) ^ k *ᵥ v0) := rfl
      rw [heq, Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
        congr 1
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hbase.isHermitian
      · intro u
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg hRinv ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hbase).2 u)
    have hlim_psd : ∀ {f : ℕ → ℕ} {Y : Fin n × Fin n → ℝ},
        (∀ ij, Tendsto (fun m => M (f m) ij) atTop (𝓝 (Y ij))) → (toMat Y).PosSemidef := by
      intro f Y hlim
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j
        have hsym : ∀ m : ℕ, M (f m) (j, i) = M (f m) (i, j) := fun m => by
          have hH := (hM_psd (f m)).isHermitian
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
          exact congrFun (congrFun hH i) j
        have h1 := hlim (j, i)
        have h2 := (hlim (i, j)).congr fun m => (hsym m).symm
        exact tendsto_nhds_unique h1 h2
      · intro u
        have hquad : Tendsto (fun m => star u ⬝ᵥ toMat (M (f m)) *ᵥ u) atTop
            (𝓝 (star u ⬝ᵥ toMat Y *ᵥ u)) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, toMat]
          refine tendsto_finsetSum Finset.univ fun i _ => ?_
          refine tendsto_const_nhds.mul ?_
          refine tendsto_finsetSum Finset.univ fun j _ => ?_
          exact (hlim (i, j)).mul tendsto_const_nhds
        exact ge_of_tendsto' hquad fun m =>
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd (f m))).2 u
    have hXp_psd : (toMat (Xplus + Xminus)).PosSemidef := hlim_psd hM_even
    have hXm_psd : (toMat (Xplus - Xminus)).PosSemidef := hlim_psd hM_odd
    have hinner_eq : ∀ (s : Finset (Fin n × Fin n)) (α : Fin n × Fin n),
        inner ℝ (b α) (WithLp.toLp 2 (∑ β ∈ s, c β • (⇑(b β) : Fin n × Fin n → ℝ))) =
          if α ∈ s then c α else 0 := by
      intro s α
      have hvec : WithLp.toLp 2 (∑ β ∈ s, c β • (⇑(b β) : Fin n × Fin n → ℝ)) =
          ∑ β ∈ s, c β • b β := by
        apply PiLp.ext fun ij => ?_
        simp [Finset.sum_apply]
      rw [hvec, inner_sum]
      have hterm : ∀ β ∈ s, inner ℝ (b α) (c β • b β) = if α = β then c β else 0 := by
        intro β _
        rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal α β]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      simp
    have hXp_ne : Xplus + Xminus ≠ 0 := by
      intro h0
      have hinner : inner ℝ (b α0) (WithLp.toLp 2 (Xplus + Xminus)) = 0 := by
        rw [h0]; simp
      have hadd : WithLp.toLp 2 (Xplus + Xminus) = WithLp.toLp 2 Xplus + WithLp.toLp 2 Xminus := rfl
      rw [hadd, inner_add_right, hinner_eq Splus α0, hinner_eq Sminus α0] at hinner
      rcases eq_or_eq_neg_of_abs_eq hα0_eq.symm with hp | hm
      · have h1 : α0 ∈ Splus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        have h2 : α0 ∉ Sminus := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        simp [h1, h2] at hinner
        exact hα0_prop.1 hinner
      · have h1 : α0 ∉ Splus := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        have h2 : α0 ∈ Sminus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        simp [h1, h2] at hinner
        exact hα0_prop.1 hinner
    have hXm_ne : Xplus - Xminus ≠ 0 := by
      intro h0
      have hinner : inner ℝ (b α0) (WithLp.toLp 2 (Xplus - Xminus)) = 0 := by
        rw [h0]; simp
      have hsub : WithLp.toLp 2 (Xplus - Xminus) = WithLp.toLp 2 Xplus - WithLp.toLp 2 Xminus := rfl
      rw [hsub, inner_sub_right, hinner_eq Splus α0, hinner_eq Sminus α0] at hinner
      rcases eq_or_eq_neg_of_abs_eq hα0_eq.symm with hp | hm
      · have h1 : α0 ∈ Splus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        have h2 : α0 ∉ Sminus := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        simp [h1, h2] at hinner
        exact hα0_prop.1 hinner
      · have h1 : α0 ∉ Splus := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        have h2 : α0 ∈ Sminus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        simp [h1, h2] at hinner
        exact hα0_prop.1 hinner
    set c_even : ℝ := dotProduct w (Xplus + Xminus)
    set c_odd : ℝ := dotProduct w (Xplus - Xminus)
    have hce_pos : 0 < c_even := dot_inv_pos_of_posSemidef_ne_zero hA hXp_psd hXp_ne
    have hco_pos : 0 < c_odd := dot_inv_pos_of_posSemidef_ne_zero hA hXm_psd hXm_ne
    have hdot_even : Tendsto (fun m : ℕ => dotProduct w (M (2 * m))) atTop (𝓝 c_even) :=
      tendsto_finsetSum Finset.univ fun ij _ => tendsto_const_nhds.mul (hM_even ij)
    have hdot_odd : Tendsto (fun m : ℕ => dotProduct w (M (2 * m + 1))) atTop (𝓝 c_odd) :=
      tendsto_finsetSum Finset.univ fun ij _ => tendsto_const_nhds.mul (hM_odd ij)
    set c_lo : ℝ := min c_even c_odd / 2
    set c_hi : ℝ := max c_even c_odd + 1
    have hclo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
    have hchi_pos : 0 < c_hi := by dsimp [c_hi]; positivity
    have hev_even : ∀ᶠ m : ℕ in atTop, c_lo ≤ dotProduct w (M (2 * m)) ∧
        dotProduct w (M (2 * m)) ≤ c_hi := by
      have h1 : ∀ᶠ m : ℕ in atTop, c_lo < dotProduct w (M (2 * m)) :=
        hdot_even.eventually (Ioi_mem_nhds (by dsimp [c_lo]; linarith [min_le_left c_even c_odd]))
      have h2 : ∀ᶠ m : ℕ in atTop, dotProduct w (M (2 * m)) < c_hi :=
        hdot_even.eventually (Iio_mem_nhds (by dsimp [c_hi]; linarith [le_max_left c_even c_odd]))
      filter_upwards [h1, h2] with m hm1 hm2
      exact ⟨hm1.le, hm2.le⟩
    have hev_odd : ∀ᶠ m : ℕ in atTop, c_lo ≤ dotProduct w (M (2 * m + 1)) ∧
        dotProduct w (M (2 * m + 1)) ≤ c_hi := by
      have h1 : ∀ᶠ m : ℕ in atTop, c_lo < dotProduct w (M (2 * m + 1)) :=
        hdot_odd.eventually (Ioi_mem_nhds (by dsimp [c_lo]; linarith [min_le_right c_even c_odd]))
      have h2 : ∀ᶠ m : ℕ in atTop, dotProduct w (M (2 * m + 1)) < c_hi :=
        hdot_odd.eventually (Iio_mem_nhds (by dsimp [c_hi]; linarith [le_max_right c_even c_odd]))
      filter_upwards [h1, h2] with m hm1 hm2
      exact ⟨hm1.le, hm2.le⟩
    have hev_all : ∀ᶠ k : ℕ in atTop, c_lo ≤ dotProduct w (M k) ∧ dotProduct w (M k) ≤ c_hi := by
      rw [eventually_atTop] at hev_even hev_odd ⊢
      obtain ⟨N1, hN1⟩ := hev_even
      obtain ⟨N2, hN2⟩ := hev_odd
      refine ⟨2 * max N1 N2 + 2, fun k hk => ?_⟩
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by omega]
        exact hN1 m (by omega)
      · exact hN2 m (by omega)
    refine ⟨R, ?_, hR_le_norm⟩
    have hlo_lim : Tendsto (fun k : ℕ => (c_lo / squaredNorm x) ^ (1 / (k : ℝ)) * R) atTop (𝓝 R) := by
      simpa [one_mul] using (tendsto_const_rpow_inv_nat (div_pos hclo_pos hsq_pos)).mul_const R
    have hhi_lim : Tendsto (fun k : ℕ => (c_hi / squaredNorm x) ^ (1 / (k : ℝ)) * R) atTop (𝓝 R) := by
      simpa [one_mul] using (tendsto_const_rpow_inv_nat (div_pos hchi_pos hsq_pos)).mul_const R
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hev_all, eventually_ge_atTop 1] with k hk hk1
      have hEk : (∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k =
          R ^ k * dotProduct w (M k) := by
        rw [expected_eq_dot hA x k]
        dsimp [M]
        rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR_pos k).ne', one_mul]
      change (c_lo / squaredNorm x) ^ (1 / (k : ℝ)) * R ≤
        (((∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k) /
          squaredNorm x) ^ (1 / (k : ℝ))
      rw [hEk]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hpow_R : (R ^ k) ^ (1 / (k : ℝ)) = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le, mul_one_div_cancel hk_pos.ne',
          Real.rpow_one]
      have hbase_le : (c_lo / squaredNorm x) * R ^ k ≤ (R ^ k * dotProduct w (M k)) / squaredNorm x := by
        have h1 := mul_le_mul_of_nonneg_right hk.1 (pow_pos hR_pos k).le
        have h2 := div_le_div_of_nonneg_right h1 hsq_pos.le
        linarith [show (c_lo * R ^ k) / squaredNorm x = (c_lo / squaredNorm x) * R ^ k by ring,
          show (dotProduct w (M k) * R ^ k) / squaredNorm x = (R ^ k * dotProduct w (M k)) / squaredNorm x by ring]
      calc (c_lo / squaredNorm x) ^ (1 / (k : ℝ)) * R
          = (c_lo / squaredNorm x) ^ (1 / (k : ℝ)) * (R ^ k) ^ (1 / (k : ℝ)) := by rw [hpow_R]
        _ = ((c_lo / squaredNorm x) * R ^ k) ^ (1 / (k : ℝ)) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ ((R ^ k * dotProduct w (M k)) / squaredNorm x) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    · filter_upwards [hev_all, eventually_ge_atTop 1] with k hk hk1
      have hEk : (∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k =
          R ^ k * dotProduct w (M k) := by
        rw [expected_eq_dot hA x k]
        dsimp [M]
        rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR_pos k).ne', one_mul]
      change (((∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k) /
          squaredNorm x) ^ (1 / (k : ℝ)) ≤
        (c_hi / squaredNorm x) ^ (1 / (k : ℝ)) * R
      rw [hEk]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hpow_R : (R ^ k) ^ (1 / (k : ℝ)) = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le, mul_one_div_cancel hk_pos.ne',
          Real.rpow_one]
      have hbase_le : (R ^ k * dotProduct w (M k)) / squaredNorm x ≤ (c_hi / squaredNorm x) * R ^ k := by
        have h1 := mul_le_mul_of_nonneg_right hk.2 (pow_pos hR_pos k).le
        have h2 := div_le_div_of_nonneg_right h1 hsq_pos.le
        linarith [show (c_hi * R ^ k) / squaredNorm x = (c_hi / squaredNorm x) * R ^ k by ring,
          show (dotProduct w (M k) * R ^ k) / squaredNorm x = (R ^ k * dotProduct w (M k)) / squaredNorm x by ring]
      have hnn : 0 ≤ (R ^ k * dotProduct w (M k)) / squaredNorm x := by
        have : 0 ≤ dotProduct w (M k) := le_trans hclo_pos.le hk.1
        positivity
      calc ((R ^ k * dotProduct w (M k)) / squaredNorm x) ^ (1 / (k : ℝ))
          ≤ ((c_hi / squaredNorm x) * R ^ k) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow hnn hbase_le (by positivity)
        _ = (c_hi / squaredNorm x) ^ (1 / (k : ℝ)) * (R ^ k) ^ (1 / (k : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (c_hi / squaredNorm x) ^ (1 / (k : ℝ)) * R := by rw [hpow_R]
  · -- Case S = empty: every nonzero component has eigenvalue 0, so C^k v0 = 0 for all k >= 1
    refine ⟨0, ?_, norm_nonneg _⟩
    have hzero_ev : ∀ᶠ k : ℕ in atTop,
        (((∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k) /
          squaredNorm x) ^ (1 / (k : ℝ)) = 0 := by
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hCk0 : (Cmat A) ^ k *ᵥ v0 = 0 := by
        rw [hCk_decomp k]
        refine Finset.sum_eq_zero fun α _ => ?_
        have hnot : ¬ (c α ≠ 0 ∧ lam α ≠ 0) := fun h =>
          hS ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        by_cases hc0 : c α = 0
        · simp [hc0]
        · have hl0 : lam α = 0 := by
            by_contra hne
            exact hnot ⟨hc0, hne⟩
          have hk0 : k ≠ 0 := by omega
          simp [hl0, zero_pow hk0]
      have hEk0 : (∑ order : Fin k → Equiv.Perm (Fin n),
            squaredNorm ((List.ofFn order).foldl (sweep A) x)) / (n.factorial : ℝ) ^ k = 0 := by
        rw [expected_eq_dot hA x k, hCk0, dotProduct_zero]
      rw [hEk0, zero_div]
      have hk_ne : (1 / (k : ℝ)) ≠ 0 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        positivity
      exact Real.zero_rpow hk_ne
    exact tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm)
