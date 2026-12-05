import OMAStatements.S_mo_163659
import Mathlib

-- Since det A = 1, the inverse is the adjugate, whose entries are signed (n x n) minors, so the
-- squared Frobenius norm of A⁻¹ is the sum of the squared minors. Both equivalences are then
-- elementary facts about square roots of nonnegative numbers.

namespace OMA.P_mo_163659

open OMA.S_mo_163659

theorem inv_sq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h : A.det = 1) :
    entrySquares A⁻¹ = minorSquares A := by
  unfold entrySquares minorSquares
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow, ← pow_mul,
    mul_comm (_ + _) 2, pow_mul]
  simp

theorem es_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ entrySquares A := by
  unfold entrySquares; positivity

end OMA.P_mo_163659

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hA x C
  have hM := OMA.P_mo_163659.inv_sq A hA
  have hS0 := OMA.P_mo_163659.es_nonneg A
  have hM0 : 0 ≤ OMA.S_mo_163659.minorSquares A := hM ▸ OMA.P_mo_163659.es_nonneg A⁻¹
  unfold OMA.S_mo_163659.frobeniusNorm
  rw [hM]
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
      rw [Real.sqrt_lt' hx] at h1 h2
      exact ⟨hx, max_lt h1 h2⟩
    · rintro ⟨hx, h⟩
      rw [Real.sqrt_lt' hx, Real.sqrt_lt' hx]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) h, lt_of_le_of_lt (le_max_right _ _) h⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hS0]
