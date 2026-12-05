import OMAReductions.R_Erdos101_erdos_101_R50
import Mathlib

/-!
# Erdos101.erdos_101.R50.H1: Gergonne cevian sum and Van Obel identities

Writing `P - A = a (B - A) + b (C - A)` in three ways (one per cevian) and using that `B - A` and
`C - A` are independent gives the barycentric relations; the identities follow by algebra.
-/

namespace OMA.R50H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma coef (x0 x1 y0 y1 a b c d : ℝ) (hdet : x0 * y1 - x1 * y0 ≠ 0)
    (h0 : a * x0 + b * y0 = c * x0 + d * y0) (h1 : a * x1 + b * y1 = c * x1 + d * y1) :
    a = c ∧ b = d := by
  have e1 : (a - c) * (x0 * y1 - x1 * y0) = 0 := by linear_combination y1 * h0 - y0 * h1
  have e2 : (b - d) * (x0 * y1 - x1 * y0) = 0 := by linear_combination x0 * h1 - x1 * h0
  constructor
  · have := (mul_eq_zero.mp e1).resolve_right hdet; linarith
  · have := (mul_eq_zero.mp e2).resolve_right hdet; linarith

end OMA.R50H1Proof

open OMA.R50H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R50.H1 := by
  intro S B hB A B₀ C P hdet hPA hPB hPC L₁ hL₁ L₂ hL₂ L₃ hL₃ r₁ r₂ r₃ u₁ u₂ u₃
    _ _ _ _ _ _ e1 e2 e3
  have hu1 : u₁ ≠ 0 := by
    rintro rfl; apply hPA; rw [← e1, AffineMap.lineMap_apply_zero]
  have hu2 : u₂ ≠ 0 := by
    rintro rfl; apply hPB; rw [← e2, AffineMap.lineMap_apply_zero]
  have hu3 : u₃ ≠ 0 := by
    rintro rfl; apply hPC; rw [← e3, AffineMap.lineMap_apply_zero]
  have c1 : ∀ i : Fin 2, P i = A i + u₁ * ((B₀ i + r₁ * (C i - B₀ i)) - A i) := by
    intro i; rw [← e1, lm, lm]
  have c2 : ∀ i : Fin 2, P i = B₀ i + u₂ * ((C i + r₂ * (A i - C i)) - B₀ i) := by
    intro i; rw [← e2, lm, lm]
  have c3 : ∀ i : Fin 2, P i = C i + u₃ * ((A i + r₃ * (B₀ i - A i)) - C i) := by
    intro i; rw [← e3, lm, lm]
  obtain ⟨b1, x⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    (u₁ * (1 - r₁)) (u₁ * r₁) (1 - u₂) (u₂ * (1 - r₂)) hdet
    (by linear_combination c2 0 - c1 0) (by linear_combination c2 1 - c1 1)
  obtain ⟨y, cc1⟩ := coef (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    (u₁ * (1 - r₁)) (u₁ * r₁) (u₃ * r₃) (1 - u₃) hdet
    (by linear_combination c3 0 - c1 0) (by linear_combination c3 1 - c1 1)
  have hsum : u₁ + u₂ + u₃ = 2 := by linear_combination b1 + cc1
  have b3 : u₃ * r₃ = 1 - u₂ := by linear_combination b1 - y
  have c2' : u₂ * (1 - r₂) = 1 - u₃ := by linear_combination cc1 - x
  have a2 : u₂ * r₂ = 1 - u₁ := by linear_combination -c2' + hsum
  have a3 : u₃ * (1 - r₃) = 1 - u₁ := by linear_combination -b3 + hsum
  refine ⟨hsum, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hu2 hu3)
    have l : u₂ * u₃ * (u₁ * r₂ * (1 - r₃)) = u₁ * (u₂ * r₂) * (u₃ * (1 - r₃)) := by ring
    have r : u₂ * u₃ * ((1 - u₁) * (r₂ * r₃ + (1 - r₂) * (1 - r₃))) =
        (1 - u₁) * ((u₂ * r₂) * (u₃ * r₃) + (u₂ * (1 - r₂)) * (u₃ * (1 - r₃))) := by ring
    rw [l, r, a2, a3, b3, c2']
    linear_combination (1 - u₁) * (1 - u₁) * hsum
  · apply mul_left_cancel₀ (mul_ne_zero hu3 hu1)
    have l : u₃ * u₁ * (u₂ * r₃ * (1 - r₁)) = u₂ * (u₃ * r₃) * (u₁ * (1 - r₁)) := by ring
    have r : u₃ * u₁ * ((1 - u₂) * (r₃ * r₁ + (1 - r₃) * (1 - r₁))) =
        (1 - u₂) * ((u₃ * r₃) * (u₁ * r₁) + (u₃ * (1 - r₃)) * (u₁ * (1 - r₁))) := by ring
    rw [l, r, b3, b1, cc1, a3]
    linear_combination (1 - u₂) * (1 - u₂) * hsum
  · apply mul_left_cancel₀ (mul_ne_zero hu1 hu2)
    have l : u₁ * u₂ * (u₃ * r₁ * (1 - r₂)) = u₃ * (u₁ * r₁) * (u₂ * (1 - r₂)) := by ring
    have r : u₁ * u₂ * ((1 - u₃) * (r₁ * r₂ + (1 - r₁) * (1 - r₂))) =
        (1 - u₃) * ((u₁ * r₁) * (u₂ * r₂) + (u₁ * (1 - r₁)) * (u₂ * (1 - r₂))) := by ring
    rw [l, r, cc1, c2', a2, b1]
    linear_combination (1 - u₃) * (1 - u₃) * hsum
