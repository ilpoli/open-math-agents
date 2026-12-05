import OMAReductions.R_Erdos101_erdos_101_R49
import Mathlib

-- Step Erdos101.erdos_101.R49.H1: Routh's cevian area theorem and the one-seventh trisection law.
-- Credit: @faddat

/-!
Each line of `B` is a line through two distinct points, so any three of its points are collinear:
this gives two linear equations for each intersection point `P_i`. In the affine frame of the
triangle (`U = [P - A, C - A]`, `V = [B - A, P - A]`) they are solved explicitly with the Routh
denominators, and the area of `P₁P₂P₃` is the determinant of the `(U, V)` coordinates divided by `Δ`.
-/

namespace OMA.R49H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cz {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨z, rfl⟩ := hZ
  simp only [lm]
  ring

lemma key (a0 a1 b0 b1 c0 c1 p0 p1 q0 q1 s0 s1 r₁ r₂ r₃ : ℝ)
    (hΔ : (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) ≠ 0)
    (k12 : 1 - r₂ + r₁ * r₂ ≠ 0) (k23 : 1 - r₃ + r₂ * r₃ ≠ 0) (k31 : 1 - r₁ + r₃ * r₁ ≠ 0)
    -- P₁ on L₂ (through B and E) and L₃ (through C and F)
    (h2p : (c0 + r₂ * (a0 - c0) - b0) * (p1 - b1) - (c1 + r₂ * (a1 - c1) - b1) * (p0 - b0) = 0)
    (h3p : (a0 + r₃ * (b0 - a0) - c0) * (p1 - c1) - (a1 + r₃ * (b1 - a1) - c1) * (p0 - c0) = 0)
    -- P₂ on L₃ and L₁ (through A and D)
    (h3q : (a0 + r₃ * (b0 - a0) - c0) * (q1 - c1) - (a1 + r₃ * (b1 - a1) - c1) * (q0 - c0) = 0)
    (h1q : (b0 + r₁ * (c0 - b0) - a0) * (q1 - a1) - (b1 + r₁ * (c1 - b1) - a1) * (q0 - a0) = 0)
    -- P₃ on L₁ and L₂
    (h1s : (b0 + r₁ * (c0 - b0) - a0) * (s1 - a1) - (b1 + r₁ * (c1 - b1) - a1) * (s0 - a0) = 0)
    (h2s : (c0 + r₂ * (a0 - c0) - b0) * (s1 - b1) - (c1 + r₂ * (a1 - c1) - b1) * (s0 - b0) = 0) :
    (1 - r₂ + r₁ * r₂) * (1 - r₃ + r₂ * r₃) * (1 - r₁ + r₃ * r₁) *
      ((q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0)) =
      (r₁ * r₂ * r₃ - (1 - r₁) * (1 - r₂) * (1 - r₃)) ^ 2 *
        ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
  have u1 : (1 - r₃ + r₂ * r₃) * ((p0 - a0) * (c1 - a1) - (p1 - a1) * (c0 - a0)) =
      r₂ * r₃ * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
    linear_combination r₃ * h2p + h3p
  have v1 : (1 - r₃ + r₂ * r₃) * ((b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0)) =
      (1 - r₂) * (1 - r₃) * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
    linear_combination -h2p - (1 - r₂) * h3p
  have u2 : (1 - r₁ + r₃ * r₁) * ((q0 - a0) * (c1 - a1) - (q1 - a1) * (c0 - a0)) =
      r₃ * (1 - r₁) * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
    linear_combination -r₃ * h1q + (1 - r₁) * h3q
  have v2 : (1 - r₁ + r₃ * r₁) * ((b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0)) =
      r₁ * r₃ * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
    linear_combination h1q + r₁ * h3q
  have u3 : (1 - r₂ + r₁ * r₂) * ((s0 - a0) * (c1 - a1) - (s1 - a1) * (c0 - a0)) =
      (1 - r₁) * (1 - r₂) * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
    linear_combination -h1s - (1 - r₁) * h2s
  have v3 : (1 - r₂ + r₁ * r₂) * ((b0 - a0) * (s1 - a1) - (b1 - a1) * (s0 - a0)) =
      r₁ * (1 - r₂) * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
    linear_combination (1 - r₂) * h1s - r₁ * h2s
  have hX : ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) *
      ((q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0)) =
      (((q0 - a0) * (c1 - a1) - (q1 - a1) * (c0 - a0)) -
          ((p0 - a0) * (c1 - a1) - (p1 - a1) * (c0 - a0))) *
        (((b0 - a0) * (s1 - a1) - (b1 - a1) * (s0 - a0)) -
          ((b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0))) -
      (((b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0)) -
          ((b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0))) *
        (((s0 - a0) * (c1 - a1) - (s1 - a1) * (c0 - a0)) -
          ((p0 - a0) * (c1 - a1) - (p1 - a1) * (c0 - a0))) := by
    ring
  generalize (q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0) = X at hX ⊢
  generalize (p0 - a0) * (c1 - a1) - (p1 - a1) * (c0 - a0) = U1 at u1 hX
  generalize (b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0) = V1 at v1 hX
  generalize (q0 - a0) * (c1 - a1) - (q1 - a1) * (c0 - a0) = U2 at u2 hX
  generalize (b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0) = V2 at v2 hX
  generalize (s0 - a0) * (c1 - a1) - (s1 - a1) * (c0 - a0) = U3 at u3 hX
  generalize (b0 - a0) * (s1 - a1) - (b1 - a1) * (s0 - a0) = V3 at v3 hX
  generalize (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) = D at *
  apply mul_left_cancel₀ hΔ
  rw [show D * ((1 - r₂ + r₁ * r₂) * (1 - r₃ + r₂ * r₃) * (1 - r₁ + r₃ * r₁) * X) =
    (1 - r₂ + r₁ * r₂) * (1 - r₃ + r₂ * r₃) * (1 - r₁ + r₃ * r₁) * (D * X) by ring, hX]
  linear_combination (1 - r₃ + r₂ * r₃) * ((1 - r₂ + r₁ * r₂) * V3 * u2 + (r₃ * (1 - r₁)) * D * v3) - (1 - r₂ + r₁ * r₂) * ((1 - r₃ + r₂ * r₃) * V1 * u2 + (r₃ * (1 - r₁)) * D * v1) - (1 - r₁ + r₃ * r₁) * ((1 - r₂ + r₁ * r₂) * V3 * u1 + (r₂ * r₃) * D * v3) - (1 - r₃ + r₂ * r₃) * ((1 - r₁ + r₃ * r₁) * V2 * u3 + ((1 - r₁) * (1 - r₂)) * D * v2) + (1 - r₂ + r₁ * r₂) * ((1 - r₁ + r₃ * r₁) * V2 * u1 + (r₂ * r₃) * D * v2) + (1 - r₁ + r₃ * r₁) * ((1 - r₃ + r₂ * r₃) * V1 * u3 + ((1 - r₁) * (1 - r₂)) * D * v1)

end OMA.R49H1Proof

open OMA.R49H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R49.H1 := by
  intro S B hB A B₀ C P₁ P₂ P₃ hΔ L₁ hL₁ L₂ hL₂ L₃ hL₃ r₁ r₂ r₃ k12 k23 k31
    hA1 hD1 hB2 hE2 hC3 hF3 hP12 hP13 hP23 hP21 hP31 hP32
  have l1 := hB L₁ hL₁
  have l2 := hB L₂ hL₂
  have l3 := hB L₃ hL₃
  have h2p := cz l2 hB2 hE2 hP12
  have h3p := cz l3 hC3 hF3 hP13
  have h3q := cz l3 hC3 hF3 hP23
  have h1q := cz l1 hA1 hD1 hP21
  have h1s := cz l1 hA1 hD1 hP31
  have h2s := cz l2 hB2 hE2 hP32
  simp only [lm] at h2p h3p h3q h1q h1s h2s
  have main := key (A 0) (A 1) (B₀ 0) (B₀ 1) (C 0) (C 1) (P₁ 0) (P₁ 1) (P₂ 0) (P₂ 1)
    (P₃ 0) (P₃ 1) r₁ r₂ r₃ hΔ k12 k23 k31 h2p h3p h3q h1q h1s h2s
  refine ⟨main, fun e1 e2 e3 => ?_⟩
  subst e1 e2 e3
  linear_combination (729 / 49 : ℝ) * main
