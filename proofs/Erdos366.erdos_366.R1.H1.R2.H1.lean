import OMAReductions.R_Erdos366_erdos_366_R1_H1_R2
import Mathlib

/-! From `c d ^ 3 = b ^ 3 a ^ 2 + 1`: `(b c d) ^ 3 = b ^ 3 c ^ 2 (c d ^ 3) = (b ^ 3 c a) ^ 2 + b ^ 3 c ^ 2`;
the second identity is a polynomial identity. -/

namespace OMA.Erdos366R1H1R2H1

theorem key (a b c d : ℕ) (h : c * d ^ 3 = b ^ 3 * a ^ 2 + 1) :
    (b * c * d) ^ 3 = (b ^ 3 * c * a) ^ 2 + b ^ 3 * c ^ 2 ∧
      (b * a * d) ^ 6 * (b ^ 3 * c ^ 2) = (b ^ 3 * a ^ 2) ^ 3 * (c * d ^ 3) ^ 2 := by
  constructor
  · have e : (b * c * d) ^ 3 = b ^ 3 * c ^ 2 * (c * d ^ 3) := by ring
    rw [e, h]; ring
  · ring

end OMA.Erdos366R1H1R2H1

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1_H1_R2.H1 := by
  intro a b c d _ _ _ _ h
  exact OMA.Erdos366R1H1R2H1.key a b c d h
