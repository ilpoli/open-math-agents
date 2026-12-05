import OMAStatements.S_mo_245434
import Mathlib

lemma perfect_sq_aux (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    [PerfectRing R p] (P : Ideal R) (hP : P.IsPrime) : P * P = P := by
  refine le_antisymm Ideal.mul_le_left fun x hx => ?_
  obtain ⟨y, hy⟩ := surjective_frobenius R p x
  rw [frobenius_def] at hy
  have hyP : y ∈ P := hP.mem_of_pow_mem p (hy ▸ hx)
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  have hyP' : y ^ (p - 1) ∈ P :=
    Ideal.pow_mem_of_mem P hyP (p - 1) (by have := hp.out.two_le; omega)
  rw [← hy, hp1, pow_succ]
  exact Ideal.mul_mem_mul hyP' hyP

theorem OMA.solution : type_of% @OMA.S_mo_245434.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ I hI hm
    have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) I hI
      (le_of_eq hm) hjac
  · intro R _ p _ _ _ P hP
    exact perfect_sq_aux R p P hP
  · intro R _ _ p _ _ _ P hP
    refine le_antisymm Ideal.mul_le_right ?_
    have hle : P ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hP.ne_top
    calc P = P * P := (perfect_sq_aux R p P hP).symm
      _ ≤ IsLocalRing.maximalIdeal R * P := Ideal.mul_mono_left hle
