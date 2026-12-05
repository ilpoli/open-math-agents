import OMAStatements.S_mo_498671
import Mathlib
open OMA.S_mo_498671

theorem OMA.solution : type_of% @OMA.S_mo_498671.main := by
  rintro ⟨p, hp, hs⟩
  let f : ℤ → ℚ := fun n => n
  have hf : IsDist f := by
    refine ⟨2, ?_⟩
    funext n
    change (((n+1+1 : ℤ) : ℚ) - ((n+1 : ℤ) : ℚ)) - (((n+1 : ℤ) : ℚ) - (n : ℚ)) = 0
    push_cast
    ring
  obtain ⟨a, ha⟩ := hs f hf
  have h : ∀ x : TorusQ, p x 0 = p x 1 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hu hv
    | single n c =>
      have he : (Finsupp.single n c : TorusQ) = c • Finsupp.single n (1 : ℚ) := by simp
      rw [he, map_smul, hp]
      rfl
  have hh := h a
  rw [ha] at hh
  norm_num [f] at hh
