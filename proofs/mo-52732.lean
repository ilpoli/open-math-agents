import OMAStatements.S_mo_52732
import Mathlib

/-!
A Lebesgue integrable function is Henstock–Kurzweil integrable with the same integral
(`MeasureTheory.IntegrableOn.hasBoxIntegral`, as the Henstock parameters have `bRiemann = false`);
the box `(0,1]²` and the square `[0,1]²` differ by a null set.
-/

open OMA.S_mo_52732 MeasureTheory

namespace OMA.P_mo_52732

theorem final : ∀ f : (Fin 2 → ℝ) → ℝ, (∀ x, 0 ≤ f x) →
    MeasureTheory.IntegrableOn f (Set.Icc (0 : Fin 2 → ℝ) 1) MeasureTheory.volume →
    BoxIntegral.HasIntegral unitSquare BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume
      (∫ x in Set.Icc (0 : Fin 2 → ℝ) 1, f x) := by
  intro f _ hf
  have hIcc : BoxIntegral.Box.Icc unitSquare = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    rw [BoxIntegral.Box.Icc_def]; rfl
  have hae := BoxIntegral.Box.coe_ae_eq_Icc (I := unitSquare)
  rw [hIcc] at hae
  have hf' : IntegrableOn f unitSquare volume := hf.congr_set_ae hae
  have h := hf'.hasBoxIntegral BoxIntegral.IntegrationParams.Henstock rfl
  rwa [setIntegral_congr_set hae] at h

end OMA.P_mo_52732

theorem OMA.solution : type_of% @OMA.S_mo_52732.main :=
  OMA.P_mo_52732.final
