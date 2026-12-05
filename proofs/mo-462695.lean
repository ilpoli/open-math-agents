import OMAStatements.S_mo_462695
import Mathlib
open OMA.S_mo_462695 Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_462695.main := by
  intro a
  constructor
  · rintro ⟨C,k,hC,ha⟩
    refine ⟨C,k,hC,?_⟩
    intro b hb
    have h := (hb k).mul_left C
    have hle (n : ℤ) : ‖a n * b n‖ ≤ C * (weight k n * ‖b n‖) := by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
    have hs := Summable.of_norm_bounded h hle
    refine ⟨hs, ?_, ?_⟩
    · calc
        _ ≤ ∑' n, ‖a n * b n‖ := norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' n, C * (weight k n * ‖b n‖) := hs.norm.tsum_le_tsum hle h
        _ = _ := tsum_mul_left
    · rintro χ ⟨M,hM⟩ hχ
      apply tendsto_tsum_of_dominated_convergence (bound := fun n => M * ‖a n * b n‖) (hs.norm.mul_left M)
      · intro n
        simpa using (hχ n).mul (tendsto_const_nhds (x := a n * b n))
      · exact Filter.Eventually.of_forall fun j n => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM j n) (norm_nonneg _)
  · rintro ⟨C,k,hC,h⟩
    refine ⟨C,k,hC,?_⟩
    intro m
    classical
    let b : ℤ → ℂ := fun n => if n = m then 1 else 0
    have hb : Rapid b := by
      intro l
      apply summable_of_ne_finset_zero (s := {m})
      intro n hn
      simp_all [b] 
    have hh := (h b hb).2.1
    have e (n : ℤ) : weight k n * ‖b n‖ = (if n = m then weight k m else 0) := by
      by_cases hn : n = m <;> simp [b, hn]
    simpa [e, b, mul_ite] using hh
