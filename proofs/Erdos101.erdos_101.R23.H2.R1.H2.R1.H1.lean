import OMAReductions.R_Erdos101_erdos_101_R23_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R23_H2_R1_H2_R1.H1 := by
  intro c M I w hc hM hI hw hsum
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have split := Finset.sum_filter_add_sum_filter_not I (fun i => c / 2 * (M : ℝ) ≤ (w i : ℝ))
    (fun i => (w i : ℝ))
  have h1 : ∑ i ∈ I.filter (fun i => c / 2 * (M : ℝ) ≤ (w i : ℝ)), (w i : ℝ) ≤
      ((I.filter (fun i => c / 2 * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) * M := by
    calc _ ≤ ∑ i ∈ I.filter (fun i => c / 2 * (M : ℝ) ≤ (w i : ℝ)), (M : ℝ) :=
          Finset.sum_le_sum (fun i hi => by exact_mod_cast hw i (Finset.mem_filter.mp hi).1)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ I.filter (fun i => ¬ c / 2 * (M : ℝ) ≤ (w i : ℝ)), (w i : ℝ) ≤
      ((I.filter (fun i => ¬ c / 2 * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) * (c / 2 * M) := by
    calc _ ≤ ∑ i ∈ I.filter (fun i => ¬ c / 2 * (M : ℝ) ≤ (w i : ℝ)), (c / 2 * (M : ℝ)) :=
          Finset.sum_le_sum (fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((I.filter (fun i => ¬ c / 2 * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) ≤ (M : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_filter_le _ _) hI
  have h4 : ((I.filter (fun i => ¬ c / 2 * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) * (c / 2 * M) ≤
      (M : ℝ) ^ 2 * (c / 2 * M) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have key : (c / 2) * (M : ℝ) ^ 2 * M ≤
      ((I.filter (fun i => c / 2 * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) * M := by
    nlinarith
  exact le_of_mul_le_mul_right key hMr
