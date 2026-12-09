import UniformTail

namespace OrbitBlocks
open Finset Function

def factor (y : ℕ) : ℚ := if Odd y then (3*(y:ℚ))/(3*y+1) else 1

def invGain (a t : ℕ) : ℚ := ∏ i ∈ range t, factor (T^[i] a)

lemma factor_bounds (y : ℕ) : 0 ≤ factor y ∧ factor y ≤ 1 := by
  unfold factor
  split_ifs
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · norm_num

lemma loss_le (y : ℕ) : 1-factor y ≤ (y:ℚ)⁻¹/3 := by
  by_cases ho : Odd y
  · have hy : 0<(y:ℚ) := by exact_mod_cast ho.pos
    simp only [factor,if_pos ho]
    field_simp
    linarith
  · simp [factor,ho]; positivity

theorem prefix_loss (a t : ℕ) : 1-invGain a t ≤
    (∑ i ∈ range t, ((T^[i] a : ℕ) : ℚ)⁻¹)/3 := by
  induction t with
  | zero => simp [invGain]
  | succ t ih =>
    have step : invGain a (t+1) = invGain a t * factor (T^[t] a) := prod_range_succ ..
    have ub : invGain a t ≤ 1 := Finset.prod_le_one (fun i _ => (factor_bounds _).1)
      (fun i _ => (factor_bounds _).2)
    rw [step,sum_range_succ]
    have h := mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr (factor_bounds (T^[t] a)).2)
    linarith [loss_le (T^[t] a)]

theorem telescope (a t : ℕ) :
    invGain a t * (2:ℚ)^t * (T^[t] a : ℕ) = (3:ℚ)^(odds t a)*a := by
  induction t with
  | zero => simp [invGain,odds]
  | succ t ih =>
    have step : invGain a (t+1) = invGain a t * factor (T^[t] a) := prod_range_succ ..
    rw [step, pow_succ 2, odds_succ,iterate_succ_apply']
    generalize hy : T^[t] a = y at *
    by_cases h : Odd y
    · have hnat : 2*T y = 3*y+1 := by have hh := Nat.odd_iff.mp h; simp [T,hh]; omega
      have hyq : (2:ℚ)*(T y:ℕ) = 3*(y:ℚ)+1 := by exact_mod_cast hnat
      rw [Nat.odd_iff.mp h, pow_succ, factor, if_pos h]
      calc
        _ = (invGain a t * 2^t) * (3*(y:ℚ)/(3*y+1)) * (2*(T y:ℕ)) := by ring
        _ = 3*(invGain a t * 2^t*y) := by rw [hyq]; field_simp
        _ = _ := by rw [ih]; ring
    · have he : y%2=0 := by by_contra hb; exact h (Nat.odd_iff.mpr (by omega))
      have hnat : 2*T y = y := by simp only [T,if_pos he]; omega
      have hyq : (2:ℚ)*(T y:ℕ)=(y:ℚ) := by exact_mod_cast hnat
      rw [he,add_zero,factor,if_neg h,mul_one]
      calc
        _ = (invGain a t*2^t)*(2*(T y:ℕ)) := by ring
        _ = _ := by rw [hyq,ih]

theorem cutoff {a t : ℕ} (distinct : Set.InjOn (fun i => T^[i] a) (range t : Set ℕ))
    (k : ℕ) (large : ∀ i<t, 32^k ≤ T^[i] a) :
    (1-tailBound k/3) * (2:ℚ)^t * (T^[t] a : ℕ) ≤ (3:ℚ)^(odds t a)*a := by
  have full : high a t k = range t := by
    ext i
    simp only [high,mem_filter,mem_range,and_iff_left_iff_imp]
    exact large i
  have h := uniform_tail distinct k
  unfold highMass at h
  rw [full] at h
  have lower : 1-tailBound k/3 ≤ invGain a t := by linarith [prefix_loss a t]
  rw [← telescope a t]
  gcongr

#print axioms cutoff
end OrbitBlocks
