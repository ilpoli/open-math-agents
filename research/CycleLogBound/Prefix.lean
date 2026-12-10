import Gap
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

/-! The finite-prefix estimate extends the multiplicative argument in the
cycle reduction by @aaddbda to every prefix staying above its start. -/
namespace CycleLogBound
open Function CollatzConjecture OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

def oddSteps (m t : ℕ) : ℕ :=
      ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
def evenSteps (m t : ℕ) : ℕ :=
      ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card

theorem upper_product (m t : ℕ) (hmall : ∀ i ≤ t, m ≤ collatzStep^[i] m) : 2 ^ (evenSteps m t) * m ^ (oddSteps m t) * collatzStep^[t] m ≤
    (3 * m + 1) ^ (oddSteps m t) * m := by
  induction t with
  | zero => simp [oddSteps, evenSteps]
  | succ t ih =>
    have ih := ih (fun i hi => hmall i (by omega))
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (collatzStep^[t] m) with hp | hp
    · have ho_succ : oddSteps m (t + 1) = oddSteps m t := by
        dsimp [oddSteps]
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      have he_succ : evenSteps m (t + 1) = evenSteps m t + 1 := by
        dsimp [evenSteps]
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
          Finset.card_insert_of_notMem (by simp)]
      have hstep : collatzStep (collatzStep^[t] m) = collatzStep^[t] m / 2 :=
        collatzStep_even hp
      have hdiv : 2 * (collatzStep^[t] m / 2) = collatzStep^[t] m := by omega
      rw [ho_succ, he_succ, hstep, pow_succ]
      calc
        2 ^ evenSteps m t * 2 * m ^ oddSteps m t * (collatzStep^[t] m / 2)
            = 2 ^ evenSteps m t * m ^ oddSteps m t * (2 * (collatzStep^[t] m / 2)) := by ring
        _ = 2 ^ evenSteps m t * m ^ oddSteps m t * collatzStep^[t] m := by rw [hdiv]
        _ ≤ (3 * m + 1) ^ oddSteps m t * m := ih
    · have ho_succ : oddSteps m (t + 1) = oddSteps m t + 1 := by
        dsimp [oddSteps]
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
          Finset.card_insert_of_notMem (by simp)]
      have he_succ : evenSteps m (t + 1) = evenSteps m t := by
        dsimp [evenSteps]
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      have hstep : collatzStep (collatzStep^[t] m) = 3 * collatzStep^[t] m + 1 :=
        collatzStep_odd hp
      have hmx : m * (3 * collatzStep^[t] m + 1) ≤ (3 * m + 1) * collatzStep^[t] m := by
        nlinarith [hmall t (by omega)]
      rw [ho_succ, he_succ, hstep, pow_succ, pow_succ]
      calc
        2 ^ evenSteps m t * (m ^ oddSteps m t * m) * (3 * collatzStep^[t] m + 1)
            = 2 ^ evenSteps m t * m ^ oddSteps m t * (m * (3 * collatzStep^[t] m + 1)) := by ring
        _ ≤ 2 ^ evenSteps m t * m ^ oddSteps m t * ((3 * m + 1) * collatzStep^[t] m) :=
            Nat.mul_le_mul_left _ hmx
        _ = (3 * m + 1) * (2 ^ evenSteps m t * m ^ oddSteps m t * collatzStep^[t] m) := by ring
        _ ≤ (3 * m + 1) * ((3 * m + 1) ^ oddSteps m t * m) := Nat.mul_le_mul_left _ ih
        _ = (3 * m + 1) ^ oddSteps m t * (3 * m + 1) * m := by ring

theorem log_upper {m k : ℕ} (hmpos : 0 < m)
    (hprod : 2^(evenSteps m k)*m^(oddSteps m k) ≤ (3*m+1)^(oddSteps m k)) : (evenSteps m k : ℝ) * Real.log 2 - (oddSteps m k : ℝ) * Real.log 3 ≤
    (oddSteps m k : ℝ) / (3 * (m : ℝ)) := by
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (evenSteps m k) * (m : ℝ) ^ (oddSteps m k) := by positivity
  have hpos2 : (0 : ℝ) < ((3 * m + 1 : ℕ) : ℝ) ^ (oddSteps m k) := by positivity
  have hprodR : ((2 : ℝ) ^ (evenSteps m k) * (m : ℝ) ^ (oddSteps m k)) ≤
      ((3 * m + 1 : ℕ) : ℝ) ^ (oddSteps m k) := by exact_mod_cast hprod
  have hl := Real.log_le_log hpos1 hprodR
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hfactor : (3 * (m : ℝ) + 1) =
      3 * (m : ℝ) * (1 + 1 / (3 * (m : ℝ))) := by
    field_simp
  have hlogfactor : Real.log (3 * (m : ℝ) + 1) =
      Real.log 3 + Real.log (m : ℝ) + Real.log (1 + 1 / (3 * (m : ℝ))) := by
    rw [hfactor, Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
      Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
  have hbound := Real.log_le_sub_one_of_pos
    (by positivity : (0 : ℝ) < 1 + 1 / (3 * (m : ℝ)))
  rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))] at hl
  simp only [Real.log_pow] at hl
  have hcast : ((3 * m + 1 : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by norm_num
  rw [hcast, hlogfactor] at hl
  have hbound' : Real.log (1 + 1 / (3 * (m : ℝ))) ≤ 1 / (3 * (m : ℝ)) := by
    nlinarith [hbound]
  have hdiff : (evenSteps m k : ℝ) * Real.log 2 - (oddSteps m k : ℝ) * Real.log 3 ≤
      (oddSteps m k : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) := by
    linear_combination hl
  calc
    (evenSteps m k : ℝ) * Real.log 2 - (oddSteps m k : ℝ) * Real.log 3 ≤
        (oddSteps m k : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) := hdiff
    _ ≤ (oddSteps m k : ℝ) / (3 * (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hbound'
        (by positivity : (0 : ℝ) ≤ (oddSteps m k : ℝ))
      simpa [div_eq_mul_inv] using hmul

theorem prefix_minimum {m k : ℕ} (hm : 0 < m) (hs : ∀ i ≤ k, m ≤ collatzStep^[i] m)
    (ho : 2 ≤ oddSteps m k) (hc : 3 ^ (oddSteps m k) < 2 ^ (evenSteps m k)) :
    3*m ≤ 2^79 * (oddSteps m k)^17 := by
  have prod := upper_product m k hs
  have p := Nat.mul_le_mul_left (2^(evenSteps m k)*m^(oddSteps m k)) (hs k le_rfl)
  have reduced := Nat.le_of_mul_le_mul_right (p.trans prod) hm
  have low := log_gap (oddSteps m k) (evenSteps m k) ho hc
  have high := log_upper hm reduced
  have h := (div_le_div_iff₀ (by positivity) (by positivity)).mp (low.trans high)
  rw [one_mul] at h
  exact_mod_cast (show 3*(m:ℝ)≤(2:ℝ)^79*(oddSteps m k:ℝ)^17 by
    calc
      _ ≤ (oddSteps m k:ℝ)*((2:ℝ)^79*(oddSteps m k:ℝ)^16) := h
      _ = _ := by ring)

theorem registry_gap : H1 := by
  intro K N hk hp
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (log_gap K N hk hp)
  apply mul_le_mul (by norm_num) (pow_le_pow_right₀ (by exact_mod_cast (show 1≤K by omega)) (by decide)) <;> positivity

#print axioms prefix_minimum
#print axioms registry_gap
end CycleLogBound
