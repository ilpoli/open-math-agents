import LTSReverse.ShevelevPeriod

namespace Shevelev
open Function OMA.S_oeis_a261690

def dividesAt (n : ℕ) : Prop := n%3=1 ∧ ¬3 ∣ (n-1)/3
instance (n : ℕ) : Decidable (dividesAt n) := by unfold dividesAt; infer_instance

theorem step_if (n : ℕ) : step n = if dividesAt n then (n-1)/3 else 2*n := rfl

def phase (n : ℕ) := R ((if n%3=1 then n else 2*n)/3)

theorem good_step {n : ℕ} (h : ¬3 ∣ n) : ¬3 ∣ step n := by
  unfold step; split_ifs <;> omega

theorem phase_divide {n : ℕ} (h : dividesAt n) : phase (step n)=R (phase n) := by
  have hn := h.1
  have hv := h.2
  rw [step_if,if_pos h]
  unfold phase
  congr 1
  unfold R
  split_ifs <;> omega

theorem phase_double {n : ℕ} (hn : ¬3 ∣ n) (h : ¬ dividesAt n) :
    phase (step n)=phase n := by
  rw [step_if,if_neg h]
  unfold dividesAt at h
  unfold phase R
  split_ifs <;> omega

theorem phase_pos {n : ℕ} (hn : ¬3 ∣ n) (large : 4<n) : 0<phase n := by
  unfold phase R; split_ifs <;> omega

def divisions : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => (if dividesAt n then 1 else 0)+divisions k (step n)

theorem count_le (p n : ℕ) : divisions p n ≤ p := by
  induction p generalizing n with
  | zero => simp [divisions]
  | succ p ih => have := ih (step n); unfold divisions; split_ifs <;> omega

theorem phase_iter (p n : ℕ) (hn : ¬3 ∣ n) :
    phase (step^[p] n)=R^[divisions p n] (phase n) := by
  induction p generalizing n with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ_apply,ih _ (good_step hn),divisions]
    by_cases h : dividesAt n
    · rw [if_pos h,Nat.add_comm,iterate_succ_apply,phase_divide h]
    · rw [if_neg h,zero_add,phase_double hn h]

theorem no_divisions {p n} (h : divisions p n=0) : step^[p] n=2^p*n := by
  induction p generalizing n with
  | zero => simp
  | succ p ih =>
    simp only [divisions,Nat.add_eq_zero_iff] at h
    have nd : ¬ dividesAt n := by intro hh; simp [hh] at h
    rw [iterate_succ_apply,ih h.2,step_if,if_neg nd,pow_succ]; ring

theorem raw_slope (p n : ℕ) :
    3^divisions p n*step^[p] n ≤ 2^(p-divisions p n)*n := by
  induction p generalizing n with
  | zero => simp [divisions]
  | succ k ih =>
    let e := divisions k (step n)
    have h := ih (step n)
    change 3^e*step^[k] (step n) ≤ 2^(k-e)*step n at h
    have le : e ≤ k := count_le k _
    rw [iterate_succ_apply,divisions]
    by_cases hp : dividesAt n
    · rw [if_pos hp,show 1+divisions k (step n)=e+1 by omega,pow_succ,
          show k+1-(e+1)=k-e by omega]
      have localBound : 3*step n ≤ n := by rw [step_if,if_pos hp]; omega
      calc
        _ = 3*(3^e*step^[k] (step n)) := by ring
        _ ≤ 3*(2^(k-e)*step n) := Nat.mul_le_mul_left _ h
        _ = 2^(k-e)*(3*step n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ localBound
    · rw [if_neg hp,zero_add]
      change 3^e*step^[k] (step n) ≤ 2^(k+1-e)*n
      rw [show k+1-e=(k-e)+1 by omega,pow_succ]
      calc
        _ ≤ 2^(k-e)*step n := h
        _ = _ := by rw [step_if,if_neg hp]; ring

/-- Turn any certified initial range for R into an exclusion for actual
periods in the registered iteration. -/
theorem raw_period_of_range (base : ∀ v, v<10^10 → Reaches R 0 v)
    {p n : ℕ} (hp : 0<p) (hn : ¬3 ∣ n) (hbig : 4<n) (cycle : step^[p] n=n) :
    190537 ≤ divisions p n ∧ 492531 ≤ p := by
  let d := divisions p n
  let v := phase n
  have positive : 0<v := phase_pos hn hbig
  have dpos : 0<d := by
    by_contra! h
    have eq := no_divisions (show divisions p n=0 by omega)
    rw [cycle] at eq
    have gt : 1<(2:ℕ)^p := one_lt_pow₀ (by decide) (by omega)
    nlinarith
  have cyc : R^[d] v=v := by simpa only [cycle] using (phase_iter p n hn).symm
  have large (i : ℕ) : 10^10 ≤ R^[i] v := by
    by_contra! h
    obtain ⟨k,hk⟩ := base _ h
    exact cycle_not_zero positive dpos cyc ⟨k+i,by rwa [iterate_add_apply]⟩
  have gap := period_gap dpos cyc large
  have rhs := raw_slope p n
  rw [cycle] at rhs
  have slope : 3^d ≤ 2^(p-d) := (mul_le_mul_iff_left₀ (by omega : 0<n)).mp rhs
  have low : (2:ℕ)^301993 < 3^190537 := by decide +kernel
  have e := low.trans_le ((Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) gap).trans slope)
  have := (pow_lt_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp e
  exact ⟨gap,by omega⟩

end Shevelev
#print axioms Shevelev.raw_period_of_range
