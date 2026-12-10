import Known
import Gap

/-! Effective bounds for a counterexample to Terras's first-crossing conjecture. -/
namespace TerrasOrder
open OMA.S_oeis_a126241 Function

def depth (u : ℕ) := Nat.log 2 (3^u)+1

theorem crossing_depth {n d : ℕ} (h : IsCoefTime n d) : d=depth (oddSteps n d) := by
  obtain ⟨hit,early⟩ := h
  have pos : 0 < d := by
    by_contra! hz
    obtain rfl : d=0 := by omega
    simpa [oddSteps] using hit
  obtain ⟨k,rfl⟩ : ∃ k,d=k+1 := ⟨d-1,by omega⟩
  have prev := early k (by omega)
  have mono : oddSteps n k ≤ oddSteps n (k+1) := by rw [OMA.A126241H1.oddSteps_succ];omega
  have lower := prev.trans (Nat.pow_le_pow_right (by decide : 0<3) mono)
  have exactLog := Nat.log_eq_of_pow_le_of_lt_pow lower hit
  simp [depth,exactLog]

private theorem prefix_product (n d : ℕ) (floor : ∀ i<d, n≤T^[i] n) :
    2^d*n^(oddSteps n d)*T^[d] n ≤ (3*n+1)^(oddSteps n d)*n := by
  induction d with
  | zero => simp [oddSteps]
  | succ d ih =>
    have prev := ih (fun i hi => floor i (by omega))
    let x := T^[d] n
    let u := oddSteps n d
    have low : n≤x := floor d (by omega)
    rw [iterate_succ_apply',OMA.A126241H1.oddSteps_succ]
    change 2^(d+1)*n^(u+(if x%2=1 then 1 else 0))*T x ≤ (3*n+1)^(u+(if x%2=1 then 1 else 0))*n
    change 2^d*n^u*x≤(3*n+1)^u*n at prev
    rcases Nat.mod_two_eq_zero_or_one x with ev | od
    · have step : 2*T x=x := by simp [T,ev];omega
      rw [if_neg (by omega : ¬x%2=1),Nat.add_zero,pow_succ]
      calc
        _ = 2^d*n^u*(2*T x) := by ring
        _ ≤ _ := by rw [step];exact prev
    · have step : 2*T x=3*x+1 := by unfold T;rw [if_neg (by omega)];omega
      have growth : n*(3*x+1) ≤ (3*n+1)*x := by nlinarith
      rw [if_pos od,pow_succ,pow_succ,pow_succ]
      calc
        _ = 2^d*n^u*(n*(2*T x)) := by ring
        _ ≤ 2^d*n^u*((3*n+1)*x) := step ▸ Nat.mul_le_mul_left _ growth
        _ = (3*n+1)*(2^d*n^u*x) := by ring
        _ ≤ (3*n+1)*((3*n+1)^u*n) := Nat.mul_le_mul_left _ prev
        _ = _ := by ring

private theorem log_upper {m u d : ℕ} (hmpos : 0 < m)
    (hprod : 2^(d)*m^(u) ≤ (3*m+1)^(u)) : (d : ℝ) * Real.log 2 - (u : ℝ) * Real.log 3 ≤
    (u : ℝ) / (3 * (m : ℝ)) := by
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (d) * (m : ℝ) ^ (u) := by positivity
  have hpos2 : (0 : ℝ) < ((3 * m + 1 : ℕ) : ℝ) ^ (u) := by positivity
  have hprodR : ((2 : ℝ) ^ (d) * (m : ℝ) ^ (u)) ≤
      ((3 * m + 1 : ℕ) : ℝ) ^ (u) := by exact_mod_cast hprod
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
  have hdiff : (d : ℝ) * Real.log 2 - (u : ℝ) * Real.log 3 ≤
      (u : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) := by
    linear_combination hl
  calc
    (d : ℝ) * Real.log 2 - (u : ℝ) * Real.log 3 ≤
        (u : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) := hdiff
    _ ≤ (u : ℝ) / (3 * (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hbound'
        (by positivity : (0 : ℝ) ≤ (u : ℝ))
      simpa [div_eq_mul_inv] using hmul

def ceiling (u : ℕ) := u*2^(depth u)/(3*(2^(depth u)-3^u))

theorem counterexample_bound {n d : ℕ} (hn : 2≤n) (first : IsCoefTime n d) (miss : n≤T^[d] n) :
    let u := oddSteps n d
    2≤u ∧ n≤ceiling u ∧ 3*n≤2^79*u^17 := by
  let u := oddSteps n d
  change 2≤u ∧ n≤ceiling u ∧ 3*n≤2^79*u^17
  have hn0 : 0<n := by omega
  have floor : ∀ i<d, n≤T^[i] n := by
    intro i hi
    by_cases hz : i=0
    · subst i;simp
    · exact ((OMA.A126241H1.main n hn d).2 first).2 i (by omega) hi
  have prod : 2^d*n^u ≤ (3*n+1)^u := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (2^d*n^u) miss).trans (prefix_product n d floor)) hn0
  have less : 3^u<2^d := first.1
  have hu : 2≤u := by
    by_contra! small
    interval_cases u <;> simp_all <;> nlinarith
  have upper := log_upper hn0 prod
  have lower := CycleLogBound.log_gap u d hu less
  have poly := (div_le_div_iff₀ (by positivity) (by positivity)).mp (lower.trans upper)
  rw [one_mul] at poly
  have polynomial : 3*n≤2^79*u^17 := by
    exact_mod_cast (show 3*(n:ℝ)≤(2:ℝ)^79*(u:ℝ)^17 by
      calc _ ≤ (u:ℝ)*((2:ℝ)^79*(u:ℝ)^16) := poly
           _ = _ := by ring)
  refine ⟨hu,?_,polynomial⟩
  have pd : (0:ℝ)<(2:ℝ)^d := by positivity
  have pt : (0:ℝ)<(3:ℝ)^u := by positivity
  have near := Real.one_sub_inv_le_log_of_pos (div_pos pd pt)
  rw [inv_div,Real.log_div pd.ne' pt.ne',Real.log_pow,Real.log_pow] at near
  have r := near.trans upper
  have scaled : (2:ℝ)^d-3^u≤((u:ℝ)/(3*n))*2^d := by
    apply (div_le_iff₀ pd).mp
    rwa [sub_div,div_self pd.ne']
  have rm : (0:ℝ)<3*n := by positivity
  have res : ((2:ℝ)^d-3^u)*(3*n)≤u*2^d := by
    calc _ ≤ (((u:ℝ)/(3*n))*2^d)*(3*n) := mul_le_mul_of_nonneg_right scaled rm.le
         _ = _ := by field_simp
  have hnat : (2^d-3^u)*(3*n)≤u*2^d := by
    exact_mod_cast (by simpa [Nat.cast_sub less.le] using res : ((2^d-3^u:ℕ):ℝ)*(3*n)≤u*2^d)
  rw [ceiling,←(crossing_depth first : d=depth u)]
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith only [hnat]

#print axioms counterexample_bound
end TerrasOrder
