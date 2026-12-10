import ReverseCost
import ExitCriterion

/-! Any fresh entry from below late in an uninterrupted odd rise requires more than double its length. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Replay TwoRunClock.Sieve

private theorem positive {n : ℕ} (h : 0<n) : 0<T n := by unfold T; split <;> omega

/-- At every even positive departure the shifted height decreases by
a factor of at least 3/2. Every odd departure increases it by exactly 3/2. -/
private theorem visitor_gain (j m : ℕ) (hm : 0 < m) :
    c^(j-odds j m)*((T^[j]) m+1:ℚ) ≤ c^(odds j m)*(m+1:ℚ) := by
  induction j generalizing m with
  | zero => simp [odds]
  | succ j ih =>
    have prev := ih (T m) (positive hm)
    have le := odds_le j (T m)
    rw [iterate_succ_apply,odds]
    by_cases ev : m%2=0
    · simp only [ev,if_true,Nat.add_zero]
      rw [show j+1-odds j (T m)=(j-odds j (T m))+1 by omega,pow_succ]
      have h : 3*(T m+1)≤2*(m+1) := by simp only [T,ev,if_true]; omega
      have hh : c*((T m:ℚ)+1) ≤ m+1 := by
        have hq : (3:ℚ)*(T m+1)≤2*(m+1) := by exact_mod_cast h
        unfold c; linarith
      calc
        _ = c*(c^(j-odds j (T m))*((T^[j]) (T m)+1:ℚ)) := by ring
        _ ≤ c*(c^(odds j (T m))*(T m+1:ℚ)) := mul_le_mul_of_nonneg_left prev (by norm_num [c])
        _ = c^(odds j (T m))*(c*(T m+1:ℚ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by unfold c; positivity)
    · simp only [ev,if_false,Nat.add_sub_add_right,pow_succ]
      have h : 2*(T m+1)=3*(m+1) := by simp only [T,ev,if_false]; omega
      have hh : (T m:ℚ)+1=c*(m+1:ℚ) := by
        have hq : (2:ℚ)*(T m+1)=3*(m+1) := by exact_mod_cast h
        unfold c; linarith
      rw [hh,←mul_assoc] at prev
      exact prev

theorem fresh_cost {r u m j : ℕ} (hu : 0<u) (hm : 0 < m) (small : m < 2^r*u-1)
    (even : ((T^[j]) m)%2=0)
    (hit : (T^[j+1]) m=3^r*u-1) :
    r+2 ≤ 2*((j+1)-odds (j+1) m) ∧
    r+((j+1)-odds (j+1) m)<odds (j+1) m ∧ 2*r+3≤j+1 := by
  let o := odds (j+1) m
  let e := (j+1)-o
  have po : 0<3^r*u := by positivity
  have h2 : 0<2^r*u := by positivity
  have val : (T^[j+1]) m+1=3^r*u := by omega
  have hval : ((T^[j+1]) m:ℚ)+1=3^r*u := by exact_mod_cast val
  have smaller : (m:ℚ)+1<2^r*u := by exact_mod_cast (show m+1<2^r*u by omega)
  have bound := visitor_gain (j+1) m hm
  change c^e*(_+1)≤c^o*(_+1) at bound
  rw [hval] at bound
  have mul := bound.trans_lt (mul_lt_mul_of_pos_left smaller (by unfold c; positivity))
  have eq : c^e*((3:ℚ)^r*u) = c^(e+r)*(2^r*u) := by
    unfold c; rw [pow_add,div_pow,div_pow]; field_simp
  rw [eq] at mul
  have lt := lt_of_mul_lt_mul_right mul (by positivity : (0:ℚ) ≤ 2^r*u)
  have surplus : e+r < o := (pow_lt_pow_iff_right₀ (by norm_num [c] : (1:ℚ)<c)).mp lt
  have dv : 3^r ∣ (T^[j+1]) m+1 := ⟨u,val⟩
  have cost := even_arrival_cost even (show r≤odds (j+1) m by change r≤o; omega) dv
  change r+2≤2*e at cost
  have le : o≤j+1 := odds_le _ _
  refine ⟨cost,by change r+e < o; omega,?_⟩
  dsimp [e] at *; omega

/-- An equal endpoint at a late climb date is inherited from the preceding
date unless the visitor has spent at least 2r+3 steps. -/
theorem peel {r u m j : ℕ} (hu : 0<u) (hr : 0<r) (hm : 0 < m) (small : m < 2^r*u-1)
    (clock : j+1<2*r+3) (hit : (T^[j+1]) m=3^r*u-1) :
    (T^[j]) m=2*(3^(r-1)*u)-1 := by
  have odd : ((T^[j]) m)%2≠0 := by
    intro he
    have := (fresh_cost hu hm small he hit).2.2
    omega
  rw [iterate_succ_apply'] at hit
  have eq : 2*(T^[j+1]) m=3*(T^[j]) m+1 := by
    rw [iterate_succ_apply']; simp only [T,odd,if_false]; omega
  have ph : 3^r*u=3*(3^(r-1)*u) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [pow_succ]; simp; ring
  rw [iterate_succ_apply',hit,ph] at eq
  have p : 0<3^(r-1)*u := by positivity
  omega

#print axioms fresh_cost
#print axioms peel
end CrestEntry
