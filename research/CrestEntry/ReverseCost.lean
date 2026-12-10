import Replay

/-! A squared-height bound on first entry to a Collatz crest from the even predecessor. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Replay

/-- The factor 8 absorbs the last odd inverse from 4 to 3 in the signed reference. -/
def energy (b : ℕ) := (if b%3=0 then 8 else 9)*b^2

private def Safe (b : ℕ) := 2≤b ∧ b≠5 ∧ b≠7 ∧ b≠10

private theorem floor_energy {b : ℕ} (h : Safe b) : 36≤energy b := by
  obtain ⟨le,_,_,_⟩ := h
  by_cases eq : b=2
  · subst b; decide
  unfold energy
  split <;> nlinarith [show 3≤b by omega, sq_nonneg (b:ℤ)]

private theorem safe_double {b : ℕ} (h : Safe b) : Safe (2*b) := by
  unfold Safe at *; omega

private theorem energy_double (b : ℕ) : energy (2*b)=4*energy b := by
  unfold energy
  have eq : (2*b)%3=0 ↔ b%3=0 := by omega
  rw [if_congr eq rfl rfl]; ring

private theorem safe_odd {b u : ℕ} (h : Safe b) (eq : 3*u=2*b+1) : Safe u := by
  unfold Safe at *; omega

private theorem energy_odd {b u : ℕ} (h : Safe b) (eq : 3*u=2*b+1) :
    2*energy u≤energy b := by
  obtain ⟨lo,_,seven,_⟩ := h
  by_cases small : b=4
  · subst b; have : u=3 := by omega
    subst u; decide
  have hb : 9≤b := by omega
  have rem : b%3≠0 := by omega
  have sq : 9*u^2=(2*b+1)^2 := by nlinarith only [congrArg (·^2) eq]
  have mag : 2*u^2≤b^2 := by nlinarith [Nat.mul_le_mul_right b hb]
  simp only [energy,if_neg rem]
  split <;> nlinarith only [mag]

private theorem counts (j m : ℕ) :
    odds (j+1) m=odds j m+(if ((T^[j]) m)%2=0 then 0 else 1) := by
  rw [odds_add]; simp [odds]

/-- Replay a prefix backwards at -b until h odd inverse steps have been
taken. The congruence guarantees every required division is integral. -/
private theorem cut_cost (j m h b : ℕ) (hb : Safe b) (hc : h≤odds j m)
    (div : 3^h ∣ (T^[j]) m+b) :
    2^h*36 ≤ 4^(j-odds j m)*energy b := by
  induction j generalizing h b with
  | zero =>
    have : h=0 := by simpa [odds] using hc
    subst h; simpa [odds] using floor_energy hb
  | succ j ih =>
    by_cases zero : h=0
    · subst h
      simpa only [pow_zero,one_mul] using
        (floor_energy hb).trans (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
    let x := (T^[j]) m
    rw [iterate_succ_apply'] at div
    change 3^(k+1) ∣ T x+b at div
    have cnt := counts j m
    change odds (j+1) m=odds j m+(if x%2=0 then 0 else 1) at cnt
    have le := odds_le j m
    by_cases ex : x%2=0
    · simp only [if_pos ex,Nat.add_zero] at cnt
      have ex' : x=2*T x := by simp only [T,ex,if_true]; omega
      have dv : 3^(k+1) ∣ x+2*b := by
        rw [show x+2*b=2*(T x+b) by omega]
        exact dvd_mul_of_dvd_right div _
      have bound := ih (k+1) (2*b) (safe_double hb) (by omega) dv
      rw [cnt,show j+1-odds j m=(j-odds j m)+1 by omega,pow_succ (4:ℕ) (j-odds j m)]
      rw [energy_double] at bound
      simpa only [mul_assoc] using bound
    · rw [if_neg ex] at cnt
      have step : 2*T x=3*x+1 := by simp only [T,ex,if_false]; omega
      obtain ⟨v,hv⟩ := div
      rw [pow_succ (3:ℕ) k,show 3^k*3*v=3*(3^k*v) by ring] at hv
      let u := (2*b+1)/3
      have ub : 3*u=2*b+1 := by dsimp [u]; omega
      have dv : 3^k ∣ x+u := ⟨2*v,by rw [show 3^k*(2*v)=2*(3^k*v) by ring]; omega⟩
      have bound := ih k u (safe_odd hb ub) (by omega) dv
      have upper := Nat.mul_le_mul_left (4^(j-odds j m)) (energy_odd hb ub)
      rw [cnt,show j+1-(odds j m+1)=j-odds j m by omega,pow_succ]
      nlinarith only [bound,upper]

/-- An incoming path ending with a halving needs at least one initial
reverse doubling and at least one further doubling per pair of odd inverses, whenever its endpoint is -1 modulo 3^r. -/
theorem even_arrival_cost {j m r : ℕ} (he : ((T^[j]) m)%2=0)
    (budget : r≤odds (j+1) m) (dv : 3^r ∣ (T^[j+1]) m+1) :
    r+2 ≤ 2*((j+1)-odds (j+1) m) := by
  have cnt := counts j m
  rw [if_pos he,Nat.add_zero] at cnt
  have eq : (T^[j]) m=2*((T^[j+1]) m) := by
    rw [iterate_succ_apply']; simp only [T,he,if_true]; omega
  have dv' : 3^r ∣ (T^[j]) m+2 := by
    rw [show (T^[j]) m+2=2*((T^[j+1]) m+1) by omega]
    exact dvd_mul_of_dvd_right dv _
  have bound := cut_cost j m r 2 (by unfold Safe; decide : Safe 2) (by omega) dv'
  change 2^r*36≤4^(j-odds j m)*36 at bound
  have cmp : 2^r ≤ (2:ℕ)^(2*(j-odds j m)) := by
    rw [pow_mul]; exact Nat.le_of_mul_le_mul_right bound (by decide)
  have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp cmp
  have := odds_le j m
  omega

#print axioms even_arrival_cost
end CrestEntry
