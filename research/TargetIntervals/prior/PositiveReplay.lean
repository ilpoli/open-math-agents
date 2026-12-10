import Replay

/-! Lifting integer inverse trajectories through positive reference endpoints. -/

namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Replay

private theorem count_last (j m : ℕ) :
    odds (j+1) m = odds j m + (if ((T^[j]) m)%2=0 then 0 else 1) := by
  rw [odds_add]; simp [odds]

/-- Pull a visitor back to a smaller, congruent positive reference endpoint. -/
theorem pull {j m f q : ℕ} (fp : 0 < f)
    (hit : (T^[j]) m=f+3^(odds j m)*q) :
    ∃ b : ℕ, 0 < b ∧ (T^[j]) b=f ∧ m=b+2^j*q ∧ 3^(odds j m)*b≤2^j*f := by
  induction j generalizing f q with
  | zero =>
    simp [odds] at hit ⊢
    exact ⟨fp,hit⟩
  | succ j ih =>
    let x := (T^[j]) m
    by_cases par : x%2=0
    · have cnt : odds (j+1) m=odds j m := by rw [count_last]; simp [←show x=(T^[j]) m from rfl,par]
      rw [cnt,iterate_succ_apply'] at hit
      change T x=_ at hit
      have ex : x=2*(f+3^(odds j m)*q) := by unfold T at hit; rw [if_pos par] at hit; omega
      obtain ⟨b,bp,ends,mb,le⟩ := ih (f:=2*f) (q:=2*q) (by omega) (by change x=_; rw [ex]; ring)
      refine ⟨b,bp,?_,?_,?_⟩
      · rw [iterate_succ_apply',ends]; unfold T; simp
      · rw [mb,pow_succ]; ring
      · rw [cnt,pow_succ,mul_assoc]; exact le
    · have cnt : odds (j+1) m=odds j m+1 := by rw [count_last]; simp [←show x=(T^[j]) m from rfl,par]
      rw [cnt,iterate_succ_apply',pow_succ] at hit
      change T x=_ at hit
      have ex : 3*x+1=2*f+3*(3^(odds j m)*(2*q)) := by
        unfold T at hit; rw [if_neg par] at hit
        rw [show 3^(odds j m)*3*q=3*(3^(odds j m)*q) by ring] at hit
        rw [show 3^(odds j m)*(2*q)=2*(3^(odds j m)*q) by ring]; omega
      let g := (2*f-1)/3
      have eg : 3*g+1=2*f := by dsimp [g]; omega
      have gp : 0<g := by omega
      have tg : T g=f := by unfold T; split <;> omega
      obtain ⟨b,bp,ends,mb,le⟩ := ih (f:=g) (q:=2*q) gp (by change x=_; omega)
      refine ⟨b,bp,?_,?_,?_⟩
      · rwa [iterate_succ_apply',ends]
      · rw [mb,pow_succ]; ring
      · rw [cnt,pow_succ,pow_succ]
        calc
          _ = 3*(3^(odds j m)*b) := by ring
          _ ≤ 3*(2^j*g) := Nat.mul_le_mul_left 3 le
          _ = 2^j*(3*g) := by ring
          _ ≤ 2^j*(2*f) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring

/-- A positive unit reference f with no smaller unit ancestor protects every
nearby seed against every visitor with at most K odd departures. -/
theorem odd_floor {f : ℕ} (fp : 0 < f)
    (minimal : ∀ b j : ℕ, 0 < b → b%3≠0 → (T^[j]) b=f → f≤b)
    (K t m j : ℕ) (unit : m%3≠0) (small : m < f+3^(K+1)*t)
    (hit : (T^[j]) m=f+3^(K+1)*t) : K < odds j m := by
  by_contra! h
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h
  let v := 3^(s+1)*t
  have eq : 3^(K+1)*t=3^(odds j m)*v := by rw [hs,Nat.add_assoc,pow_add,mul_assoc]
  obtain ⟨b,bp,ends,mb,le⟩ := pull fp (eq ▸ hit)
  have bu : b%3≠0 := by
    have vd : 3∣v := by exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have := Nat.mod_eq_zero_of_dvd vd
    simpa [mb,Nat.add_mod,Nat.mul_mod,this] using unit
  have bl := minimal b j bp bu ends
  have coeff : 3^(odds j m)≤2^j := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ bl).trans le) fp
  rw [eq] at small
  have := Nat.add_le_add bl (Nat.mul_le_mul_right v coeff)
  omega

end TernaryAncestors
