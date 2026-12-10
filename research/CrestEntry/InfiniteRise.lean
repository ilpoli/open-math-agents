import FirstEntry
import NoVisitor

/-! Extending an unresolved prefix by odd departures preserves the absence of near-clock visitors. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Sieve

theorem choose_run (A B L low : ℕ) (odd : Odd A) :
    ∃ q v : ℕ, low<q ∧ A*q+B=2^L*v := by
  let N := 2^L
  have pos : 0<N := by dsimp [N]; positivity
  let c := (N-1)*B
  have cop : Nat.Coprime A N := (Nat.coprime_two_right.mpr odd).pow_right _
  obtain ⟨q0,_,hq⟩ := Nat.exists_mul_mod_eq_of_coprime (c%N) cop (by omega)
  let q := q0+N*(low+1)
  have qc : q ≡ q0 [MOD N] := by simp [Nat.ModEq,q]
  have ac : A*q0 ≡ c [MOD N] := by simpa [Nat.ModEq] using hq
  have eq := ((qc.mul_left A).trans ac).add_right B
  have cb : c+B=N*B := by
    have := Nat.sub_add_cancel (by omega : 1≤N)
    dsimp [c]; nlinarith only [congrArg (·*B) this]
  rw [cb] at eq
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp (eq.trans (dvd_mul_right N B).modEq_zero_nat)
  have high := Nat.le_mul_of_pos_left (low+1) pos
  exact ⟨q,v,by dsimp [q]; omega,hv⟩

private theorem rise_bound (m d u j : ℕ) (hu : 0<u) (hm : 0 < m)
    (small : m < 2^(8+d)*u-1)
    (base : ∀ b≤18, (T^[b]) m ≠ 3^8*(2^d*u)-1) (clock : j≤18+d) :
    (T^[j]) m ≠ 3^(8+d)*u-1 := by
  induction d generalizing u j with
  | zero => simpa using base j (by omega)
  | succ d ih =>
    intro hit
    have eq : 2^(8+(d+1))*u=2^(8+d)*(2*u) := by rw [Nat.add_succ,pow_succ]; ring
    have sz : 2^(8+(d+1))*u≤3^(8+(d+1))*u :=
      Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide) _)
    cases j with
    | zero => change m=_ at hit; omega
    | succ j =>
      have back := peel hu (by omega : 0<8+(d+1)) hm small (by omega) hit
      have beq : 2*(3^(8+(d+1)-1)*u)=3^(8+d)*(2*u) := by
        rw [show 8+(d+1)-1=8+d by omega]; ring
      rw [beq] at back
      apply ih (2*u) j (by omega) (by rwa [←eq]) _ (by omega) back
      intro b hb
      convert base b hb using 1
      rw [pow_succ]; ring_nf

theorem long_exclusion {n y d u : ℕ} (hu : 0<u) (hny : n≤y)
    (first : (T^[9]) n=y) (shape : y+1=2^(8+d)*u)
    (base : ∀ m < n, m%3≠0 → ∀ j≤18, (T^[j]) m≠(T^[17]) n) :
    ∀ i≤17+d, ∀ m < n, m%3≠0 → ∀ j ≤ i+1, (T^[j]) m≠(T^[i]) n := by
  have en : y=2^(8+d)*u-1 := by omega
  have esp : y=2^8*(2^d*u)-1 := by rw [en,pow_add,mul_assoc]
  have mid : (T^[17]) n=3^8*(2^d*u)-1 := by
    rw [show 17=8+9 by decide,iterate_add_apply,first,esp,run 8 _ (by positivity)]
  have endv : (T^[17+d]) n=3^(8+d)*u-1 := by
    rw [show 17+d=(8+d)+9 by omega,iterate_add_apply T (8+d) 9,first,en,run _ _ hu]
  intro i hi m lt unit j clk hit
  let f := 17+d-i
  have idx : i+f=17+d := by dsimp [f]; omega
  have beyond : (T^[j+f]) m=(T^[17+d]) n := by
    rw [Nat.add_comm j f,iterate_add_apply,hit,←iterate_add_apply,Nat.add_comm f i,idx]
  rw [endv] at beyond
  have sm : m<2^(8+d)*u-1 := by omega
  apply rise_bound m d u (j+f) hu (by omega) sm _ (by dsimp [f]; omega) beyond
  intro b hb
  rw [←mid]; exact base m lt unit b hb

end CrestEntry
