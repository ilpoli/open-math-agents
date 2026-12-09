import OMAReductions.R_oeis_a355240_R2

/-!
# The multiplier of a Collatz near-return is strictly less than one
Credit: @ilpoli

For a odd and e even inputs from s to z one has
3^a (s+1) ≤ 2^e z + 2^a. If 2^e z is strictly smaller than 3^a (s+1),
then 2^(a-1) divides s+1. Both claims follow by removing an initial
halving or an odd operation and its mandatory halving.
When z ≤ s+1 and 3^a > 2^e, the gap between the powers is at most two.
Parity and the elementary solutions of 3^a = 2^e + 1 exclude s ≥ 5.
-/

namespace CollatzNearSlope
open OMA.S_oeis_a355240
def odds (L s : ℕ) := ∑ i ∈ Finset.range L, collatz^[i] s % 2

theorem odds_head (L s : ℕ) : odds (L+1) s = odds L (collatz s) + s % 2 := by
  simp only [odds, Finset.sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero, id_eq]

def window (s z a e : ℕ) : Prop :=
  3^a*(s+1) ≤ 2^e*z + 2^a ∧ (2^e*z < 3^a*(s+1) → 2^(a-1) ∣ s+1)

theorem prepend_even {s v z a e : ℕ} (h : s=2*v) (w : window v z a e) :
    window s z a (e+1) := by
  obtain ⟨le,_⟩ := w
  have powle : 2^a ≤ (3:ℕ)^a := Nat.pow_le_pow_left (by decide) a
  subst s
  constructor
  · rw [pow_succ]
    nlinarith
  · intro hn
    by_cases small : a ≤ 1
    · simp [Nat.sub_eq_zero_of_le small]
    · obtain ⟨b,hb⟩ : ∃ b, a=b+2 := ⟨a-2,by omega⟩
      have hh : 2*2^a ≤ 3^a := by
        rw [hb,pow_add,pow_add]
        have := Nat.pow_le_pow_left (show 2≤3 by decide) b
        norm_num; omega
      rw [pow_succ] at hn
      exfalso
      nlinarith

theorem prepend_odd {s v z a e : ℕ} (h : 2*(v+1)=3*(s+1)) (w : window v z a e) :
    window s z (a+1) (e+1) := by
  obtain ⟨le,dv⟩ := w
  have hs : 3^(a+1)*(s+1)=2*(3^a*(v+1)) := by
    rw [pow_succ,mul_assoc,←h];ring
  constructor
  · rw [hs,pow_succ,pow_succ]
    nlinarith
  · intro hn
    rw [hs,pow_succ] at hn
    have d := dv (by nlinarith)
    cases a with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_sub_one] at d ⊢
      apply ((show Nat.Coprime 2 3 by decide).pow_left (b+1)).dvd_of_dvd_mul_left
      rw [← h, pow_succ, Nat.mul_comm (2^b) 2]
      exact Nat.mul_dvd_mul_left _ d

theorem trace (L s : ℕ) : ∃ a e : ℕ, a+e=L ∧ a=odds L s ∧ window s (collatz^[L] s) a e := by
  induction L using Nat.strong_induction_on generalizing s with
  | h L ih =>
    cases L with
    | zero => exact ⟨0,0,rfl,by simp [odds],by simp [window]⟩
    | succ L =>
      by_cases hp : s%2=0
      · have hv : s=2*(collatz s) := by simp [collatz,hp];omega
        obtain ⟨a,e,hl,ha,w⟩ := ih L (by omega) (collatz s)
        refine ⟨a,e+1,by omega,by simp [odds_head,hp,ha],?_⟩
        rw [Function.iterate_succ_apply]
        exact prepend_even hv w
      · have h1 : collatz s=3*s+1 := by simp [collatz,hp]
        have hp1 : (collatz s)%2=0 := by omega
        have h2 : collatz (collatz s)=(3*s+1)/2 := by rw [collatz,if_pos hp1,h1]
        cases L with
        | zero =>
          exact ⟨1,0,rfl,by simp [odds];omega,by simp [window,h1];omega⟩
        | succ L =>
          obtain ⟨a,e,hl,ha,w⟩ := ih L (by omega) (collatz (collatz s))
          refine ⟨a+1,e+1,by omega,by rw [odds_head,odds_head,←ha,hp1];omega,?_⟩
          rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
          apply prepend_odd _ w
          omega

theorem adjacent_powers {a e : ℕ} (h : 3^a=2^e+1) : a ≤ 2 := by
  by_contra! hlarge
  have ha : 27 ≤ 3^a := by exact Nat.pow_le_pow_right (show 0<3 by decide) hlarge
  have he : 3 ≤ e := by
    by_contra! he
    interval_cases e <;> simp_all
  have de : 8 ∣ 2^e := pow_dvd_pow 2 he
  have even : Even a := by
    rcases Nat.even_or_odd a with ha|⟨b,hb⟩
    · exact ha
    · have h9 : (9:ℕ)^b % 8 = 1 := by rw [Nat.pow_mod];norm_num
      rw [hb,pow_succ,pow_mul] at h
      change 9^b*3=2^e+1 at h
      omega
  obtain ⟨b,hb⟩ := even
  have hb2 : 2≤b := by omega
  have h9 : 9 ≤ 3^b := Nat.pow_le_pow_right (show 0<3 by decide) hb2
  have heq : (3^b-1)*(3^b+1)=2^e := by
    rw [hb,pow_add] at h
    generalize 3^b=x at h h9 ⊢
    cases x with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one]; nlinarith
  have div4 (x : ℕ) (hx : x ∣ 2^e) (hx2 : 2<x) : 4∣x := by
    obtain ⟨d,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hx
    change 2^2 ∣ 2^d
    apply pow_dvd_pow 2
    by_contra! hh
    interval_cases d <;> simp_all
  have l := div4 _ (heq ▸ (dvd_mul_right (3^b-1) (3^b+1))) (by omega)
  have r := div4 _ (heq ▸ (dvd_mul_left (3^b+1) (3^b-1))) (by omega)
  omega

theorem contracting {s L : ℕ} (hs : 5 ≤ s) (hL : 0<L) (hz : collatz^[L] s ≤ s+1) :
    3^(odds L s) < 2^(L-odds L s) := by
  obtain ⟨a,e,hlen,ha,le,dv⟩ := trace L s
  rw [←ha,show L-a=e by omega]
  by_contra! hex
  have neq : 3^a ≠ 2^e := by
    intro he
    cases e with
    | zero =>
      have apos : 1≤a := by omega
      have hh := Nat.pow_le_pow_right (show 0<3 by decide) apos
      simp only [pow_one,pow_zero] at hh he
      omega
    | succ e => have odd := (show Odd (3:ℕ) by decide).pow (n:=a); rw [he,pow_succ] at odd; obtain ⟨t,ht⟩ := odd;omega
  have hg : 2^e < 3^a := by omega
  have strict := Nat.mul_lt_mul_of_pos_right hg (show 0<s+1 by omega)
  have le' := Nat.mul_le_mul_left (2^e) hz
  have hd := dv (by omega)
  have hm := Nat.le_of_dvd (show 0<s+1 by omega) hd
  have htwo : 2^a ≤ 2*(2^(a-1)) := by cases a <;> simp [pow_succ,Nat.mul_comm]
  have gap : 3^a ≤ 2^e+2 := by
    by_contra! hn
    have := Nat.mul_le_mul_right (s+1) (show 2^e+3 ≤ 3^a by omega)
    nlinarith
  have diff : 3^a = 2^e+1 := by
    cases e with
    | zero =>
      simp only [pow_zero] at gap hg le le' ⊢
      have asm : a≤1 := by
        by_contra! hn
        have hh := Nat.pow_le_pow_right (show 0<3 by decide) (show 2≤a by omega)
        norm_num at hh
        omega
      interval_cases a <;> norm_num at *; omega
    | succ e =>
      obtain ⟨t,ht⟩ := (show Odd (3:ℕ) by decide).pow (n:=a)
      rw [pow_succ] at *
      omega
  have small := adjacent_powers diff
  have cap : 2^a ≤ 4 := Nat.pow_le_pow_right (show 0<2 by decide) small
  have := Nat.mul_le_mul_right (s+1) (show 2^e+1 ≤ 3^a by omega)
  nlinarith

end CollatzNearSlope

theorem OMA.solution : OMA.R_oeis_a355240_R2.H1 := fun _ _ hs hL hz => CollatzNearSlope.contracting hs hL hz
