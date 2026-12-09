import OMAStatements.S_oeis_a058047
import OMAStatements.S_oeis_a058048

namespace PrimeCycles
open OMA.S_oeis_a058048 (generalizedCollatzStep)
abbrev G := generalizedCollatzStep

/-- Only prime divisors up to the cutoff can alter the multiplication branch. -/
def fast (p x : ℕ) : ℕ :=
  if x ≤ 1 then G p x else
    let d := x.gcd p.factorial
    if d = 1 then x*p+1 else x/d.minFac

theorem fast_eq (p x : ℕ) : fast p x = G p x := by
  unfold fast
  split_ifs with h
  · rfl
  · unfold G generalizedCollatzStep
    have hx := Nat.minFac_prime (by omega : x ≠ 1)
    by_cases hc : p < x.minFac
    · rw [if_pos hc]
      apply if_pos
      by_contra hd
      have hp := Nat.minFac_prime hd
      have hdvd := Nat.minFac_dvd (x.gcd p.factorial)
      have h1 := Nat.minFac_le_of_dvd hp.two_le (hdvd.trans (Nat.gcd_dvd_left ..))
      have h2 := hp.dvd_factorial.mp (hdvd.trans (Nat.gcd_dvd_right ..))
      omega
    · rw [if_neg hc]
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd x) (hx.dvd_factorial.mpr (by omega : x.minFac ≤ p))
      have hn : x.gcd p.factorial ≠ 1 := fun e => hx.not_dvd_one (e ▸ hdiv)
      rw [if_neg hn]
      have hg := Nat.minFac_prime hn
      have h1 := Nat.minFac_le_of_dvd hx.two_le hdiv
      have h2 := Nat.minFac_le_of_dvd hg.two_le ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left ..))
      rw [show (x.gcd p.factorial).minFac = x.minFac by omega]

/-- Tail recursion allows exact evaluation of large cycles by the kernel. -/
def run (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => run p t (fast p x)

theorem run_eq (p t x : ℕ) : run p t x = (G p)^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [run, ih, fast_eq, Function.iterate_succ_apply]

theorem avoids {p x t : ℕ} (hp : 2 ≤ p) (hx : 1 < x) (ht : 0 < t)
    (h : run p t x = x) : ∀ k, 1 < (G p)^[k] x := by
  have per : Function.IsPeriodicPt (G p) t x := (run_eq ..).symm.trans h
  intro k
  rw [← per.iterate_mod_apply k]
  by_contra! hsmall
  let y := (G p)^[k%t] x
  have hh : (G p) y = y := by
    have : y ≤ 1 := hsmall
    interval_cases y <;> simp [G, generalizedCollatzStep, Nat.minFac_zero, show ¬p < 2 by omega,
      show ¬p < 1 by omega]
  have hret := Function.IsFixedPt.iterate (show Function.IsFixedPt (G p) y from hh) (t-k%t)
  change (G p)^[t-k%t] ((G p)^[k%t] x) = y at hret
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt k ht).le, per.eq] at hret
  change y ≤ 1 at hsmall
  omega

/-- Multiplication sites in a nontrivial orbit are larger than the cutoff.
The even divisors removed between two such sites cannot close a two-site loop. -/
theorem no_two_blocks {p x y d e : ℕ} (hp : Odd p) (hx : p < x) (hxy : x ≤ y)
    (hd : Even d) (he : Even e) (h₁ : d*y=p*x+1) (h₂ : e*x=p*y+1)
    (hx1 : 1 < x) : False := by
  have hdle : d ≤ p := by
    by_contra! bad
    have := Nat.mul_le_mul (by omega : p+1 ≤ d) hxy
    nlinarith
  have eqn : (d*e)*x = (p*p)*x + (p+d) := by
    calc
      _ = d*(e*x) := by ring
      _ = p*(d*y)+d := by rw [h₂]; ring
      _ = _ := by rw [h₁]; ring
  have pos : p*p < d*e := by
    by_contra! hle
    have := Nat.mul_le_mul_right x hle
    obtain ⟨j,hj⟩ := hp
    nlinarith
  have lt : d*e < p*p+2 := by
    by_contra! hle
    have := Nat.mul_le_mul_right x hle
    nlinarith
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hd
  obtain ⟨c,hc⟩ := he
  have hmod := congrArg (· % 4) (show d*e = p*p+1 by omega)
  rw [ha,hb,hc] at hmod
  ring_nf at hmod
  omega

end PrimeCycles
