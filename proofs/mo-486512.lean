import OMAStatements.S_mo_486512
import Mathlib

-- Problem: integers x^2 + n y^2 and their prime factors (MathOverflow 486512)
-- Upstream: formal-conjectures statements/mo-486512.lean (declaration OMA.S_mo_486512.main)
-- (0) Brahmagupta: (a²+db²)(c²+de²) = (ac+dbe)² + d(ae-bc)². (1) If p | x²+y² with x, y coprime
-- then p ∤ y, so (x/y)² = -1 in ZMod p and p % 4 ≠ 3; Fermat's two squares theorem (Mathlib)
-- gives p = a² + b². (2) 6 = 1 + 5·1, and 2 = a² + 5b² has no solution.

namespace OMA.P486512

open OMA.S_mo_486512

theorem rep_mul (d m n : ℕ) (hm : Rep d m) (hn : Rep d n) : Rep d (m * n) := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, e, rfl⟩ := hn
  refine ⟨a * c + d * b * e, ((a * e : ℤ) - b * c).natAbs, ?_⟩
  zify
  rw [sq_abs]
  ring

theorem rep_one (m x y : ℕ) (hxy : m = x ^ 2 + 1 * y ^ 2) (hc : Nat.Coprime x y) (p : ℕ)
    (hp : p.Prime) (hpm : p ∣ m) : Rep 1 p := by
  have := Fact.mk hp
  have hy : ((y : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have hx2 : p ∣ x ^ 2 := by
      have : p ∣ x ^ 2 + 1 * y ^ 2 := hxy ▸ hpm
      have h2 : p ∣ 1 * y ^ 2 := Dvd.dvd.mul_left (dvd_pow h two_ne_zero) 1
      exact (Nat.dvd_add_left h2).1 this
    have hx : p ∣ x := hp.dvd_of_dvd_pow hx2
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd hx h))
  have hsum : ((x : ℕ) : ZMod p) ^ 2 = -((y : ℕ) : ZMod p) ^ 2 := by
    have : ((m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpm
    rw [hxy] at this
    push_cast at this
    linear_combination this
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hsum
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h4
  exact ⟨a, b, by rw [← hab]; ring⟩

theorem not_rep_two : ¬ Rep 5 2 := by
  rintro ⟨a, b, h⟩
  have hb : b = 0 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact hb
    · nlinarith
  subst hb
  have ha : a ≤ 1 := by nlinarith
  interval_cases a <;> omega

end OMA.P486512

open OMA.P486512 OMA.S_mo_486512 in
theorem OMA.solution : type_of% @OMA.S_mo_486512.main := by
  refine ⟨rep_mul, fun m x y _ hxy hc p hp hpm => rep_one m x y hxy hc p hp hpm,
    Nat.prime_five.prime.squarefree, ?_, 1, 1, by norm_num, by norm_num, 2, Nat.prime_two,
    by norm_num, not_rep_two⟩
  have : (6 : ℕ) = 2 * 3 := by norm_num
  rw [this, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
