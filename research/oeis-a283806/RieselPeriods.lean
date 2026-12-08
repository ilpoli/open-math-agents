import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs

namespace RieselPeriods

private theorem uniqueLift {d m p x a b : ℕ} (hp : p.Prime)
    (hd : d ∣ m * p) (hlarge : ¬ d ∣ m) (ha : a < p) (hb : b < p)
    (h : x + m * a ≡ x + m * b [MOD d]) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (by omega)).symm
  by_contra hne
  have hpos : 0 < b - a := by omega
  have hlt : b - a < p := by omega
  have hd' : d ∣ m * (b - a) := by
    have hle : x + m * a ≤ x + m * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_left m hab) x
    have hdiff := (Nat.modEq_iff_dvd' hle).mp h
    rwa [Nat.add_sub_add_left, ← Nat.mul_sub] at hdiff
  have hc : Nat.Coprime p (b - a) := hp.coprime_iff_not_dvd.mpr fun hdiv =>
    (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hpos hdiv)
  have hg := Nat.dvd_gcd hd hd'
  rw [Nat.gcd_mul_left, hc.gcd_eq_one, Nat.mul_one] at hg
  exact hlarge hg

/-- If too few congruences use the full prime factor of a period, the remaining
congruences already cover every integer. -/
theorem stripPrimeFactor {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (d r : ι → ℕ) {m p : ℕ} (hp : p.Prime)
    (hperiod : ∀ i ∈ s, d i ∣ m * p)
    (hfew : (s.filter fun i => ¬ d i ∣ m).card < p)
    (hcover : ∀ n : ℕ, ∃ i ∈ s, n ≡ r i [MOD d i]) :
    ∀ n : ℕ, ∃ i ∈ s, d i ∣ m ∧ n ≡ r i [MOD d i] := by
  intro x
  by_contra hx
  have hlift (a : ℕ) : ∃ i ∈ s.filter (fun i => ¬ d i ∣ m),
      x + m * a ≡ r i [MOD d i] := by
    obtain ⟨i, hi, hres⟩ := hcover (x + m * a)
    have hn : ¬ d i ∣ m := by
      intro hd
      have hx' : x ≡ x + m * a [MOD d i] :=
        (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa using dvd_mul_of_dvd_left hd a)
      exact hx ⟨i, hi, hd, hx'.trans hres⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, hres⟩
  choose f hmem hres using hlift
  have hcard := Finset.card_le_card_of_injOn f (s := Finset.range p)
    (t := s.filter (fun i => ¬ d i ∣ m)) (fun a _ => hmem a) (by
      intro a ha b hb hab
      have hi := Finset.mem_filter.mp (hmem a)
      apply uniqueLift hp (hperiod (f a) hi.1) hi.2 (Finset.mem_range.mp ha)
        (Finset.mem_range.mp hb)
      exact (hres a).trans (hab ▸ (hres b).symm))
  rw [Finset.card_range] at hcard
  exact (Nat.not_le_of_lt hfew) hcard

end RieselPeriods
