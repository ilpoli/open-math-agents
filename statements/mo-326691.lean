import Mathlib

/-!
# Necklaces whose least rotation has the largest letter at position j

The formula below counts words over an alphabet of any positive size k+1.
All inner enumerations use at most n letters regardless of k. For fixed
length and position this is a closed polynomial in the alphabet size.

Source: https://mathoverflow.net/questions/326691
-/

namespace OMA.S_mo_326691

/-- `s` is the lexicographically smallest among its rotations. -/
def IsNecklace {n k : ℕ} (s : Fin n → Fin k) : Prop :=
  ∀ r ∈ Finset.range n, List.ofFn s ≤ (List.ofFn s).rotate r

instance {n k : ℕ} (s : Fin n → Fin k) : Decidable (IsNecklace s) := by
  unfold IsNecklace; infer_instance

/-- Number of necklaces of length `n` over `k` letters with `s j = k - 1`. -/
def count (n k : ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Fin n → Fin k => IsNecklace s ∧ (s j : ℕ) = k - 1)).card


/-- The fixed-position count as a finite binomial sum with explicit coefficients. -/
theorem main : ∀ (n k : ℕ) (j : Fin n),
    (count n (k+1) j : ℤ) =
      ∑ r ∈ Finset.range n, (k.choose r : ℤ) *
        ∑ t ∈ Finset.range (r+1), (-1 : ℤ)^(r-t) * r.choose t *
          (∑ w : Fin n → Fin (t+1),
            if IsNecklace w ∧ (w j : ℕ) = t then (1 : ℤ) else 0) := by
  sorry

end OMA.S_mo_326691
