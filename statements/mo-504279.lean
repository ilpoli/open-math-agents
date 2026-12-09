import Mathlib

/-!
# Garner offsets for Collatz stopping-time residue classes

Source: https://mathoverflow.net/questions/504279
Linked argument: https://math.stackexchange.com/a/5088807
Credit: @ilpoli

The program labels a row by the number of odd inputs before the first
strict drop. The map takes 3n+1 as a separate step. As in Terras's
stopping-time conjecture the starting value is greater than one.

Each pair stores the additive numerator r and the sum of the completed
halving blocks before the last odd input. Retaining this sum gives the
same inner loop as recovering it from r by successive 2-adic valuations.
The order of the residues does not affect membership.
-/

namespace OMA.S_mo_504279

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Number of halvings at the proposed drop: floor(log₂(3^m)) + 1. -/
def halvings (m : ℕ) : ℕ := (3 ^ m).log2 + 1

/-- Offsets for row t+1, with the position of its final odd input
measured in halvings. Row 1 begins with the offset 1 at position 0. -/
def offsets : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 0)]
  | t + 1 => (offsets t).flatMap fun (r, p) =>
      (List.range (halvings (t + 1) - (p + 1))).map fun i =>
        let j := p + 1 + i
        (3 * r + 2 ^ j, j)

/-- Inverting 3^m modulo 2^h recovers the residue from its offset. -/
def residue (m r : ℕ) : ℕ :=
  let D := 2 ^ halvings m
  ((-(r : ZMod D)) * ((3 : ZMod D) ^ m)⁻¹).val

def row : ℕ → List ℕ
  | 0 => [0]
  | t + 1 => (offsets t).map fun z => residue (t + 1) z.1

def oddInputs : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, k + 1 => n % 2 + oddInputs (step n) k

def firstDrop (n k : ℕ) : Prop :=
  step^[k] n < n ∧ ∀ i < k, n ≤ step^[i] n

/-- Row m identifies the residue classes for a first drop after
m odd steps and the specified number of halvings. -/
theorem main : ∀ m n k : ℕ, 1 < n →
    (n % (2 ^ halvings m) ∈ row m ∧ k = halvings m + m ↔
      firstDrop n k ∧ oddInputs n k = m) := by
  sorry

end OMA.S_mo_504279
