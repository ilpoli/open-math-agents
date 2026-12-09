import OMAStatements.S_oeis_a391017

/-!
# A finite range certificate for the Collatz gain product

Credit: @ilpoli
-/
namespace OMA.R_oeis_a391017_R2
open OMA.S_oeis_a391017

/-- At each cutoff, some smaller starting value approximates the full
first-arrival product from above, up to a uniform additive error. -/
def H1 : Prop :=
  ∀ n s m : ℕ, 0 < n → collatz^[s] n = 1 → (∀ i < s, collatz^[i] n ≠ 1) →
    1 < 32^m → ∃ b t : ℕ, 0 < b ∧ b < 32^m ∧ collatz^[t] b = 1 ∧
    (∀ i < t, collatz^[i] b ≠ 1) ∧
    (orbitProduct b t : ℝ) ≤ orbitProduct n s + 104160 * (31/32 : ℝ)^m

/-- It suffices to find one finite starting range with enough margin
over the twelve-digit rational in the registered statement. -/
def H2 : Prop :=
  ∃ m : ℕ, 1 < 32^m ∧ ∀ b t : ℕ, 0 < b → b < 32^m →
    collatz^[t] b = 1 → (∀ i < t, collatz^[i] b ≠ 1) →
    (a391016 : ℝ) + 104160 * (31/32 : ℝ)^m ≤ orbitProduct b t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391017.main := by
  rintro h1 ⟨m, hm, cert⟩ n s hn hs first
  obtain ⟨b,t,bp,bd,ht,bt,err⟩ := h1 n s m hn hs first hm
  have lower := cert b t bp bd ht bt
  have realBound : (a391016 : ℝ) ≤ (orbitProduct n s : ℝ) := by linarith
  exact_mod_cast realBound

end OMA.R_oeis_a391017_R2
