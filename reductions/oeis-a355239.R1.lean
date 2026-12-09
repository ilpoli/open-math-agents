import OMAStatements.S_oeis_a355239

/-!
# First-return lengths and starting values for the ordinary Collatz map
Credit: @ilpoli

H1 is the length exclusion in A355240. H2 asks which seeds can realize
those eight lengths, without a bound on the seed. The converse inclusion
uses the actual first-return times for all 74 listed starting values.
-/

namespace OMA.R_oeis_a355239_R1
open OMA.S_oeis_a355239

def H1 : Prop :=
  ∀ k t : ℕ, 4 < k → Good k t → t ∈ ({3,8,13,44,75,88,101,119} : Set ℕ)

def H2 : Prop :=
  ∀ k t : ℕ, 4 < k → Good k t → t ∈ ({3,8,13,44,75,88,101,119} : Set ℕ) → k ∈ known

theorem known_witnesses {k : ℕ} (hk : k ∈ known) : 4 < k ∧ ∃ t, Good k t := by
  let seeds : List ℕ := [5, 6, 7, 9, 11, 14, 15, 17, 18, 19, 25, 33, 39, 41, 47, 51, 54, 57, 59, 62, 71, 81, 89, 91, 107,
    108, 121, 159, 161, 166, 183, 243, 250, 252, 284, 333, 376, 378, 411, 432, 487, 501, 639, 649,
    651, 667, 865, 889, 959, 975, 977, 1153, 1185, 1299, 1335, 1368, 1439, 1731, 1779, 1823, 2159,
    2307, 2430, 2735, 3239, 3643, 4103, 4617, 4857, 4859, 6155, 7287, 7289, 9233]
  let lengths : List ℕ := [3,8,13,44,75,88,101,119]
  let hits (s i : ℕ) := (f^[i] s == s-1 || f^[i] s == s+1)
  let check (s t : ℕ) := hits s t &&
    (List.range t).all (fun i => f^[i] s != 1 && !(hits s i))
  have table : seeds.all (fun s => decide (4 < s) && lengths.any (check s)) = true := by
    decide +kernel
  have member : k ∈ seeds := by simpa [seeds,known] using hk
  have item := List.all_eq_true.mp table k member
  simp only [Bool.and_eq_true] at item
  obtain ⟨gt,witness⟩ := item
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp witness
  simp only [check,Bool.and_eq_true] at ht
  obtain ⟨last,early⟩ := ht
  refine ⟨of_decide_eq_true gt,t,?_,?_⟩
  · simpa [hits,Hit] using last
  · intro j hj
    have := List.all_eq_true.mp early j (List.mem_range.mpr hj)
    simpa [hits,Hit,not_or] using this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355239.main := by
  intro times starts
  refine ⟨Set.Subset.antisymm ?_ (fun _ hk => known_witnesses hk),times⟩
  rintro k ⟨hk,t,ht⟩
  exact starts k t hk ht (times k t hk ht)

end OMA.R_oeis_a355239_R1
