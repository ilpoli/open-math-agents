import OMAStatements.S_mo_323722
import Mathlib

/-!
Proof of mo-323722. Each interval contributes length `d₂ - d₁ + 1 ≥ 1`, so the total length `n`
is at least the number `m` of intervals, and `m ≥ 1` since `n ≥ 1`. Conversely take one interval
of length `n - m + 1` and `m - 1` intervals of length `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_323722.main := by
  intro n hn m
  constructor
  · rintro ⟨s, hc, hle, hsum⟩
    have h1 : (s.map (fun _ => (1 : ℤ))).sum ≤ (s.map (fun d => d.2 - d.1 + 1)).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun d hd => by linarith [hle d hd])
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hc, hsum] at h1
    refine ⟨?_, by exact_mod_cast h1⟩
    by_contra h0
    have : m = 0 := by omega
    rw [this, Multiset.card_eq_zero] at hc
    rw [hc] at hsum
    simp at hsum
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨((0 : ℤ), ((n : ℤ) - m)) ::ₘ Multiset.replicate (m - 1) ((0 : ℤ), (0 : ℤ)), ?_, ?_, ?_⟩
    · simp; omega
    · intro d hd
      rcases Multiset.mem_cons.1 hd with rfl | hd
      · simp; omega
      · rw [Multiset.eq_of_mem_replicate hd]
    · simp [Multiset.map_replicate, Multiset.sum_replicate]
      push_cast [Nat.cast_sub h1]
      ring
