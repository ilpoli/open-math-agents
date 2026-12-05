import OMAReductions.R_oeis_a079853_R1
import Mathlib


theorem a079_gen (p : ℕ) (hpp : ((p : ZMod (p ^ 2))) ^ 2 = 0) (s : Finset ℕ) (f : ℕ → ZMod (p ^ 2))
    (h : ∀ k ∈ s, ∃ t : ZMod (p ^ 2), f k = 1 + (p : ZMod (p ^ 2)) * t) :
    ∃ T : ZMod (p ^ 2), ∏ k ∈ s, f k = 1 + (p : ZMod (p ^ 2)) * T ∧
      ∑ k ∈ s, f k = (s.card : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * T ∧
      ∑ k ∈ s, (f k)⁻¹ = (s.card : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) * T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    obtain ⟨t, ht⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨t + T, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, h1, ht]
      linear_combination (t * T) * hpp
    · rw [Finset.sum_insert ha, h2, ht, Finset.card_insert_of_notMem ha]
      push_cast; ring
    · rw [Finset.sum_insert ha, h3, Finset.card_insert_of_notMem ha]
      have : (f a)⁻¹ = 1 - (p : ZMod (p ^ 2)) * t := by
        apply ZMod.inv_eq_of_mul_eq_one
        rw [ht]
        linear_combination (-(t ^ 2)) * hpp
      rw [this]; push_cast; ring

theorem a079_main : ∀ p : ℕ, Nat.Prime p → 2 < p →
    (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹ = (-1 : ZMod (p ^ 2)) ↔
      Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2]) := by
  intro p hp hp3
  have : Fact p.Prime := ⟨hp⟩
  have hpp : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
    have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
    push_cast at this
    exact this
  -- Fermat
  have hf : ∀ k ∈ Finset.Icc 1 (p - 1), ∃ t : ZMod (p ^ 2),
      ((k : ZMod (p ^ 2)) ^ (p - 1)) = 1 + (p : ZMod (p ^ 2)) * t := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hcop : Nat.Coprime k p := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hm := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hm
    have hle : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hd := (Nat.modEq_iff_dvd' hle).mp hm.symm
    obtain ⟨c, hc⟩ := hd
    refine ⟨c, ?_⟩
    have : k ^ (p - 1) = 1 + p * c := by omega
    have h2 := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) this
    simpa using h2
  obtain ⟨T, h1, h2, h3⟩ := a079_gen p hpp (Finset.Icc 1 (p - 1)) (fun k => (k : ZMod (p ^ 2)) ^ (p - 1)) hf
  have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp
  rw [hcard] at h2 h3
  -- product = F^(p-1)
  have hprod : ∏ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1)) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (p - 1) := by
    rw [Finset.prod_pow, ← Nat.cast_prod]
    congr 2
    have key : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]; ring
    exact key _
  rw [hprod] at h1
  have hp1 : ((p - 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hp1] at h3
  -- Wilson
  have hw : p ∣ (p - 1).factorial + 1 := by
    have := ZMod.wilsons_lemma (p := p)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [this]; ring
  obtain ⟨s, hs⟩ := hw
  have hF : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) = -1 + (p : ZMod (p ^ 2)) * s := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hs
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
    linear_combination this
  have hev : Even (p - 1) := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · exact Nat.Odd.sub_odd h odd_one
  -- F^(p-1) = 1 + p s
  have hpow : ∀ n : ℕ, (-1 + (p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2))) ^ (2 * n) = 1 - ((2 * n : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, ih]
      push_cast
      have hx : ((p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2))) ^ 2 = 0 := by
        rw [mul_pow, hpp, zero_mul]
      linear_combination (1 + 4 * (n : ZMod (p ^ 2)) - 2 * (n : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2)))) * hx
  obtain ⟨n, hn⟩ := hev
  have e : p - 1 = 2 * n := by omega
  have hP := hpow n
  rw [← e, hp1] at hP
  rw [hF, hP] at h1
  have hpT : (p : ZMod (p ^ 2)) * T = (p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2)) := by
    linear_combination (-1 : ZMod (p ^ 2)) * h1 - (s : ZMod (p ^ 2)) * hpp
  have hfac : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    simp [Nat.factorial_succ]
  have hFG : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) = ((p : ZMod (p ^ 2)) - 1) * (((p - 2).factorial : ℕ) : ZMod (p ^ 2)) := by
    rw [hfac]; push_cast [hp1]; rfl
  rw [h3, ← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_one]
  constructor
  · intro hh
    linear_combination (-(1 + (p : ZMod (p ^ 2)))) * ((-1 : ZMod (p ^ 2)) * hFG + hF - hpT - hh) + ((((p - 2).factorial : ℕ) : ZMod (p ^ 2)) - 1) * hpp
  · intro hG
    have hps : (p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2)) = p := by
      rw [hG] at hFG
      linear_combination hFG - hF
    linear_combination (-1 : ZMod (p ^ 2)) * hpT - hps

theorem OMA.solution : OMA.R_oeis_a079853_R1.H1 := a079_main
