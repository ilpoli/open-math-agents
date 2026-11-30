import OMAReductions.R_oeis_a085057_R1

-- Credit: @ilpoli

open OMA.S_oeis_a085057

private theorem squarefreePart_dvd_of_eq_mul_sq {N m b : ℕ} (hN : N ≠ 0)
    (heq : N = m * b ^ 2) : sqfreePart N ∣ m := by
  have hm : m ≠ 0 := by
    intro hz
    exact hN (by simpa [hz] using heq)
  have hb : b ≠ 0 := by
    intro hz
    exact hN (by simpa [hz] using heq)
  have hsub : m.primeFactors ⊆ N.primeFactors :=
    Nat.primeFactors_mono ⟨b ^ 2, heq⟩ hN
  have hprod : (∏ p ∈ N.primeFactors, p ^ m.factorization p) = m := calc
    _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      symm
      refine Finset.prod_subset hsub fun p _ hp ↦ ?_
      have hz : m.factorization p = 0 := by
        exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
      simp [hz]
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have hfac (p : ℕ) : N.factorization p = m.factorization p + 2 * b.factorization p := by
    rw [heq, Nat.factorization_mul hm (pow_ne_zero _ hb), Nat.factorization_pow]
    simp [nsmul_eq_mul]
  unfold sqfreePart
  rw [← hprod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ ?_
  apply pow_dvd_pow
  rw [hfac]
  omega

theorem OMA.solution : OMA.R_oeis_a085057_R1.H2 := by
  intro n _ m hm
  change IsValue n m at hm
  obtain ⟨A, hA, _, hquotient⟩ := hm
  let b := ∏ i ∈ Finset.Icc 1 (2 * n) \ A, i
  change m * b = ∏ i ∈ A, i at hquotient
  have hsplit : b * (∏ i ∈ A, i) = (2 * n).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial, Finset.Ico_add_one_right_eq_Icc]
    exact Finset.prod_sdiff hA
  have heq : (2 * n).factorial = m * b ^ 2 := by
    rw [← hsplit, ← hquotient]
    ring
  have hN := Nat.factorial_ne_zero (2 * n)
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun hz ↦ hN (by simpa [hz] using heq)
  exact Nat.le_of_dvd hmpos (squarefreePart_dvd_of_eq_mul_sq hN heq)
