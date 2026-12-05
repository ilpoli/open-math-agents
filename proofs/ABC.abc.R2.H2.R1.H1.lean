import OMAReductions.R_ABC_abc_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ABC.abc.R2.H2.R1.H1`

We prove fourth-power radical collapse and coprime multiplicativity: for coprime positive
`u < v`, `ABC.radical (u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4) = ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v`.
1. Since `u < v`, `u ^ 4 < v ^ 4`, so `v ^ 4 - u ^ 4 > 0`.
2. From `u.Coprime v`, we deduce `(u ^ 4).Coprime (v ^ 4)`, and hence `u.Coprime (v ^ 4 - u ^ 4)`
   and `v.Coprime (v ^ 4 - u ^ 4)` (any common divisor divides both `u ^ 4` and `v ^ 4`).
3. Expanding `primeFactors` via `Nat.primeFactors_mul` and `Nat.primeFactors_pow` expresses
   `(u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4).primeFactors` as the pairwise-disjoint union
   `u.primeFactors ∪ (v ^ 4 - u ^ 4).primeFactors ∪ v.primeFactors`, so `Finset.prod_union`
   splits the radical into `ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v`.
-/

private lemma disjoint_primeFactors_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    Disjoint a.primeFactors b.primeFactors := by
  rw [Finset.disjoint_left]
  intro p ha hb
  have hp : p.Prime := (Nat.mem_primeFactors.mp ha).1
  have hdvd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.mem_primeFactors.mp ha).2.1 (Nat.mem_primeFactors.mp hb).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp.not_dvd_one hdvd

theorem OMA.solution : OMA.R_ABC_abc_R2_H2_R1.H1 := by
  intro u v hu huv hcop
  have hu4_lt : u ^ 4 < v ^ 4 := Nat.pow_lt_pow_left huv (by decide)
  have huv4 : (u ^ 4).Coprime (v ^ 4) := (hcop.pow_left 4).pow_right 4
  have hcop_uB : u.Coprime (v ^ 4 - u ^ 4) := by
    apply Nat.eq_one_of_dvd_one
    rw [← huv4.gcd_eq_one]
    apply Nat.dvd_gcd
    · exact dvd_trans (Nat.gcd_dvd_left u (v ^ 4 - u ^ 4)) (dvd_pow_self u (by decide : 4 ≠ 0))
    · have hadd : u ^ 4 + (v ^ 4 - u ^ 4) = v ^ 4 := by omega
      conv_rhs => rw [← hadd]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_left u (v ^ 4 - u ^ 4)) (dvd_pow_self u (by decide : 4 ≠ 0)))
        (Nat.gcd_dvd_right u (v ^ 4 - u ^ 4))
  have hcop_vB : v.Coprime (v ^ 4 - u ^ 4) := by
    apply Nat.eq_one_of_dvd_one
    rw [← huv4.gcd_eq_one]
    apply Nat.dvd_gcd
    · have h1 : Nat.gcd v (v ^ 4 - u ^ 4) ∣ v ^ 4 :=
        dvd_trans (Nat.gcd_dvd_left v (v ^ 4 - u ^ 4)) (dvd_pow_self v (by decide : 4 ≠ 0))
      have h2 : Nat.gcd v (v ^ 4 - u ^ 4) ∣ v ^ 4 - u ^ 4 :=
        Nat.gcd_dvd_right v (v ^ 4 - u ^ 4)
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := h2
      have hk21 : k2 ≤ k1 := by
        by_contra hlt
        have hlt' : k1 < k2 := by omega
        have hg_pos : 0 < Nat.gcd v (v ^ 4 - u ^ 4) := Nat.gcd_pos_of_pos_left _ (by omega)
        have hmul : Nat.gcd v (v ^ 4 - u ^ 4) * k1 < Nat.gcd v (v ^ 4 - u ^ 4) * k2 :=
          Nat.mul_lt_mul_of_pos_left hlt' hg_pos
        omega
      refine ⟨k1 - k2, ?_⟩
      have hadd : Nat.gcd v (v ^ 4 - u ^ 4) * (k1 - k2) + Nat.gcd v (v ^ 4 - u ^ 4) * k2 = v ^ 4 := by
        rw [← mul_add, Nat.sub_add_cancel hk21, ← hk1]
      omega
    · exact dvd_trans (Nat.gcd_dvd_left v (v ^ 4 - u ^ 4)) (dvd_pow_self v (by decide : 4 ≠ 0))
  have hv : 0 < v := lt_trans hu huv
  have hu4_ne : u ^ 4 ≠ 0 := by positivity
  have hv4_ne : v ^ 4 ≠ 0 := by positivity
  have hB_ne : v ^ 4 - u ^ 4 ≠ 0 := by omega
  have huB_ne : u ^ 4 * (v ^ 4 - u ^ 4) ≠ 0 := Nat.mul_ne_zero hu4_ne hB_ne
  unfold ABC.radical
  rw [Nat.primeFactors_mul huB_ne hv4_ne, Nat.primeFactors_mul hu4_ne hB_ne,
    Nat.primeFactors_pow u (by decide : 4 ≠ 0), Nat.primeFactors_pow v (by decide : 4 ≠ 0)]
  have hdisj1 : Disjoint u.primeFactors (v ^ 4 - u ^ 4).primeFactors :=
    disjoint_primeFactors_of_coprime hcop_uB
  have hdisj2 : Disjoint (u.primeFactors ∪ (v ^ 4 - u ^ 4).primeFactors) v.primeFactors := by
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_primeFactors_of_coprime hcop,
      (disjoint_primeFactors_of_coprime hcop_vB).symm⟩
  rw [Finset.prod_union hdisj2, Finset.prod_union hdisj1]
