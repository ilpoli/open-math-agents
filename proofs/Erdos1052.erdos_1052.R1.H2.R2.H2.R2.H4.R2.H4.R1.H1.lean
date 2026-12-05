import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R2_H4_R1

/-- Peeling one prime power off: the unitary divisors of `p ^ k * a` (with `p ∤ a`) are the unitary divisors
of `a` together with their multiples by `p ^ k`, so the sum picks up the factor `1 + p ^ k`. -/
private theorem unitarySum_prime_pow_mul {p k a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hk : 0 < k)
    (ha : a ≠ 0) :
    ∑ d ∈ (p ^ k * a).divisors.filter (fun d => d.Coprime (p ^ k * a / d)), d
      = (1 + p ^ k) * ∑ d ∈ a.divisors.filter (fun d => d.Coprime (a / d)), d := by
  have hq : 0 < p ^ k := pos_of_ne_zero (pow_ne_zero k hp.ne_zero)
  have hcop : (p ^ k).Coprime a := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)
  have hset : (p ^ k * a).divisors.filter (fun d => d.Coprime (p ^ k * a / d))
      = a.divisors.filter (fun d => d.Coprime (a / d))
        ∪ (a.divisors.filter (fun d => d.Coprime (a / d))).image (fun e => p ^ k * e) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨c, hc⟩, -⟩, hdc⟩
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · rw [zero_mul] at hc
          exact absurd hc (mul_ne_zero hq.ne' ha)
        · exact h
      rw [hc, Nat.mul_div_cancel_left c hd0] at hdc
      by_cases hpd : p ∣ d
      · right
        have hpc : ¬ p ∣ c := fun h =>
          hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hdc hpd h)
        have hqc : (p ^ k).Coprime c := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc)
        have hqd : p ^ k ∣ d := hqc.dvd_of_dvd_mul_right (hc ▸ Dvd.intro a rfl)
        obtain ⟨e, rfl⟩ := hqd
        have hae : a = e * c := by
          apply Nat.eq_of_mul_eq_mul_left hq
          rw [hc, mul_assoc]
        have he0 : 0 < e := Nat.pos_of_mul_pos_left hd0
        refine ⟨e, ⟨⟨⟨c, hae⟩, ha⟩, ?_⟩, rfl⟩
        rw [hae, Nat.mul_div_cancel_left c he0]
        exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hdc
      · left
        have hdq : d.Coprime (p ^ k) :=
          (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)).symm
        have hda : d ∣ a := hdq.dvd_of_dvd_mul_left (hc ▸ Dvd.intro c rfl)
        obtain ⟨e, rfl⟩ := hda
        have hce : c = p ^ k * e := by
          apply Nat.eq_of_mul_eq_mul_left hd0
          rw [← hc]
          ring
        refine ⟨⟨⟨e, rfl⟩, ha⟩, ?_⟩
        rw [Nat.mul_div_cancel_left e hd0]
        exact Nat.Coprime.coprime_dvd_right (hce ▸ Dvd.intro_left _ rfl) hdc
    · rintro (⟨⟨⟨c, rfl⟩, -⟩, hdc⟩ | ⟨e, ⟨⟨⟨c, rfl⟩, -⟩, hec⟩, rfl⟩)
      · have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => ha (by rw [h, zero_mul]))
        rw [Nat.mul_div_cancel_left c hd0] at hdc
        have hdq : d.Coprime (p ^ k) := (Nat.Coprime.coprime_dvd_right (Dvd.intro c rfl) hcop).symm
        refine ⟨⟨Dvd.intro (p ^ k * c) (by ring), mul_ne_zero hq.ne' ha⟩, ?_⟩
        have : p ^ k * (d * c) / d = p ^ k * c := by
          rw [show p ^ k * (d * c) = d * (p ^ k * c) by ring, Nat.mul_div_cancel_left _ hd0]
        rw [this]
        exact Nat.Coprime.mul_right hdq hdc
      · have he0 : 0 < e := Nat.pos_of_ne_zero (fun h => ha (by rw [h, zero_mul]))
        rw [Nat.mul_div_cancel_left c he0] at hec
        have hqc : (p ^ k).Coprime c := Nat.Coprime.coprime_dvd_right (Dvd.intro_left e rfl) hcop
        refine ⟨⟨Dvd.intro c (by ring), mul_ne_zero hq.ne' ha⟩, ?_⟩
        have : p ^ k * (e * c) / (p ^ k * e) = c := by
          rw [show p ^ k * (e * c) = p ^ k * e * c by ring,
            Nat.mul_div_cancel_left c (Nat.mul_pos hq he0)]
        rw [this]
        exact Nat.Coprime.mul_left hqc hec
  have hdisj : Disjoint (a.divisors.filter (fun d => d.Coprime (a / d)))
      ((a.divisors.filter (fun d => d.Coprime (a / d))).image (fun e => p ^ k * e)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_image] at hd'
    obtain ⟨e, -, rfl⟩ := hd'
    exact hpa (dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') e) hd.1.1)
  rw [hset, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq h), ← Finset.mul_sum]
  ring

/-- The sum of the unitary divisors of `n ≠ 0` is `∏ (1 + p ^ e)` over the prime powers `p ^ e ‖ n`. -/
private theorem unitarySum_eq_prod (n : ℕ) : n ≠ 0 →
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  induction n using Nat.recOnPrimePow with
  | zero => intro h; exact absurd rfl h
  | one => intro _; simp [Finset.filter_singleton]
  | prime_pow_mul a p k hp hpa hk ih =>
    intro _
    have ha : a ≠ 0 := by
      rintro rfl
      exact hpa (dvd_zero p)
    have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hpm : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    rw [unitarySum_prime_pow_mul hp hpa hk ha, ih ha, Nat.primeFactors_mul hpk ha,
      Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_union (Finset.disjoint_singleton_left.2 hpm),
      Finset.prod_singleton]
    have h1 : (p ^ k * a).factorization p = k := by
      rw [Nat.factorization_mul hpk ha, Nat.Prime.factorization_pow hp, Finsupp.add_apply,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have h2 : ∀ q ∈ a.primeFactors, 1 + q ^ (p ^ k * a).factorization q = 1 + q ^ a.factorization q := by
      intro q hq
      have hqp : q ≠ p := fun h => hpm (h ▸ hq)
      rw [Nat.factorization_mul hpk ha, Nat.Prime.factorization_pow hp, Finsupp.add_apply,
        Finsupp.single_eq_of_ne hqp, zero_add]
    rw [h1, Finset.prod_congr rfl h2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R2_H4_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R2_H4_R1.H1
  intro n
  unfold Erdos1052.IsUnitaryPerfect
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have key := unitarySum_eq_prod n hn.ne'
    have hsplit : n.divisors.filter (fun d => d.Coprime (n / d))
        = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_insert, Finset.mem_Ico,
        Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, -⟩, hc⟩
        rcases (Nat.le_of_dvd hn hd).eq_or_lt with rfl | hlt
        · left; rfl
        · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hlt⟩, hd, hc⟩
      · rintro (rfl | ⟨-, hd, hc⟩)
        · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
          rw [Nat.div_self hn]
          exact Nat.coprime_one_right d
        · exact ⟨⟨hd, hn.ne'⟩, hc⟩
    have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    rw [hsplit, Finset.sum_insert hnot] at key
    constructor
    · rintro ⟨h, -⟩
      exact ⟨hn, by omega⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, hn⟩
