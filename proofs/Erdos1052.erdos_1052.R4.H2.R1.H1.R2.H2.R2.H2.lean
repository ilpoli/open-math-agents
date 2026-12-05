import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H2.R1.H1.R2.H2.R2.H2:
-- Primitive prime divisor of 1 + p^a for prime p = 1 (mod 4) and a >= 4.
--
-- Attribution: The cyclotomic Zsigmondy helper lemmas (maxPF through conclude)
-- are adapted under Apache-2.0 from proofs/Erdos1052.erdos_1052.R5.H1.lean
-- (by @yongukpark and @Hankyone), which in turn adapted them from
-- proofs/mo-383878.lean (@JamesSlash) and
-- proofs/Erdos977.erdos_977.variants.schinzel.lean (@sebastianbachmaier).
-- The generalization to arbitrary prime bases p = 1 (mod 4) (including the
-- power-of-two index case where 2 | Phi_{2a}(p) and the direct ZMod 2 parity
-- argument for non-power-of-two indices) and the final assembly are new.

open Polynomial

namespace OMA.E1052R4H2R1H1R2H2R2H2

/-- The largest prime factor of `n` (`0` when there is none). -/
def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [maxPF, hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2 : ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1 : ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have := dvd_sub (hsq.trans hS) key
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0 : ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_nat_complex (p n : ℕ) :
    ‖eval (p : ℂ) (cyclotomic n ℂ)‖ = ((eval (p : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_natCast] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- For an odd base `p >= 5` and an index `n >= 2` that is not a power of `2`,
`Phi_n(p)` is odd. -/
lemma not_two_dvd_cyc (p n : ℕ) (hp_odd : p % 2 = 1) (hn : 2 ≤ n) (hnotpow2 : ¬ ∃ k, n = 2 ^ k) :
    ¬ (2 : ℤ) ∣ eval (p : ℤ) (cyclotomic n ℤ) := by
  intro h2
  obtain ⟨s, m, hm2, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by omega)
  have hm1 : m ≠ 1 := by
    intro h
    apply hnotpow2
    exact ⟨s, by rw [hnm, h, mul_one]⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero (m : ZMod 2) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm2⟩
  have hroot : IsRoot (cyclotomic (2 ^ s * m) (ZMod 2)) (p : ZMod 2) := by
    rw [IsRoot.def, ← hnm]
    have := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod 2))
    simp only [eq_intCast, Int.cast_natCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h2
  have hprim : IsPrimitiveRoot (p : ZMod 2) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have hp1 : (p : ZMod 2) = 1 := by
    have hsub : (((p : ℤ) - 1 : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by omega)
    push_cast at hsub
    exact sub_eq_zero.mp hsub
  have hm_eq : m = 1 := by
    rw [hprim.eq_orderOf, hp1, orderOf_one]
  exact hm1 hm_eq

/-- Zsigmondy's theorem for odd bases `p >= 5` and indices `n >= 2` not a power of `2`. -/
lemma zsigmondy_odd_not_pow2 (p n : ℕ) (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1)
    (hn : 2 ≤ n) (hnotpow2 : ¬ ∃ k, n = 2 ^ k) :
    ∃ q, q.Prime ∧ orderOf (p : ZMod q) = n := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hN1 : 1 < (eval (p : ℤ) (cyclotomic n ℤ)).natAbs := by
    have hge := norm_cyclotomic_ge n (by omega) (p : ℂ)
      (by rw [Complex.norm_natCast]; linarith)
    rw [Complex.norm_natCast, cyc_nat_complex] at hge
    have hφ : 0 < Nat.totient n := Nat.totient_pos.2 (by omega)
    have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ Nat.totient n :=
      le_trans (by linarith : (4 : ℝ) ≤ (p : ℝ) - 1)
        (le_self_pow₀ (by linarith) hφ.ne')
    have h4N : (4 : ℝ) ≤ ((eval (p : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := le_trans h4 hge
    have h4N' : 4 ≤ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs := by exact_mod_cast h4N
    omega
  have hodd : ¬ (2 : ℤ) ∣ eval (p : ℤ) (cyclotomic n ℤ) :=
    not_two_dvd_cyc p n hp_odd hn hnotpow2
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    haveI := Fact.mk hq
    haveI : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (p : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_natCast] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (p : ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    have ha_abs : (2 : ℤ) ≤ |(p : ℤ)| := by
      rw [abs_of_nonneg (by positivity)]; omega
    obtain ⟨h1, h2⟩ := P_lemma (p : ℤ) ha_abs n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (maxPF n).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ maxPF n := by
    have := le_maxPF (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := maxPF n with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (p : ℂ)
    (by rw [Complex.norm_natCast]; linarith)
  rw [← hnm, cyc_nat_complex, Complex.norm_natCast] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hu : (14 / 5 : ℝ) ≤ (p : ℝ) ^ (r ^ (s - 1)) := by
    have hpow : (p : ℝ) ≤ (p : ℝ) ^ (r ^ (s - 1)) :=
      le_self_pow₀ (by linarith) (pow_ne_zero _ (by omega))
    linarith
  have key : (r : ℝ) < ((eval (p : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
    · exact grow _ hu r hr3
    · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (p : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith

/-- If `ord_r(p) = 2 * a` with `a > 0`, then `r ∣ 1 + p ^ a`. -/
lemma dvd_one_add_pow_of_orderOf {p r a : ℕ} (hr : r.Prime) (ha : 0 < a)
    (hord : orderOf (p : ZMod r) = 2 * a) : r ∣ 1 + p ^ a := by
  haveI := Fact.mk hr
  have h1 : (p : ZMod r) ^ a * (p : ZMod r) ^ a = 1 := by
    rw [← pow_add, ← two_mul, ← hord]
    exact pow_orderOf_eq_one _
  have h2 : (p : ZMod r) ^ a ≠ 1 := by
    intro h
    have h3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at h3
    have h4 := Nat.le_of_dvd ha h3
    omega
  have h3 : (p : ZMod r) ^ a = -1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h h2
    · exact h
  have h4 : ((1 + p ^ a : ℕ) : ZMod r) = 0 := by
    push_cast
    rw [h3]
    exact add_neg_cancel 1
  exact (ZMod.natCast_eq_zero_iff _ _).1 h4

end OMA.E1052R4H2R1H1R2H2R2H2

open OMA.E1052R4H2R1H1R2H2R2H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2.H2 := by
  intro p a hp hp4 ha
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  by_cases hpow : ∃ k : ℕ, 2 * a = 2 ^ k
  · obtain ⟨k, hk⟩ := hpow
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k ≤ 2 := by omega
      have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
      omega
    have ha_pow : a = 2 ^ (k - 1) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have hpa4 : p ^ a % 4 = 1 := by
      rw [Nat.pow_mod, hp4, one_pow]
      rfl
    set N := (1 + p ^ a) / 2 with hN_def
    have h2N : 1 + p ^ a = 2 * N := by omega
    have hN_odd : N % 2 = 1 := by omega
    have hpa_ge : 5 ^ 4 ≤ p ^ a := by
      calc 5 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp5 4
        _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
    have hN1 : N ≠ 1 := by omega
    obtain ⟨r, hr, hrN⟩ := Nat.exists_prime_and_dvd hN1
    have hr2 : r ≠ 2 := by
      rintro rfl
      omega
    have hrdvd : r ∣ 1 + p ^ a := by
      rw [h2N]
      exact dvd_mul_of_dvd_right hrN 2
    haveI := Fact.mk hr
    have hpa_neg1 : (p : ZMod r) ^ a = -1 := by
      have h0 : ((1 + p ^ a : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hrdvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hne : (1 : ZMod r) ≠ -1 := by
      intro heq
      have h20 : ((2 : ℕ) : ZMod r) = 0 := by
        have : (1 : ZMod r) + 1 = 0 := by
          nth_rw 2 [heq]
          exact add_neg_cancel 1
        simpa [one_add_one_eq_two] using this
      have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 h20
      have := Nat.le_of_dvd (by norm_num) h2dvd
      have := hr.two_le
      omega
    have h2a_one : (p : ZMod r) ^ (2 * a) = 1 := by
      rw [mul_comm, pow_mul, hpa_neg1]
      norm_num
    have hdvd_2k : orderOf (p : ZMod r) ∣ 2 ^ k := by
      rw [← hk]
      exact orderOf_dvd_of_pow_eq_one h2a_one
    obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd_2k
    have hi_eq_k : i = k := by
      by_contra hne_k
      have hi_le' : i ≤ k - 1 := by omega
      have hord_dvd_a : orderOf (p : ZMod r) ∣ a := by
        rw [hi_eq, ha_pow]
        exact Nat.pow_dvd_pow 2 hi_le'
      have h1 : (p : ZMod r) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.1 hord_dvd_a
      rw [hpa_neg1] at h1
      exact hne h1.symm
    refine ⟨r, hr, hr2, hrdvd, ?_⟩
    rw [hi_eq, hi_eq_k, ← hk]
  · obtain ⟨r, hr, hord⟩ := zsigmondy_odd_not_pow2 p (2 * a) hp5 (by omega) (by omega) hpow
    have hr2 : r ≠ 2 := by
      rintro rfl
      have hp1 : (p : ZMod 2) = 1 := by
        have hsub : (((p : ℤ) - 1 : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by omega)
        push_cast at hsub
        exact sub_eq_zero.mp hsub
      rw [hp1, orderOf_one] at hord
      omega
    exact ⟨r, hr, hr2, dvd_one_add_pow_of_orderOf hr (by omega) hord, hord⟩
