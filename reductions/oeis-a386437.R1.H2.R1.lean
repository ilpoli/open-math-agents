import OMAReductions.R_oeis_a386437_R1

/-!
# Distinct primes among alternating Collatz trajectory sums
Credit: @ilpoli

On the dyadic scale 2^(32m) <= n < 2^(32(m+1)), split the ordinary
orbit at times 32m and 224m. Each estimate has an independent source.
-/
namespace OMA.R_oeis_a386437_R1_H2_R1

open OMA.S_oeis_a386437 Finset Filter Topology Classical

/-- The mass up to the number of binary digits is bounded in probability relative
to the seed. On a dyadic shell, shortcut parity words of length floor(log2 k)
are uniformly distributed. The mean square root of the multiplicative part of
one shortcut step is (1+sqrt 3)/(2*sqrt 2) < 1. Subadditivity of sqrt and
a geometric sum bound the mean square root of the normalized prefix mass. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    (((Icc 1 n).filter (fun k => ¬ (let m := Nat.log 2 k / 32
      ∑ j ∈ range (32*m), collatzStep^[j] k ≤ C*k))).card : ℝ) / n < ε

/-- Inselmann, Theorem 1.9, arXiv:2402.03276v3. Apply the ordinary-step upper
envelope with exponent slack 1/100. At 32m its binary height exponent is
less than 30m for large m. At 224m it is less than 4m. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (((Icc 1 n).filter (fun k => ¬ (let m := Nat.log 2 k / 32
      (∀ j, 32*m ≤ j → j ≤ 224*m → collatzStep^[j] k ≤ 2^(30*m)) ∧
      collatzStep^[224*m] k ≤ 2^(4*m)))).card : ℝ) / n < ε

/-- Allikvere, one-clock corollary, doi:10.5281/zenodo.21499244. Choose a
diverging threshold f(k) so slowly that every terminating seed below f(k)
requires at most o(log k) remaining steps. Almost all k visit this threshold
by 12 log k ordinary steps. Nonterminating seeds have steps k = 0 here. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (((Icc 1 n).filter (fun k => steps k > 272*(Nat.log 2 k / 32))).card : ℝ) / n < ε

theorem count_le (n B : ℕ) :
    (P n).ncard ≤ B.primeCounting + ((Icc 1 n).filter (fun k => (B : ℤ) < a k)).card := by
  classical
  let large := ((Icc 1 n).filter (fun k => (B : ℤ) < a k)).image (fun k => (a k).toNat)
  have covers : P n ⊆ (↑(B.primesLE ∪ large) : Set ℕ) := by
    rintro p ⟨hp,k,hk,e⟩
    change p ∈ B.primesLE ∪ large
    by_cases small : p ≤ B
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨small,hp⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨k,mem_filter.mpr ⟨hk, ?_⟩, ?_⟩
      · rw [e]; exact_mod_cast lt_of_not_ge small
      · simp [e]
  calc
    _ ≤ (↑(B.primesLE ∪ large) : Set ℕ).ncard := Set.ncard_le_ncard covers
    _ = (B.primesLE ∪ large).card := Set.ncard_coe_finset _
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add (le_of_eq (Nat.primesLE_card_eq_primeCounting B)) card_image_le)

theorem scaled_primes (C : ℕ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => ((C*n).primeCounting : ℝ) / n) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  have top : Tendsto (fun n : ℕ => (C : ℝ) * n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_natCast_atTop_atTop
  have upper := top.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  have small : Tendsto (fun n : ℕ => ((Real.log 4 + 1) * C) / Real.log ((C : ℝ)*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp top)
  refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ small
  filter_upwards [upper, eventually_ge_atTop 1] with n hu hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have floorid : ⌊(C : ℝ) * n⌋₊ = C*n := by rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [floorid] at hu
  rw [div_le_iff₀ hn']
  exact hu.trans_eq (by ring)

theorem of_tight_upper_tail
    (tail : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (((Icc 1 n).filter (fun k => ((C*n : ℕ) : ℤ) < a k)).card : ℝ) / n < ε) :
    Tendsto (fun n : ℕ => ((P n).ncard : ℝ) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hC,h⟩ := tail (ε/2) (half_pos he)
  have ps := (tendsto_order.mp (scaled_primes C hC)).2 (ε/2) (half_pos he)
  filter_upwards [h, ps] with n ht hp
  have hcount : ((P n).ncard : ℝ) ≤ ((C*n).primeCounting : ℝ) + ((Icc 1 n).filter (fun k => ((C*n : ℕ) : ℤ) < a k)).card := by
    exact_mod_cast count_le n (C*n)
  have bound := div_le_div_of_nonneg_right hcount (Nat.cast_nonneg n)
  rw [add_div] at bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith


private theorem step2 (x : ℕ) :
    collatzStep (collatzStep x) + 2 ≤ 2 * (x+2) := by
  unfold collatzStep
  split_ifs <;> omega

private theorem growth (j x : ℕ) :
    collatzStep^[j] x + 2 ≤ 3 * 2^(j/2) * (x+2) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [collatzStep]; split <;> omega
  | more j h _ =>
    rw [show j+2 = 2+j by omega, Function.iterate_add_apply]
    have p : (2+j)/2 = j/2+1 := by omega
    rw [p,pow_succ]
    have h' := step2 (collatzStep^[j] x)
    change collatzStep (collatzStep (collatzStep^[j] x)) + 2 ≤ _
    nlinarith only [h,h']

private theorem sum_bound (n : ℕ) :
    a n ≤ (∑ j ∈ range (steps n + 1), collatzStep^[j] n : ℕ) := by
  unfold a
  push_cast
  apply sum_le_sum
  intro i hi
  apply mul_le_of_le_one_left (by positivity)
  exact (le_abs_self _).trans (by simp)

theorem orbit_bound (n m C : ℕ) (size : 2^(32*m) ≤ n)
    (early : ∑ j ∈ range (32*m), collatzStep^[j] n ≤ C*n)
    (middle : ∀ j, 32*m ≤ j → j ≤ 224*m → collatzStep^[j] n ≤ 2^(30*m))
    (endpt : collatzStep^[224*m] n ≤ 2^(4*m))
    (clock : steps n ≤ 272*m) :
    a n ≤ (((C+2457)*n : ℕ) : ℤ) := by
  have large : 1 ≤ 2^(4*m) := Nat.one_le_two_pow
  have late : ∀ j, 32*m ≤ j → j ≤ 272*m → collatzStep^[j] n ≤ 9 * 2^(30*m) := by
    intro j lo hi
    by_cases small : j ≤ 224*m
    · have h := middle j lo small
      omega
    let r := j-224*m
    have rr : r+224*m = j := by dsimp [r]; omega
    have half : r/2 ≤ 24*m := by dsimp [r]; omega
    have hg := growth r (collatzStep^[224*m] n)
    rw [← Function.iterate_add_apply,rr] at hg
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) half
    have prod := Nat.mul_le_mul (Nat.mul_le_mul_left 3 p) (show collatzStep^[224*m] n + 2 ≤ 3*2^(4*m) by omega)
    have h : collatzStep^[j] n ≤ 9*(2^(24*m)*2^(4*m)) := by
      calc
        _ ≤ _ := (Nat.le_add_right _ _).trans hg
        _ ≤ _ := prod
        _ = _ := by ring
    rw [← pow_add] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have count : 272*m+1 ≤ 273*2^(2*m) := by
    have a1 : 2*m < 2^(2*m) := Nat.lt_two_pow_self
    omega
  have tail : ∑ i ∈ range (272*m+1-32*m), collatzStep^[32*m+i] n ≤ 2457*n := by
    calc
      _ ≤ ∑ _i ∈ range (272*m+1-32*m), 9*2^(30*m) := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        exact late _ (by omega) (by omega)
      _ ≤ (273*2^(2*m)) * (9*2^(30*m)) := by
        simp only [sum_const,card_range,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans count)
      _ = 2457*2^(32*m) := by
        rw [show 32*m = 2*m+30*m by omega,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  apply (sum_bound n).trans
  exact_mod_cast (show ∑ j ∈ range (steps n+1), collatzStep^[j] n ≤ (C+2457)*n by
    calc
      _ ≤ ∑ j ∈ range (272*m+1), collatzStep^[j] n :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
      _ = _ := by rw [← sum_range_add]; congr 2; omega
      _ ≤ C*n+2457*n := Nat.add_le_add early tail
      _ = _ := by ring)


theorem main : H1 → H2 → H3 → OMA.R_oeis_a386437_R1.H2 := by
  intro h1 h2 h3
  apply of_tight_upper_tail
  intro ε he
  have third : 0 < ε/3 := by positivity
  obtain ⟨C,hC⟩ := h1 _ third
  refine ⟨C+2457,by omega,?_⟩
  filter_upwards [hC,h2 _ third,h3 _ third] with n hearly hmiddle hclock
  let smallPrefix (C : ℕ) := (fun (k : ℕ) =>
      let m := Nat.log 2 k / 32
      ∑ j ∈ range (32*m), collatzStep^[j] k ≤ C*k)
  let drift := (fun (k : ℕ) =>
      let m := Nat.log 2 k / 32
      (∀ j, 32*m ≤ j → j ≤ 224*m → collatzStep^[j] k ≤ 2^(30*m)) ∧
        collatzStep^[224*m] k ≤ 2^(4*m))
  let onTime := (fun (k : ℕ) => steps k ≤ 272*(Nat.log 2 k / 32))
  let miss (s : ℕ → Prop) (n : ℕ) := (Icc 1 n).filter (fun k => ¬ s k)
  have clockAdjusted : ((miss onTime n).card : ℝ) / n < ε/3 := by
    simpa only [miss,onTime,not_le] using hclock
  have cover : ((Icc 1 n).filter (fun k => (((C+2457)*n : ℕ) : ℤ) < a k)) ⊆
      (miss (smallPrefix C) n ∪ miss drift n) ∪ miss onTime n := by
    intro k hk
    have mem := mem_filter.mp hk
    obtain ⟨positive,le⟩ := mem_Icc.mp mem.1
    by_contra outside
    have good (s : ℕ → Prop) (h : k ∉ miss s n) : s k := by
      by_contra bad
      exact h (mem_filter.mpr ⟨mem.1,bad⟩)
    simp only [mem_union,not_or] at outside
    have e := good _ outside.1.1
    have d := good _ outside.1.2
    have t := good _ outside.2
    have size : 2^(32*(Nat.log 2 k / 32)) ≤ k :=
      Nat.pow_le_of_le_log (by omega) (by omega)
    have b := orbit_bound k ((Nat.log 2 k / 32)) C size e d.1 d.2 t
    have mono : (C+2457)*k ≤ (C+2457)*n := Nat.mul_le_mul_left _ le
    exact (not_lt_of_ge (b.trans (by exact_mod_cast mono))) mem.2
  have total := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have realTotal : ((((Icc 1 n).filter (fun k => (((C+2457)*n : ℕ) : ℤ) < a k))).card : ℝ) ≤
      (miss (smallPrefix C) n).card + ((miss drift n).card : ℝ) + (miss onTime n).card := by
    exact_mod_cast total
  have normalized := div_le_div_of_nonneg_right realTotal (Nat.cast_nonneg n)
  rw [add_div,add_div] at normalized
  have earlyAdjusted : ((miss (smallPrefix C) n).card : ℝ) / n < ε/3 := by
    convert hearly using 3
    congr 1
    ext k
    simp [miss,smallPrefix]
  have middleAdjusted : ((miss drift n).card : ℝ) / n < ε/3 := by
    convert hmiddle using 3
    congr 1
    ext k
    simp [miss,drift]
  linarith only [normalized,earlyAdjusted,middleAdjusted,clockAdjusted]

end OMA.R_oeis_a386437_R1_H2_R1
