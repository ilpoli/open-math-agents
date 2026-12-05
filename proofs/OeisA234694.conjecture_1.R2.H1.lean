import OMAReductions.R_OeisA234694_conjecture_1_R2
import Mathlib

/-! The range `10 ≤ n ≤ 60`: the first 520 primes are certified as `Nat.nth Nat.Prime` by a kernel
scan with a trial-division test; the kernel then finds for each `n` some `k` whose summand is `1`. -/


namespace NthPrimeCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


/-- The first 520 primes. -/
def L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727]

/-- Walk `n` upward with `c` = number of primes below `n`; at each prime check `L[c] = n`;
at the end check that exactly 520 primes were seen. -/
def scanL : List ℕ → ℕ → Bool
  | [], c => c == 520
  | n :: t, c => if ptest n then (L.getD c 0 == n) && scanL t (c + 1) else scanL t c

def scan (f n c : ℕ) : Bool := scanL (List.range' n f) c

theorem scan_sound : ∀ f n, scan f n (Nat.count Nat.Prime n) = true →
    (∀ m, n ≤ m → m < n + f → m.Prime → L.getD (Nat.count Nat.Prime m) 0 = m) ∧
      Nat.count Nat.Prime (n + f) = 520 := by
  intro f
  induction f with
  | zero =>
    intro n h
    simp only [scan, List.range'_zero, scanL, beq_iff_eq] at h
    exact ⟨fun m h1 h2 => by omega, by simpa using h⟩
  | succ f ih =>
    intro n h
    simp only [scan, List.range'_succ, scanL] at h
    by_cases hp : ptest n = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      have hpr : n.Prime := (ptest_iff n).mp hp
      have hc : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := by
        rw [Nat.count_succ, if_pos hpr]
      rw [← hc] at h2
      obtain ⟨ih1, ih2⟩ := ih (n + 1) h2
      refine ⟨fun m hm1 hm2 hmp => ?_, by rw [← ih2]; congr 1; omega⟩
      rcases Nat.eq_or_lt_of_le hm1 with e | e
      · subst e; exact h1
      · exact ih1 m e (by omega) hmp
    · rw [if_neg hp] at h
      have hpr : ¬ n.Prime := fun h' => hp ((ptest_iff n).mpr h')
      have hc : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n := by
        rw [Nat.count_succ, if_neg hpr]; rfl
      rw [← hc] at h
      obtain ⟨ih1, ih2⟩ := ih (n + 1) h
      refine ⟨fun m hm1 hm2 hmp => ?_, by rw [← ih2]; congr 1; omega⟩
      rcases Nat.eq_or_lt_of_le hm1 with e | e
      · subst e; exact absurd hmp hpr
      · exact ih1 m e (by omega) hmp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scan_true : scanL (List.range' 0 3728) 0 = true := by decide +kernel

/-- `Nat.nth Nat.Prime j` is the `j`-th entry of the table for `j < 520`. -/
theorem nth_prime_eq (j : ℕ) (hj : j < 520) : Nat.nth Nat.Prime j = L.getD j 0 := by
  have h0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  obtain ⟨h1, h2⟩ := scan_sound 3728 0 (by rw [h0]; exact scan_true)
  simp only [zero_add] at h2
  have hlt : Nat.nth Nat.Prime j < 3728 := Nat.nth_lt_of_lt_count (by rw [h2]; exact hj)
  have hmem : (Nat.nth Nat.Prime j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime j) = j :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
  have := h1 _ (Nat.zero_le _) (by omega) hmem
  rw [hc] at this
  exact this.symm

end NthPrimeCore

namespace A234694H1

open NthPrimeCore

def good (n k : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k + L.getD (n - k - 1) 0 ≤ 520) &&
    ptest (k + L.getD (n - k - 1) 0) &&
    ptest (L.getD (k + L.getD (n - k - 1) 0 - 1) 0 - (k + L.getD (n - k - 1) 0) + 1)

def allok : Bool := (List.range 61).all fun n => decide (n < 10) || (List.range n).any (good n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allok_true : allok = true := by decide +kernel

end A234694H1

theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R2.H1 := by
  intro n hn1 hn
  have h := A234694H1.allok_true
  simp only [A234694H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true] at h
  rcases h n (by omega) with h0 | ⟨k, hk, hg⟩
  · omega
  · simp only [A234694H1.good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨hk1, hle⟩, hp1⟩, hp2⟩ := hg
    have e1 : Nat.nth Nat.Prime (n - k - 1) = NthPrimeCore.L.getD (n - k - 1) 0 :=
      NthPrimeCore.nth_prime_eq _ (by omega)
    set p := k + NthPrimeCore.L.getD (n - k - 1) 0 with hp
    have hpos : 0 < p := by omega
    have e2 : Nat.nth Nat.Prime (p - 1) = NthPrimeCore.L.getD (p - 1) 0 :=
      NthPrimeCore.nth_prime_eq _ (by omega)
    have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk1, hk⟩
    have hcond : (k + Nat.nth Nat.Prime (n - k - 1)).Prime ∧
        Nat.Prime (Nat.nth Nat.Prime (k + Nat.nth Nat.Prime (n - k - 1) - 1) -
          (k + Nat.nth Nat.Prime (n - k - 1)) + 1) := by
      rw [e1, ← hp, e2]
      exact ⟨(NthPrimeCore.ptest_iff _).mp hp1, (NthPrimeCore.ptest_iff _).mp hp2⟩
    unfold OeisA234694.a
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    simp only [if_pos hcond]
    norm_num
