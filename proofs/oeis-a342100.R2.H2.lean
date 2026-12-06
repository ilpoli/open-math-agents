import OMAReductions.R_oeis_a342100_R2



/-!
# The last abundant-number density record

The finite prefix is checked by computing divisor sums from prime factorizations.
For the large-cutoff bound, rough cofactors are counted using explicit periodic discrepancies.
-/

namespace AbundantRecords

open scoped BigOperators

def abundant (n : ℕ) : Prop := n < ∑ d ∈ n.properDivisors, d

instance : DecidablePred abundant := fun n ↦ by unfold abundant; infer_instance

def count (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter abundant).card

def record (n : ℕ) : Prop :=
  abundant n ∧ ∀ j, 1 ≤ j → j < n → count j * n < count n * j

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + p * geometric p n

private theorem geometric_eq_sum (p k : ℕ) :
    geometric p k = ∑ i ∈ Finset.range k, p ^ i := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [geometric, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', add_comm]

private def divisorSum (n : ℕ) : ℕ :=
  let factors := n.primeFactorsList
  (factors.dedup.map (fun p ↦ geometric p (factors.count p + 1))).prod

private theorem divisorSum_eq (n : ℕ) (hn : 0 < n) :
    divisorSum n = ∑ d ∈ n.divisors, d := by
  rw [Nat.sum_divisors hn.ne']
  unfold divisorSum
  simp only [geometric_eq_sum, Nat.primeFactorsList_count_eq]
  rw [← List.prod_toFinset]
  · congr 1
    ext p
    simp only [Nat.primeFactors, List.mem_toFinset, List.mem_dedup]
  · exact List.nodup_dedup _

private def abundantBit (n : ℕ) : Bool := decide (2 * n < divisorSum n)

private theorem abundantBit_spec (n : ℕ) (hn : 0 < n) :
    abundantBit n = true ↔ abundant n := by
  rw [abundantBit, decide_eq_true_eq, divisorSum_eq n hn,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold abundant
  omega

private theorem count_succ (n : ℕ) :
    count (n + 1) = count n + if abundantBit (n + 1) then 1 else 0 := by
  have interval : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold count
  rw [interval, Finset.filter_insert]
  have absent : n + 1 ∉ (Finset.Icc 1 n).filter abundant := by simp
  by_cases h : abundant (n + 1)
  · have hbit := (abundantBit_spec (n + 1) (by omega)).2 h
    simp [h, hbit, Finset.card_insert_of_notMem absent]
  · have hbit : abundantBit (n + 1) ≠ true :=
      fun ht ↦ h ((abundantBit_spec (n + 1) (by omega)).1 ht)
    simp [h, hbit]

private def ratio (n : ℕ) : ℚ := count n / n

private theorem ratio_lt_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ratio a < ratio b ↔ count a * b < count b * a := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [ratio, ratio, div_lt_div_iff₀ haq hbq]
  norm_cast

private structure Scan where
  total : ℕ
  bestAt : ℕ
  bestCount : ℕ
  records : ℕ

private def newRecord (n : ℕ) (s : Scan) : Bool :=
  abundantBit n && decide ((s.total + 1) * s.bestAt > s.bestCount * n)

private def step (n : ℕ) (s : Scan) : Scan :=
  let total := s.total + if abundantBit n then 1 else 0
  if newRecord n s then ⟨total, n, total, s.records + 1⟩
  else ⟨total, s.bestAt, s.bestCount, s.records⟩

private def scan : ℕ → Scan
  | 0 => ⟨0, 1, 0, 0⟩
  | n + 1 => step (n + 1) (scan n)

private noncomputable def pastRecords (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter record

open Classical in
private theorem pastRecords_succ (n : ℕ) :
    (pastRecords (n + 1)).card = (pastRecords n).card + if record (n + 1) then 1 else 0 := by
  classical
  have interval : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold pastRecords
  rw [interval, Finset.filter_insert]
  have absent : n + 1 ∉ (Finset.Icc 1 n).filter record := by simp
  by_cases h : record (n + 1) <;> simp [h, Finset.card_insert_of_notMem absent]

private structure Appropriate (n : ℕ) (s : Scan) : Prop where
  total_eq : s.total = count n
  best_pos : 0 < s.bestAt
  best_le : s.bestAt ≤ max 1 n
  best_count_eq : s.bestCount = count s.bestAt
  ratio_le : ∀ j, 1 ≤ j → j ≤ n → ratio j ≤ ratio s.bestAt
  records_eq : s.records = (pastRecords n).card

private theorem ratio_reaches_iff {n : ℕ} (hn : 0 < n) {s : Scan} (hs : Appropriate n s) :
    newRecord (n + 1) s = true ↔ record (n + 1) := by
  have hpos : 0 < n + 1 := by omega
  have hmax : max 1 n = n := max_eq_right hn
  have hbest : s.bestAt ≤ n := hmax ▸ hs.best_le
  unfold newRecord record
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hbit, hnew⟩
    have htotal : count (n + 1) = s.total + 1 := by
      simp [count_succ, hbit, hs.total_eq]
    have hlt : ratio s.bestAt < ratio (n + 1) := by
      rwa [ratio_lt_iff hs.best_pos hpos, ← hs.best_count_eq, htotal]
    exact ⟨(abundantBit_spec _ hpos).1 hbit,
      fun j hj hj' ↦ (ratio_lt_iff hj hpos).1 ((hs.ratio_le j hj (by omega)).trans_lt hlt)⟩
  · rintro ⟨ha, hr⟩
    have hbit := (abundantBit_spec _ hpos).2 ha
    have htotal : count (n + 1) = s.total + 1 := by
      simp [count_succ, hbit, hs.total_eq]
    exact ⟨hbit, by
      rw [← htotal, hs.best_count_eq]
      exact hr _ hs.best_pos (by omega)⟩

private theorem scan_correct (n : ℕ) : Appropriate n (scan n) := by
  classical
  induction n with
  | zero =>
    have hn0 : count 0 = 0 := by simp [count]
    have hn1 : count 1 = 0 := by simp [count_succ, hn0, abundantBit, divisorSum, geometric]
    exact ⟨hn0.symm, by decide, by decide, hn1.symm, fun j hj hj' ↦ by omega,
      by simp [scan, pastRecords]⟩
  | succ n ih =>
    rcases n with _ | n
    · have hnot : ¬ record 1 := by simp [record, abundant, Nat.properDivisors]
      have hbit : abundantBit 1 = false := by simp [abundantBit, divisorSum]
      have heq : scan 1 = scan 0 := by norm_num [scan, step, newRecord, hbit]
      rw [heq]
      refine ⟨?_, ih.best_pos, ih.best_le, ih.best_count_eq, ?_, ?_⟩
      · simpa [count_succ, hbit] using ih.total_eq
      · intro j hj hj'
        have : j = 1 := by omega
        subst j
        rfl
      · simpa [pastRecords_succ, hnot] using ih.records_eq
    · let i := n + 1
      change Appropriate (i + 1) (step (i + 1) (scan i))
      change Appropriate i (scan i) at ih
      have hi : 0 < i := by omega
      have hi' : 0 < i + 1 := by omega
      have hnew := ratio_reaches_iff hi ih
      have htotal : (scan i).total + (if abundantBit (i + 1) then 1 else 0) = count (i + 1) := by
        simpa only [ih.total_eq] using (count_succ i).symm
      by_cases h : newRecord (i + 1) (scan i) = true
      · have hr := hnew.1 h
        simp only [step, h, if_true]
        refine ⟨htotal, hi', le_max_right .., htotal, ?_, ?_⟩
        · intro j hj hj'
          rcases eq_or_lt_of_le hj' with rfl | hj'
          · exact le_rfl
          · exact ((ratio_lt_iff hj hi').2 (hr.2 j hj hj')).le
        · rw [pastRecords_succ, if_pos hr, ih.records_eq]
      · have hr : ¬ record (i + 1) := fun hrec ↦ h (hnew.2 hrec)
        simp only [step, h]
        refine ⟨htotal, ih.best_pos, ih.best_le.trans (max_le_max le_rfl (by omega)),
          ih.best_count_eq, ?_, ?_⟩
        · intro j hj hj'
          rcases eq_or_lt_of_le hj' with rfl | hj'
          · rw [← not_lt]
            intro hlt
            by_cases ha : abundant (i + 1)
            · have hrec : record (i + 1) := ⟨ha, fun k hk hk' ↦
                (ratio_lt_iff hk hi').1 ((ih.ratio_le k hk (by omega)).trans_lt hlt)⟩
              exact hr hrec
            · have hb : abundantBit (i + 1) = false := by
                simpa using fun hbit ↦ ha ((abundantBit_spec _ hi').1 hbit)
              have heq : count (i + 1) = count i := by simp [count_succ, hb]
              have hmono : ratio (i + 1) ≤ ratio i := by
                rw [ratio, ratio, heq]
                exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hi) (by norm_cast; omega)
              exact (not_lt_of_ge (hmono.trans (ih.ratio_le i hi le_rfl))) hlt
          · exact ih.ratio_le j hj (by omega)
        · simpa [pastRecords_succ, hr] using ih.records_eq

deriving instance DecidableEq for Scan

def resumeRecordScan (start : ℕ) (initial : Scan) : ℕ → Scan
  | 0 => initial
  | n+1 => step (start+n+1) (resumeRecordScan start initial n)

theorem resumeRecordScan_correct (start steps : ℕ) :
    resumeRecordScan start (scan start) steps = scan (start+steps) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [resumeRecordScan, ih, Nat.add_succ, scan] <;> rfl

theorem scanAt0 : scan 0 = ⟨0, 1, 0, 0⟩ := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt180 :
    resumeRecordScan 0 ⟨0, 1, 0, 0⟩ 180 = ⟨41, 114, 27, 18⟩ := by decide +kernel

theorem scanAt180 : scan 180 = ⟨41, 114, 27, 18⟩ := by
  have h := resumeRecordScan_correct 0 180
  simp only [Nat.reduceAdd, scanAt0] at h
  exact h.symm.trans recordResumeAt180

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt360 :
    resumeRecordScan 180 ⟨41, 114, 27, 18⟩ 180 = ⟨85, 354, 84, 19⟩ := by decide +kernel

theorem scanAt360 : scan 360 = ⟨85, 354, 84, 19⟩ := by
  have h := resumeRecordScan_correct 180 180
  simp only [Nat.reduceAdd, scanAt180] at h
  exact h.symm.trans recordResumeAt360

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt540 :
    resumeRecordScan 360 ⟨85, 354, 84, 19⟩ 180 = ⟨130, 504, 122, 35⟩ := by decide +kernel

theorem scanAt540 : scan 540 = ⟨130, 504, 122, 35⟩ := by
  have h := resumeRecordScan_correct 360 180
  simp only [Nat.reduceAdd, scanAt360] at h
  exact h.symm.trans recordResumeAt540

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt720 :
    resumeRecordScan 540 ⟨130, 504, 122, 35⟩ 180 = ⟨174, 654, 160, 44⟩ := by decide +kernel

theorem scanAt720 : scan 720 = ⟨174, 654, 160, 44⟩ := by
  have h := resumeRecordScan_correct 540 180
  simp only [Nat.reduceAdd, scanAt540] at h
  exact h.symm.trans recordResumeAt720

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt900 :
    resumeRecordScan 720 ⟨174, 654, 160, 44⟩ 180 = ⟨220, 840, 206, 46⟩ := by decide +kernel

theorem scanAt900 : scan 900 = ⟨220, 840, 206, 46⟩ := by
  have h := resumeRecordScan_correct 720 180
  simp only [Nat.reduceAdd, scanAt720] at h
  exact h.symm.trans recordResumeAt900

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt1080 :
    resumeRecordScan 900 ⟨220, 840, 206, 46⟩ 180 = ⟨264, 1002, 247, 51⟩ := by decide +kernel

theorem scanAt1080 : scan 1080 = ⟨264, 1002, 247, 51⟩ := by
  have h := resumeRecordScan_correct 900 180
  simp only [Nat.reduceAdd, scanAt900] at h
  exact h.symm.trans recordResumeAt1080

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt1260 :
    resumeRecordScan 1080 ⟨264, 1002, 247, 51⟩ 180 = ⟨308, 1002, 247, 51⟩ := by decide +kernel

theorem scanAt1260 : scan 1260 = ⟨308, 1002, 247, 51⟩ := by
  have h := resumeRecordScan_correct 1080 180
  simp only [Nat.reduceAdd, scanAt1080] at h
  exact h.symm.trans recordResumeAt1260

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt1440 :
    resumeRecordScan 1260 ⟨308, 1002, 247, 51⟩ 180 = ⟨353, 1002, 247, 51⟩ := by decide +kernel

theorem scanAt1440 : scan 1440 = ⟨353, 1002, 247, 51⟩ := by
  have h := resumeRecordScan_correct 1260 180
  simp only [Nat.reduceAdd, scanAt1260] at h
  exact h.symm.trans recordResumeAt1440

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt1620 :
    resumeRecordScan 1440 ⟨353, 1002, 247, 51⟩ 180 = ⟨397, 1002, 247, 51⟩ := by decide +kernel

theorem scanAt1620 : scan 1620 = ⟨397, 1002, 247, 51⟩ := by
  have h := resumeRecordScan_correct 1440 180
  simp only [Nat.reduceAdd, scanAt1440] at h
  exact h.symm.trans recordResumeAt1620

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt1800 :
    resumeRecordScan 1620 ⟨397, 1002, 247, 51⟩ 180 = ⟨443, 1002, 247, 51⟩ := by decide +kernel

theorem scanAt1800 : scan 1800 = ⟨443, 1002, 247, 51⟩ := by
  have h := resumeRecordScan_correct 1620 180
  simp only [Nat.reduceAdd, scanAt1620] at h
  exact h.symm.trans recordResumeAt1800

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt1980 :
    resumeRecordScan 1800 ⟨443, 1002, 247, 51⟩ 180 = ⟨487, 1002, 247, 51⟩ := by decide +kernel

theorem scanAt1980 : scan 1980 = ⟨487, 1002, 247, 51⟩ := by
  have h := resumeRecordScan_correct 1800 180
  simp only [Nat.reduceAdd, scanAt1800] at h
  exact h.symm.trans recordResumeAt1980

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt2160 :
    resumeRecordScan 1980 ⟨487, 1002, 247, 51⟩ 180 = ⟨533, 2094, 518, 61⟩ := by decide +kernel

theorem scanAt2160 : scan 2160 = ⟨533, 2094, 518, 61⟩ := by
  have h := resumeRecordScan_correct 1980 180
  simp only [Nat.reduceAdd, scanAt1980] at h
  exact h.symm.trans recordResumeAt2160

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt2340 :
    resumeRecordScan 2160 ⟨533, 2094, 518, 61⟩ 180 = ⟨577, 2214, 549, 64⟩ := by decide +kernel

theorem scanAt2340 : scan 2340 = ⟨577, 2214, 549, 64⟩ := by
  have h := resumeRecordScan_correct 2160 180
  simp only [Nat.reduceAdd, scanAt2160] at h
  exact h.symm.trans recordResumeAt2340

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt2520 :
    resumeRecordScan 2340 ⟨577, 2214, 549, 64⟩ 180 = ⟨621, 2214, 549, 64⟩ := by decide +kernel

theorem scanAt2520 : scan 2520 = ⟨621, 2214, 549, 64⟩ := by
  have h := resumeRecordScan_correct 2340 180
  simp only [Nat.reduceAdd, scanAt2340] at h
  exact h.symm.trans recordResumeAt2520

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt2700 :
    resumeRecordScan 2520 ⟨621, 2214, 549, 64⟩ 180 = ⟨665, 2214, 549, 64⟩ := by decide +kernel

theorem scanAt2700 : scan 2700 = ⟨665, 2214, 549, 64⟩ := by
  have h := resumeRecordScan_correct 2520 180
  simp only [Nat.reduceAdd, scanAt2520] at h
  exact h.symm.trans recordResumeAt2700

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt2880 :
    resumeRecordScan 2700 ⟨665, 2214, 549, 64⟩ 180 = ⟨711, 2214, 549, 64⟩ := by decide +kernel

theorem scanAt2880 : scan 2880 = ⟨711, 2214, 549, 64⟩ := by
  have h := resumeRecordScan_correct 2700 180
  simp only [Nat.reduceAdd, scanAt2700] at h
  exact h.symm.trans recordResumeAt2880

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt3060 :
    resumeRecordScan 2880 ⟨711, 2214, 549, 64⟩ 180 = ⟨758, 3024, 750, 66⟩ := by decide +kernel

theorem scanAt3060 : scan 3060 = ⟨758, 3024, 750, 66⟩ := by
  have h := resumeRecordScan_correct 2880 180
  simp only [Nat.reduceAdd, scanAt2880] at h
  exact h.symm.trans recordResumeAt3060

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt3240 :
    resumeRecordScan 3060 ⟨758, 3024, 750, 66⟩ 180 = ⟨800, 3024, 750, 66⟩ := by decide +kernel

theorem scanAt3240 : scan 3240 = ⟨800, 3024, 750, 66⟩ := by
  have h := resumeRecordScan_correct 3060 180
  simp only [Nat.reduceAdd, scanAt3060] at h
  exact h.symm.trans recordResumeAt3240

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt3420 :
    resumeRecordScan 3240 ⟨800, 3024, 750, 66⟩ 180 = ⟨848, 3024, 750, 66⟩ := by decide +kernel

theorem scanAt3420 : scan 3420 = ⟨848, 3024, 750, 66⟩ := by
  have h := resumeRecordScan_correct 3240 180
  simp only [Nat.reduceAdd, scanAt3240] at h
  exact h.symm.trans recordResumeAt3420

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt3600 :
    resumeRecordScan 3420 ⟨848, 3024, 750, 66⟩ 180 = ⟨891, 3474, 862, 67⟩ := by decide +kernel

theorem scanAt3600 : scan 3600 = ⟨891, 3474, 862, 67⟩ := by
  have h := resumeRecordScan_correct 3420 180
  simp only [Nat.reduceAdd, scanAt3420] at h
  exact h.symm.trans recordResumeAt3600

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt3780 :
    resumeRecordScan 3600 ⟨891, 3474, 862, 67⟩ 180 = ⟨935, 3474, 862, 67⟩ := by decide +kernel

theorem scanAt3780 : scan 3780 = ⟨935, 3474, 862, 67⟩ := by
  have h := resumeRecordScan_correct 3600 180
  simp only [Nat.reduceAdd, scanAt3600] at h
  exact h.symm.trans recordResumeAt3780

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt3960 :
    resumeRecordScan 3780 ⟨935, 3474, 862, 67⟩ 180 = ⟨981, 3474, 862, 67⟩ := by decide +kernel

theorem scanAt3960 : scan 3960 = ⟨981, 3474, 862, 67⟩ := by
  have h := resumeRecordScan_correct 3780 180
  simp only [Nat.reduceAdd, scanAt3780] at h
  exact h.symm.trans recordResumeAt3960

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt4140 :
    resumeRecordScan 3960 ⟨981, 3474, 862, 67⟩ 180 = ⟨1027, 3474, 862, 67⟩ := by decide +kernel

theorem scanAt4140 : scan 4140 = ⟨1027, 3474, 862, 67⟩ := by
  have h := resumeRecordScan_correct 3960 180
  simp only [Nat.reduceAdd, scanAt3960] at h
  exact h.symm.trans recordResumeAt4140

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt4320 :
    resumeRecordScan 4140 ⟨1027, 3474, 862, 67⟩ 180 = ⟨1072, 4314, 1071, 72⟩ := by decide +kernel

theorem scanAt4320 : scan 4320 = ⟨1072, 4314, 1071, 72⟩ := by
  have h := resumeRecordScan_correct 4140 180
  simp only [Nat.reduceAdd, scanAt4140] at h
  exact h.symm.trans recordResumeAt4320

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt4500 :
    resumeRecordScan 4320 ⟨1072, 4314, 1071, 72⟩ 180 = ⟨1113, 4314, 1071, 72⟩ := by decide +kernel

theorem scanAt4500 : scan 4500 = ⟨1113, 4314, 1071, 72⟩ := by
  have h := resumeRecordScan_correct 4320 180
  simp only [Nat.reduceAdd, scanAt4320] at h
  exact h.symm.trans recordResumeAt4500

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt4680 :
    resumeRecordScan 4500 ⟨1113, 4314, 1071, 72⟩ 180 = ⟨1161, 4314, 1071, 72⟩ := by decide +kernel

theorem scanAt4680 : scan 4680 = ⟨1161, 4314, 1071, 72⟩ := by
  have h := resumeRecordScan_correct 4500 180
  simp only [Nat.reduceAdd, scanAt4500] at h
  exact h.symm.trans recordResumeAt4680

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt4860 :
    resumeRecordScan 4680 ⟨1161, 4314, 1071, 72⟩ 180 = ⟨1206, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt4860 : scan 4860 = ⟨1206, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 4680 180
  simp only [Nat.reduceAdd, scanAt4680] at h
  exact h.symm.trans recordResumeAt4860

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt5040 :
    resumeRecordScan 4860 ⟨1206, 4740, 1179, 78⟩ 180 = ⟨1249, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt5040 : scan 5040 = ⟨1249, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 4860 180
  simp only [Nat.reduceAdd, scanAt4860] at h
  exact h.symm.trans recordResumeAt5040

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt5220 :
    resumeRecordScan 5040 ⟨1249, 4740, 1179, 78⟩ 180 = ⟨1294, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt5220 : scan 5220 = ⟨1294, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 5040 180
  simp only [Nat.reduceAdd, scanAt5040] at h
  exact h.symm.trans recordResumeAt5220

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt5400 :
    resumeRecordScan 5220 ⟨1294, 4740, 1179, 78⟩ 180 = ⟨1339, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt5400 : scan 5400 = ⟨1339, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 5220 180
  simp only [Nat.reduceAdd, scanAt5220] at h
  exact h.symm.trans recordResumeAt5400

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt5580 :
    resumeRecordScan 5400 ⟨1339, 4740, 1179, 78⟩ 180 = ⟨1386, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt5580 : scan 5580 = ⟨1386, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 5400 180
  simp only [Nat.reduceAdd, scanAt5400] at h
  exact h.symm.trans recordResumeAt5580

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt5760 :
    resumeRecordScan 5580 ⟨1386, 4740, 1179, 78⟩ 180 = ⟨1428, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt5760 : scan 5760 = ⟨1428, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 5580 180
  simp only [Nat.reduceAdd, scanAt5580] at h
  exact h.symm.trans recordResumeAt5760

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt5940 :
    resumeRecordScan 5760 ⟨1428, 4740, 1179, 78⟩ 180 = ⟨1476, 4740, 1179, 78⟩ := by decide +kernel

theorem scanAt5940 : scan 5940 = ⟨1476, 4740, 1179, 78⟩ := by
  have h := resumeRecordScan_correct 5760 180
  simp only [Nat.reduceAdd, scanAt5760] at h
  exact h.symm.trans recordResumeAt5940

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt6120 :
    resumeRecordScan 5940 ⟨1476, 4740, 1179, 78⟩ 180 = ⟨1521, 6054, 1506, 82⟩ := by decide +kernel

theorem scanAt6120 : scan 6120 = ⟨1521, 6054, 1506, 82⟩ := by
  have h := resumeRecordScan_correct 5940 180
  simp only [Nat.reduceAdd, scanAt5940] at h
  exact h.symm.trans recordResumeAt6120

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt6300 :
    resumeRecordScan 6120 ⟨1521, 6054, 1506, 82⟩ 180 = ⟨1567, 6294, 1566, 84⟩ := by decide +kernel

theorem scanAt6300 : scan 6300 = ⟨1567, 6294, 1566, 84⟩ := by
  have h := resumeRecordScan_correct 6120 180
  simp only [Nat.reduceAdd, scanAt6120] at h
  exact h.symm.trans recordResumeAt6300

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt6480 :
    resumeRecordScan 6300 ⟨1567, 6294, 1566, 84⟩ 180 = ⟨1613, 6468, 1611, 95⟩ := by decide +kernel

theorem scanAt6480 : scan 6480 = ⟨1613, 6468, 1611, 95⟩ := by
  have h := resumeRecordScan_correct 6300 180
  simp only [Nat.reduceAdd, scanAt6300] at h
  exact h.symm.trans recordResumeAt6480

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt6660 :
    resumeRecordScan 6480 ⟨1613, 6468, 1611, 95⟩ 180 = ⟨1658, 6540, 1629, 99⟩ := by decide +kernel

theorem scanAt6660 : scan 6660 = ⟨1658, 6540, 1629, 99⟩ := by
  have h := resumeRecordScan_correct 6480 180
  simp only [Nat.reduceAdd, scanAt6480] at h
  exact h.symm.trans recordResumeAt6660

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt6840 :
    resumeRecordScan 6660 ⟨1658, 6540, 1629, 99⟩ 180 = ⟨1704, 6834, 1703, 104⟩ := by decide +kernel

theorem scanAt6840 : scan 6840 = ⟨1704, 6834, 1703, 104⟩ := by
  have h := resumeRecordScan_correct 6660 180
  simp only [Nat.reduceAdd, scanAt6660] at h
  exact h.symm.trans recordResumeAt6840

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7020 :
    resumeRecordScan 6840 ⟨1704, 6834, 1703, 104⟩ 180 = ⟨1747, 6834, 1703, 104⟩ := by decide +kernel

theorem scanAt7020 : scan 7020 = ⟨1747, 6834, 1703, 104⟩ := by
  have h := resumeRecordScan_correct 6840 180
  simp only [Nat.reduceAdd, scanAt6840] at h
  exact h.symm.trans recordResumeAt7020

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7200 :
    resumeRecordScan 7020 ⟨1747, 6834, 1703, 104⟩ 180 = ⟨1793, 6834, 1703, 104⟩ := by decide +kernel

theorem scanAt7200 : scan 7200 = ⟨1793, 6834, 1703, 104⟩ := by
  have h := resumeRecordScan_correct 7020 180
  simp only [Nat.reduceAdd, scanAt7020] at h
  exact h.symm.trans recordResumeAt7200

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7253 :
    resumeRecordScan 7200 ⟨1793, 6834, 1703, 104⟩ 53 = ⟨1809, 7252, 1809, 114⟩ := by decide +kernel

theorem scanAt7253 : scan 7253 = ⟨1809, 7252, 1809, 114⟩ := by
  have h := resumeRecordScan_correct 7200 53
  simp only [Nat.reduceAdd, scanAt7200] at h
  exact h.symm.trans recordResumeAt7253

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7254 :
    resumeRecordScan 7253 ⟨1809, 7252, 1809, 114⟩ 1 = ⟨1810, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt7254 : scan 7254 = ⟨1810, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 7253 1
  simp only [Nat.reduceAdd, scanAt7253] at h
  exact h.symm.trans recordResumeAt7254

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7380 :
    resumeRecordScan 7254 ⟨1810, 7254, 1810, 115⟩ 126 = ⟨1838, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt7380 : scan 7380 = ⟨1838, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 7254 126
  simp only [Nat.reduceAdd, scanAt7254] at h
  exact h.symm.trans recordResumeAt7380

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7560 :
    resumeRecordScan 7380 ⟨1838, 7254, 1810, 115⟩ 180 = ⟨1884, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt7560 : scan 7560 = ⟨1884, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 7380 180
  simp only [Nat.reduceAdd, scanAt7380] at h
  exact h.symm.trans recordResumeAt7560

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7740 :
    resumeRecordScan 7560 ⟨1884, 7254, 1810, 115⟩ 180 = ⟨1927, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt7740 : scan 7740 = ⟨1927, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 7560 180
  simp only [Nat.reduceAdd, scanAt7560] at h
  exact h.symm.trans recordResumeAt7740

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt7920 :
    resumeRecordScan 7740 ⟨1927, 7254, 1810, 115⟩ 180 = ⟨1974, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt7920 : scan 7920 = ⟨1974, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 7740 180
  simp only [Nat.reduceAdd, scanAt7740] at h
  exact h.symm.trans recordResumeAt7920

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt8100 :
    resumeRecordScan 7920 ⟨1974, 7254, 1810, 115⟩ 180 = ⟨2021, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt8100 : scan 8100 = ⟨2021, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 7920 180
  simp only [Nat.reduceAdd, scanAt7920] at h
  exact h.symm.trans recordResumeAt8100

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt8280 :
    resumeRecordScan 8100 ⟨2021, 7254, 1810, 115⟩ 180 = ⟨2062, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt8280 : scan 8280 = ⟨2062, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 8100 180
  simp only [Nat.reduceAdd, scanAt8100] at h
  exact h.symm.trans recordResumeAt8280

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt8460 :
    resumeRecordScan 8280 ⟨2062, 7254, 1810, 115⟩ 180 = ⟨2108, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt8460 : scan 8460 = ⟨2108, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 8280 180
  simp only [Nat.reduceAdd, scanAt8280] at h
  exact h.symm.trans recordResumeAt8460

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt8640 :
    resumeRecordScan 8460 ⟨2108, 7254, 1810, 115⟩ 180 = ⟨2154, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt8640 : scan 8640 = ⟨2154, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 8460 180
  simp only [Nat.reduceAdd, scanAt8460] at h
  exact h.symm.trans recordResumeAt8640

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt8820 :
    resumeRecordScan 8640 ⟨2154, 7254, 1810, 115⟩ 180 = ⟨2196, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt8820 : scan 8820 = ⟨2196, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 8640 180
  simp only [Nat.reduceAdd, scanAt8640] at h
  exact h.symm.trans recordResumeAt8820

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9000 :
    resumeRecordScan 8820 ⟨2196, 7254, 1810, 115⟩ 180 = ⟨2240, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9000 : scan 9000 = ⟨2240, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 8820 180
  simp only [Nat.reduceAdd, scanAt8820] at h
  exact h.symm.trans recordResumeAt9000

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9180 :
    resumeRecordScan 9000 ⟨2240, 7254, 1810, 115⟩ 180 = ⟨2285, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9180 : scan 9180 = ⟨2285, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9000 180
  simp only [Nat.reduceAdd, scanAt9000] at h
  exact h.symm.trans recordResumeAt9180

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9360 :
    resumeRecordScan 9180 ⟨2285, 7254, 1810, 115⟩ 180 = ⟨2334, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9360 : scan 9360 = ⟨2334, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9180 180
  simp only [Nat.reduceAdd, scanAt9180] at h
  exact h.symm.trans recordResumeAt9360

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9540 :
    resumeRecordScan 9360 ⟨2334, 7254, 1810, 115⟩ 180 = ⟨2375, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9540 : scan 9540 = ⟨2375, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9360 180
  simp only [Nat.reduceAdd, scanAt9360] at h
  exact h.symm.trans recordResumeAt9540

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9720 :
    resumeRecordScan 9540 ⟨2375, 7254, 1810, 115⟩ 180 = ⟨2421, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9720 : scan 9720 = ⟨2421, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9540 180
  simp only [Nat.reduceAdd, scanAt9540] at h
  exact h.symm.trans recordResumeAt9720

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9810 :
    resumeRecordScan 9720 ⟨2421, 7254, 1810, 115⟩ 90 = ⟨2445, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9810 : scan 9810 = ⟨2445, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9720 90
  simp only [Nat.reduceAdd, scanAt9720] at h
  exact h.symm.trans recordResumeAt9810

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9900 :
    resumeRecordScan 9810 ⟨2445, 7254, 1810, 115⟩ 90 = ⟨2465, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9900 : scan 9900 = ⟨2465, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9810 90
  simp only [Nat.reduceAdd, scanAt9810] at h
  exact h.symm.trans recordResumeAt9900

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt9950 :
    resumeRecordScan 9900 ⟨2465, 7254, 1810, 115⟩ 50 = ⟨2477, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt9950 : scan 9950 = ⟨2477, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9900 50
  simp only [Nat.reduceAdd, scanAt9900] at h
  exact h.symm.trans recordResumeAt9950

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem recordResumeAt10000 :
    resumeRecordScan 9950 ⟨2477, 7254, 1810, 115⟩ 50 = ⟨2488, 7254, 1810, 115⟩ := by decide +kernel

theorem scanAt10000 : scan 10000 = ⟨2488, 7254, 1810, 115⟩ := by
  have h := resumeRecordScan_correct 9950 50
  simp only [Nat.reduceAdd, scanAt9950] at h
  exact h.symm.trans recordResumeAt10000

theorem at7254 : newRecord 7254 (scan 7253) = true ∧
    (scan 7254).bestAt = 7254 ∧ (scan 7254).bestCount = 1810 ∧
    (scan 7254).records = 115 := by
  rw [scanAt7253, scanAt7254]
  decide +kernel

theorem bounded_records : record 7254 ∧ count 7254 = 1810 ∧ (pastRecords 7254).card = 115 := by
  have bestCount := (scan_correct 7254).best_count_eq
  rw [at7254.2.1, at7254.2.2.1] at bestCount
  exact ⟨(ratio_reaches_iff (n := 7253) (by decide) (scan_correct 7253)).1 at7254.1,
    bestCount.symm, (scan_correct 7254).records_eq.symm.trans at7254.2.2.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at10000 : (scan 10000).bestAt = 7254 := by rw [scanAt10000]

theorem record_iff_registered (n : ℕ) :
    record n ↔ n ∈ OMA.S_oeis_a342100.records := by
  have abundant_def : abundant n ↔ OMA.S_oeis_a342100.IsAbundant n := Iff.rfl
  have ratio_def (k : ℕ) : ratio k = OMA.S_oeis_a342100.rho k := rfl
  change (abundant n ∧ _) ↔ (OMA.S_oeis_a342100.IsAbundant n ∧ _)
  rw [← abundant_def]
  refine and_congr_right (fun _ ↦ ⟨?_, ?_⟩)
  · intro h j hj hjn
    rw [← ratio_def, ← ratio_def]
    exact (ratio_lt_iff hj (by omega)).2 (h j hj hjn)
  · intro h j hj hjn
    apply (ratio_lt_iff hj (by omega)).1
    simpa only [ratio_def] using h j hj hjn

open Classical in
theorem bounded_registered_records :
    7254 ∈ OMA.S_oeis_a342100.records ∧
    OMA.S_oeis_a342100.rho 7254 = 1810 / 7254 ∧
    ((Finset.Icc 1 7254).filter (· ∈ OMA.S_oeis_a342100.records)).card = 115 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → OMA.S_oeis_a342100.rho n ≤ OMA.S_oeis_a342100.rho 7254 := by
  obtain ⟨hrecord, hcount, hcard⟩ := bounded_records
  have hfinset : pastRecords 7254 =
      (Finset.Icc 1 7254).filter (· ∈ OMA.S_oeis_a342100.records) := by
    ext n
    simp only [pastRecords, Finset.mem_filter, record_iff_registered]
  exact ⟨(record_iff_registered _).1 hrecord,
    by change ratio 7254 = _; rw [ratio, hcount]; norm_num,
    hfinset ▸ hcard, fun n hn hn' ↦ by
      have h := (scan_correct 10000).ratio_le n hn hn'
      rw [at10000] at h
      exact h⟩
end AbundantRecords
namespace AbundantRecords

open Finset

def roughCount (wheel x : ℕ) : ℕ := ((Icc 1 x).filter (wheel.Coprime ·)).card

private theorem card_multiples_coprime (wheel p x : ℕ) (hp : 0 < p)
    (hc : wheel.Coprime p) :
    (((Icc 1 x).filter (wheel.Coprime ·)).filter (p ∣ ·)).card = roughCount wheel (x / p) := by
  unfold roughCount
  symm
  refine Finset.card_nbij' (· * p) (· / p) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨⟨Nat.mul_pos ha.1.1 hp, (Nat.le_div_iff_mul_le hp).1 ha.1.2⟩,
      Nat.coprime_mul_iff_right.2 ⟨ha.2, hc⟩⟩, dvd_mul_left _ _⟩
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    have heq : b / p * p = b := Nat.div_mul_cancel hb.2
    have hb' : 0 < b / p := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at heq
      omega
    have hcp : wheel.Coprime (b / p * p) := by rw [heq]; exact hb.1.2
    exact ⟨⟨hb', Nat.div_le_div_right hb.1.1.2⟩,
      (Nat.coprime_mul_iff_right.1 hcp).1⟩
  · intro a _
    exact Nat.mul_div_cancel _ hp
  · intro b hb
    exact Nat.div_mul_cancel (Finset.mem_filter.1 hb).2

theorem roughCount_prime_mul (wheel p x : ℕ) (hp : p.Prime) (hc : wheel.Coprime p) :
    roughCount (wheel * p) x + roughCount wheel (x / p) = roughCount wheel x := by
  have h : ((Icc 1 x).filter ((wheel * p).Coprime ·)) =
      (((Icc 1 x).filter (wheel.Coprime ·)).filter (fun n ↦ ¬ p ∣ n)) := by
    ext n
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_left, hp.dvd_iff_not_coprime,
      not_not, and_assoc]
  rw [roughCount, h, ← card_multiples_coprime wheel p x hp.pos hc, add_comm]
  exact Finset.card_filter_add_card_filter_not _

private theorem roughCount_add_period (wheel x : ℕ) :
    roughCount wheel (x + wheel) = roughCount wheel x + wheel.totient := by
  have h : Icc 1 (x + wheel) = Icc 1 x ∪ Ico (x + 1) (x + 1 + wheel) := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ico]
    omega
  have disj : Disjoint ((Icc 1 x).filter (wheel.Coprime ·))
      ((Ico (x + 1) (x + 1 + wheel)).filter (wheel.Coprime ·)) := by
    rw [Finset.disjoint_left]
    intro n ha hb
    simp only [mem_filter, mem_Icc, mem_Ico] at ha hb
    omega
  unfold roughCount
  rw [h, filter_union, Finset.card_union_of_disjoint disj, Nat.filter_coprime_Ico_eq_totient]

theorem roughCount_period_multiple (wheel r q : ℕ) :
    roughCount wheel (r + q * wheel) = roughCount wheel r + q * wheel.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, roughCount_add_period, ih, Nat.add_assoc]

def roughError (wheel : ℕ) (density cutoff : ℚ) : ℚ :=
  (roughCount wheel ⌊cutoff⌋₊ : ℚ) - density * cutoff

theorem roughError_prime_mul (wheel p : ℕ) (hp : p.Prime) (hc : wheel.Coprime p)
    (density cutoff : ℚ) :
    roughError (wheel * p) (density * (1 - 1 / p)) cutoff =
      roughError wheel density cutoff - roughError wheel density (cutoff / p) := by
  have h := roughCount_prime_mul wheel p ⌊cutoff⌋₊ hp hc
  have hq : (roughCount (wheel * p) ⌊cutoff⌋₊ : ℚ) + roughCount wheel (⌊cutoff⌋₊ / p) =
      roughCount wheel ⌊cutoff⌋₊ := by exact_mod_cast h
  simp only [roughError, Nat.floor_div_natCast]
  rw [← hq]
  simp only [div_eq_mul_inv]
  ring

theorem roughError_bounded_mul (wheel p : ℕ) (hp : p.Prime) (hc : wheel.Coprime p)
    (density bound : ℚ) (h : ∀ t : ℚ, 0 ≤ t → |roughError wheel density t| ≤ bound)
    (cutoff : ℚ) (hx : 0 ≤ cutoff) :
    |roughError (wheel * p) (density * (1 - 1 / p)) cutoff| ≤ 2 * bound := by
  rw [roughError_prime_mul wheel p hp hc]
  have hdiv : 0 ≤ cutoff / (p : ℚ) := by positivity
  have h₁ := abs_le.1 (h cutoff hx)
  have h₂ := abs_le.1 (h (cutoff / p) hdiv)
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem roughError_bounded_of_period (wheel : ℕ) (hw : 0 < wheel) (bound : ℚ)
    (h : ∀ r : ℕ, r < wheel →
      -bound ≤ (roughCount wheel r : ℚ) - (wheel.totient : ℚ) / wheel * (r + 1) ∧
      (roughCount wheel r : ℚ) - (wheel.totient : ℚ) / wheel * r ≤ bound)
    (x : ℚ) (hx : 0 ≤ x) :
    |roughError wheel ((wheel.totient : ℚ) / wheel) x| ≤ bound := by
  let n := ⌊x⌋₊
  let r := n % wheel
  let q := n / wheel
  have hn : n = r + q * wheel := by simpa [r, q, Nat.mul_comm q wheel] using
    (Nat.mod_add_div n wheel).symm
  have hnQ : (n : ℚ) = (r : ℚ) + (q : ℚ) * wheel := by exact_mod_cast hn
  have hc : (roughCount wheel n : ℚ) = (roughCount wheel r : ℚ) + q * (wheel.totient : ℚ) := by
    exact_mod_cast (show roughCount wheel n = roughCount wheel r + q * wheel.totient by
      rw [hn, roughCount_period_multiple])
  have heq : roughError wheel ((wheel.totient : ℚ) / wheel) x =
      (roughCount wheel r : ℚ) - (wheel.totient : ℚ) / wheel * (x - (q : ℚ) * wheel) := by
    change (roughCount wheel n : ℚ) - _ = _
    rw [hc]
    have hwQ : (wheel : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  have hxlo : (r : ℚ) ≤ x - (q : ℚ) * wheel := by
    have hl := Nat.floor_le hx
    change (n : ℚ) ≤ x at hl
    rw [hnQ] at hl
    linarith
  have hxhi : x - (q : ℚ) * wheel ≤ (r : ℚ) + 1 := by
    have hl := Nat.lt_floor_add_one x
    change x < (n : ℚ) + 1 at hl
    rw [hnQ] at hl
    linarith
  have hd : (0 : ℚ) ≤ (wheel.totient : ℚ) / wheel := by positivity
  have hb := h r (Nat.mod_lt n hw)
  rw [heq, abs_le]
  exact ⟨hb.1.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hxhi hd) _),
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hxlo hd) _).trans hb.2⟩

private theorem roughCount_succ (wheel n : ℕ) :
    roughCount wheel (n + 1) = roughCount wheel n + if wheel.Coprime (n + 1) then 1 else 0 := by
  have interval : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  unfold roughCount
  rw [interval, filter_insert]
  have absent : n + 1 ∉ (Icc 1 n).filter (wheel.Coprime ·) := by simp
  by_cases h : wheel.Coprime (n + 1)
  · rw [if_pos h, if_pos h, card_insert_of_notMem absent]
  · rw [if_neg h, if_neg h, Nat.add_zero]

private def checkPeriod (wheel totient bound : ℕ) : ℕ → ℕ × Bool
  | 0 => (0, decide (totient ≤ bound))
  | n + 1 =>
    let (previous, checked) := checkPeriod wheel totient bound n
    let current := previous + if wheel.Coprime (n + 1) then 1 else 0
    (current, checked && decide (wheel * current ≤ totient * (n + 1) + bound ∧
      totient * (n + 2) ≤ wheel * current + bound))

private theorem checkPeriod_count (wheel totient bound n : ℕ) :
    (checkPeriod wheel totient bound n).1 = roughCount wheel n := by
  induction n with
  | zero => simp [checkPeriod, roughCount]
  | succ n ih =>
    rcases heq : checkPeriod wheel totient bound n with ⟨previous, checked⟩
    simp only [heq] at ih
    simp only [checkPeriod, heq, ih, roughCount_succ]

private theorem checkPeriod_correct (wheel totient bound n : ℕ)
    (h : (checkPeriod wheel totient bound n).2 = true) :
    ∀ r ≤ n, wheel * roughCount wheel r ≤ totient * r + bound ∧
      totient * (r + 1) ≤ wheel * roughCount wheel r + bound := by
  induction n with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    simp [checkPeriod] at h
    simpa [roughCount] using h
  | succ n ih =>
    intro r hr
    rcases heq : checkPeriod wheel totient bound n with ⟨previous, checked⟩
    have hp := checkPeriod_count wheel totient bound n
    simp only [heq] at hp
    simp only [checkPeriod, heq, hp, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hr with rfl | hr
    · simpa only [roughCount_succ] using h.2
    · exact ih (by simpa only [heq] using h.1) r (by omega)

private theorem roughError_checked (wheel totient bound : ℕ) (hw : 0 < wheel)
    (ht : wheel.totient = totient)
    (hc : (checkPeriod wheel totient bound (wheel - 1)).2 = true)
    (x : ℚ) (hx : 0 ≤ x) :
    |roughError wheel ((wheel.totient : ℚ) / wheel) x| ≤ (bound : ℚ) / wheel := by
  apply roughError_bounded_of_period wheel hw _ (x := x) (hx := hx)
  intro r hr
  rcases checkPeriod_correct wheel totient bound (wheel - 1) hc r (by omega) with ⟨ha, hb⟩
  have hwq : (0 : ℚ) < wheel := by exact_mod_cast hw
  have haq : (wheel : ℚ) * roughCount wheel r ≤ (totient : ℚ) * r + bound := by
    exact_mod_cast ha
  have hbq : (totient : ℚ) * (r + 1) ≤ (wheel : ℚ) * roughCount wheel r + bound := by
    exact_mod_cast hb
  rw [ht]
  constructor <;> field_simp [hwq.ne'] <;> linarith

private def checkPeriodFrom (wheel totient bound start : ℕ) (initial : ℕ × Bool) :
    ℕ → ℕ × Bool
  | 0 => initial
  | length + 1 =>
    let (previous, checked) := checkPeriodFrom wheel totient bound start initial length
    let n := start + length + 1
    let current := previous + if wheel.Coprime n then 1 else 0
    (current, checked && decide (wheel * current ≤ totient * n + bound ∧
      totient * (n + 1) ≤ wheel * current + bound))

private theorem checkPeriodFrom_eq (wheel totient bound start length : ℕ) :
    checkPeriodFrom wheel totient bound start (checkPeriod wheel totient bound start) length =
      checkPeriod wheel totient bound (start + length) := by
  induction length with
  | zero => rfl
  | succ length ih =>
    rw [checkPeriodFrom, ih]
    rfl

private theorem checkPeriod30030At0 :
    checkPeriod 30030 5760 106530 0 = (0, true) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block500 :
    checkPeriodFrom 30030 5760 106530 0 (0, true) 500 = (96, true) :=
  by decide +kernel

private theorem checkPeriod30030At500 : checkPeriod 30030 5760 106530 500 = (96, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 0
        (checkPeriod 30030 5760 106530 0) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 0 500).symm
    _ = (96, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 0 initial 500)
        checkPeriod30030At0).trans checkPeriod30030Block500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block1000 :
    checkPeriodFrom 30030 5760 106530 500 (96, true) 500 = (190, true) :=
  by decide +kernel

private theorem checkPeriod30030At1000 : checkPeriod 30030 5760 106530 1000 = (190, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 500
        (checkPeriod 30030 5760 106530 500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 500 500).symm
    _ = (190, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 500 initial 500)
        checkPeriod30030At500).trans checkPeriod30030Block1000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block1500 :
    checkPeriodFrom 30030 5760 106530 1000 (190, true) 500 = (287, true) :=
  by decide +kernel

private theorem checkPeriod30030At1500 : checkPeriod 30030 5760 106530 1500 = (287, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 1000
        (checkPeriod 30030 5760 106530 1000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 1000 500).symm
    _ = (287, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 1000 initial 500)
        checkPeriod30030At1000).trans checkPeriod30030Block1500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block2000 :
    checkPeriodFrom 30030 5760 106530 1500 (287, true) 500 = (384, true) :=
  by decide +kernel

private theorem checkPeriod30030At2000 : checkPeriod 30030 5760 106530 2000 = (384, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 1500
        (checkPeriod 30030 5760 106530 1500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 1500 500).symm
    _ = (384, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 1500 initial 500)
        checkPeriod30030At1500).trans checkPeriod30030Block2000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block2500 :
    checkPeriodFrom 30030 5760 106530 2000 (384, true) 500 = (479, true) :=
  by decide +kernel

private theorem checkPeriod30030At2500 : checkPeriod 30030 5760 106530 2500 = (479, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 2000
        (checkPeriod 30030 5760 106530 2000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 2000 500).symm
    _ = (479, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 2000 initial 500)
        checkPeriod30030At2000).trans checkPeriod30030Block2500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block3000 :
    checkPeriodFrom 30030 5760 106530 2500 (479, true) 500 = (575, true) :=
  by decide +kernel

private theorem checkPeriod30030At3000 : checkPeriod 30030 5760 106530 3000 = (575, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 2500
        (checkPeriod 30030 5760 106530 2500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 2500 500).symm
    _ = (575, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 2500 initial 500)
        checkPeriod30030At2500).trans checkPeriod30030Block3000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block3500 :
    checkPeriodFrom 30030 5760 106530 3000 (575, true) 500 = (671, true) :=
  by decide +kernel

private theorem checkPeriod30030At3500 : checkPeriod 30030 5760 106530 3500 = (671, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 3000
        (checkPeriod 30030 5760 106530 3000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 3000 500).symm
    _ = (671, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 3000 initial 500)
        checkPeriod30030At3000).trans checkPeriod30030Block3500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block4000 :
    checkPeriodFrom 30030 5760 106530 3500 (671, true) 500 = (766, true) :=
  by decide +kernel

private theorem checkPeriod30030At4000 : checkPeriod 30030 5760 106530 4000 = (766, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 3500
        (checkPeriod 30030 5760 106530 3500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 3500 500).symm
    _ = (766, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 3500 initial 500)
        checkPeriod30030At3500).trans checkPeriod30030Block4000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block4500 :
    checkPeriodFrom 30030 5760 106530 4000 (766, true) 500 = (864, true) :=
  by decide +kernel

private theorem checkPeriod30030At4500 : checkPeriod 30030 5760 106530 4500 = (864, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 4000
        (checkPeriod 30030 5760 106530 4000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 4000 500).symm
    _ = (864, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 4000 initial 500)
        checkPeriod30030At4000).trans checkPeriod30030Block4500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block5000 :
    checkPeriodFrom 30030 5760 106530 4500 (864, true) 500 = (959, true) :=
  by decide +kernel

private theorem checkPeriod30030At5000 : checkPeriod 30030 5760 106530 5000 = (959, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 4500
        (checkPeriod 30030 5760 106530 4500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 4500 500).symm
    _ = (959, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 4500 initial 500)
        checkPeriod30030At4500).trans checkPeriod30030Block5000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block5500 :
    checkPeriodFrom 30030 5760 106530 5000 (959, true) 500 = (1054, true) :=
  by decide +kernel

private theorem checkPeriod30030At5500 : checkPeriod 30030 5760 106530 5500 = (1054, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 5000
        (checkPeriod 30030 5760 106530 5000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 5000 500).symm
    _ = (1054, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 5000 initial 500)
        checkPeriod30030At5000).trans checkPeriod30030Block5500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block6000 :
    checkPeriodFrom 30030 5760 106530 5500 (1054, true) 500 = (1151, true) :=
  by decide +kernel

private theorem checkPeriod30030At6000 : checkPeriod 30030 5760 106530 6000 = (1151, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 5500
        (checkPeriod 30030 5760 106530 5500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 5500 500).symm
    _ = (1151, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 5500 initial 500)
        checkPeriod30030At5500).trans checkPeriod30030Block6000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block6500 :
    checkPeriodFrom 30030 5760 106530 6000 (1151, true) 500 = (1248, true) :=
  by decide +kernel

private theorem checkPeriod30030At6500 : checkPeriod 30030 5760 106530 6500 = (1248, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 6000
        (checkPeriod 30030 5760 106530 6000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 6000 500).symm
    _ = (1248, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 6000 initial 500)
        checkPeriod30030At6000).trans checkPeriod30030Block6500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block7000 :
    checkPeriodFrom 30030 5760 106530 6500 (1248, true) 500 = (1344, true) :=
  by decide +kernel

private theorem checkPeriod30030At7000 : checkPeriod 30030 5760 106530 7000 = (1344, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 6500
        (checkPeriod 30030 5760 106530 6500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 6500 500).symm
    _ = (1344, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 6500 initial 500)
        checkPeriod30030At6500).trans checkPeriod30030Block7000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block7500 :
    checkPeriodFrom 30030 5760 106530 7000 (1344, true) 500 = (1439, true) :=
  by decide +kernel

private theorem checkPeriod30030At7500 : checkPeriod 30030 5760 106530 7500 = (1439, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 7000
        (checkPeriod 30030 5760 106530 7000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 7000 500).symm
    _ = (1439, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 7000 initial 500)
        checkPeriod30030At7000).trans checkPeriod30030Block7500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block8000 :
    checkPeriodFrom 30030 5760 106530 7500 (1439, true) 500 = (1535, true) :=
  by decide +kernel

private theorem checkPeriod30030At8000 : checkPeriod 30030 5760 106530 8000 = (1535, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 7500
        (checkPeriod 30030 5760 106530 7500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 7500 500).symm
    _ = (1535, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 7500 initial 500)
        checkPeriod30030At7500).trans checkPeriod30030Block8000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block8500 :
    checkPeriodFrom 30030 5760 106530 8000 (1535, true) 500 = (1630, true) :=
  by decide +kernel

private theorem checkPeriod30030At8500 : checkPeriod 30030 5760 106530 8500 = (1630, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 8000
        (checkPeriod 30030 5760 106530 8000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 8000 500).symm
    _ = (1630, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 8000 initial 500)
        checkPeriod30030At8000).trans checkPeriod30030Block8500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block9000 :
    checkPeriodFrom 30030 5760 106530 8500 (1630, true) 500 = (1726, true) :=
  by decide +kernel

private theorem checkPeriod30030At9000 : checkPeriod 30030 5760 106530 9000 = (1726, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 8500
        (checkPeriod 30030 5760 106530 8500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 8500 500).symm
    _ = (1726, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 8500 initial 500)
        checkPeriod30030At8500).trans checkPeriod30030Block9000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block9500 :
    checkPeriodFrom 30030 5760 106530 9000 (1726, true) 500 = (1823, true) :=
  by decide +kernel

private theorem checkPeriod30030At9500 : checkPeriod 30030 5760 106530 9500 = (1823, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 9000
        (checkPeriod 30030 5760 106530 9000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 9000 500).symm
    _ = (1823, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 9000 initial 500)
        checkPeriod30030At9000).trans checkPeriod30030Block9500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block10000 :
    checkPeriodFrom 30030 5760 106530 9500 (1823, true) 500 = (1917, true) :=
  by decide +kernel

private theorem checkPeriod30030At10000 : checkPeriod 30030 5760 106530 10000 = (1917, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 9500
        (checkPeriod 30030 5760 106530 9500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 9500 500).symm
    _ = (1917, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 9500 initial 500)
        checkPeriod30030At9500).trans checkPeriod30030Block10000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block10500 :
    checkPeriodFrom 30030 5760 106530 10000 (1917, true) 500 = (2015, true) :=
  by decide +kernel

private theorem checkPeriod30030At10500 : checkPeriod 30030 5760 106530 10500 = (2015, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 10000
        (checkPeriod 30030 5760 106530 10000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 10000 500).symm
    _ = (2015, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 10000 initial 500)
        checkPeriod30030At10000).trans checkPeriod30030Block10500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block11000 :
    checkPeriodFrom 30030 5760 106530 10500 (2015, true) 500 = (2112, true) :=
  by decide +kernel

private theorem checkPeriod30030At11000 : checkPeriod 30030 5760 106530 11000 = (2112, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 10500
        (checkPeriod 30030 5760 106530 10500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 10500 500).symm
    _ = (2112, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 10500 initial 500)
        checkPeriod30030At10500).trans checkPeriod30030Block11000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block11500 :
    checkPeriodFrom 30030 5760 106530 11000 (2112, true) 500 = (2205, true) :=
  by decide +kernel

private theorem checkPeriod30030At11500 : checkPeriod 30030 5760 106530 11500 = (2205, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 11000
        (checkPeriod 30030 5760 106530 11000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 11000 500).symm
    _ = (2205, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 11000 initial 500)
        checkPeriod30030At11000).trans checkPeriod30030Block11500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block12000 :
    checkPeriodFrom 30030 5760 106530 11500 (2205, true) 500 = (2302, true) :=
  by decide +kernel

private theorem checkPeriod30030At12000 : checkPeriod 30030 5760 106530 12000 = (2302, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 11500
        (checkPeriod 30030 5760 106530 11500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 11500 500).symm
    _ = (2302, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 11500 initial 500)
        checkPeriod30030At11500).trans checkPeriod30030Block12000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block12500 :
    checkPeriodFrom 30030 5760 106530 12000 (2302, true) 500 = (2398, true) :=
  by decide +kernel

private theorem checkPeriod30030At12500 : checkPeriod 30030 5760 106530 12500 = (2398, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 12000
        (checkPeriod 30030 5760 106530 12000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 12000 500).symm
    _ = (2398, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 12000 initial 500)
        checkPeriod30030At12000).trans checkPeriod30030Block12500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block13000 :
    checkPeriodFrom 30030 5760 106530 12500 (2398, true) 500 = (2494, true) :=
  by decide +kernel

private theorem checkPeriod30030At13000 : checkPeriod 30030 5760 106530 13000 = (2494, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 12500
        (checkPeriod 30030 5760 106530 12500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 12500 500).symm
    _ = (2494, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 12500 initial 500)
        checkPeriod30030At12500).trans checkPeriod30030Block13000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block13500 :
    checkPeriodFrom 30030 5760 106530 13000 (2494, true) 500 = (2589, true) :=
  by decide +kernel

private theorem checkPeriod30030At13500 : checkPeriod 30030 5760 106530 13500 = (2589, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 13000
        (checkPeriod 30030 5760 106530 13000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 13000 500).symm
    _ = (2589, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 13000 initial 500)
        checkPeriod30030At13000).trans checkPeriod30030Block13500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block14000 :
    checkPeriodFrom 30030 5760 106530 13500 (2589, true) 500 = (2686, true) :=
  by decide +kernel

private theorem checkPeriod30030At14000 : checkPeriod 30030 5760 106530 14000 = (2686, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 13500
        (checkPeriod 30030 5760 106530 13500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 13500 500).symm
    _ = (2686, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 13500 initial 500)
        checkPeriod30030At13500).trans checkPeriod30030Block14000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block14500 :
    checkPeriodFrom 30030 5760 106530 14000 (2686, true) 500 = (2780, true) :=
  by decide +kernel

private theorem checkPeriod30030At14500 : checkPeriod 30030 5760 106530 14500 = (2780, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 14000
        (checkPeriod 30030 5760 106530 14000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 14000 500).symm
    _ = (2780, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 14000 initial 500)
        checkPeriod30030At14000).trans checkPeriod30030Block14500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block15000 :
    checkPeriodFrom 30030 5760 106530 14500 (2780, true) 500 = (2877, true) :=
  by decide +kernel

private theorem checkPeriod30030At15000 : checkPeriod 30030 5760 106530 15000 = (2877, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 14500
        (checkPeriod 30030 5760 106530 14500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 14500 500).symm
    _ = (2877, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 14500 initial 500)
        checkPeriod30030At14500).trans checkPeriod30030Block15000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block15500 :
    checkPeriodFrom 30030 5760 106530 15000 (2877, true) 500 = (2974, true) :=
  by decide +kernel

private theorem checkPeriod30030At15500 : checkPeriod 30030 5760 106530 15500 = (2974, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 15000
        (checkPeriod 30030 5760 106530 15000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 15000 500).symm
    _ = (2974, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 15000 initial 500)
        checkPeriod30030At15000).trans checkPeriod30030Block15500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block16000 :
    checkPeriodFrom 30030 5760 106530 15500 (2974, true) 500 = (3069, true) :=
  by decide +kernel

private theorem checkPeriod30030At16000 : checkPeriod 30030 5760 106530 16000 = (3069, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 15500
        (checkPeriod 30030 5760 106530 15500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 15500 500).symm
    _ = (3069, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 15500 initial 500)
        checkPeriod30030At15500).trans checkPeriod30030Block16000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block16500 :
    checkPeriodFrom 30030 5760 106530 16000 (3069, true) 500 = (3166, true) :=
  by decide +kernel

private theorem checkPeriod30030At16500 : checkPeriod 30030 5760 106530 16500 = (3166, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 16000
        (checkPeriod 30030 5760 106530 16000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 16000 500).symm
    _ = (3166, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 16000 initial 500)
        checkPeriod30030At16000).trans checkPeriod30030Block16500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block17000 :
    checkPeriodFrom 30030 5760 106530 16500 (3166, true) 500 = (3260, true) :=
  by decide +kernel

private theorem checkPeriod30030At17000 : checkPeriod 30030 5760 106530 17000 = (3260, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 16500
        (checkPeriod 30030 5760 106530 16500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 16500 500).symm
    _ = (3260, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 16500 initial 500)
        checkPeriod30030At16500).trans checkPeriod30030Block17000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block17500 :
    checkPeriodFrom 30030 5760 106530 17000 (3260, true) 500 = (3357, true) :=
  by decide +kernel

private theorem checkPeriod30030At17500 : checkPeriod 30030 5760 106530 17500 = (3357, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 17000
        (checkPeriod 30030 5760 106530 17000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 17000 500).symm
    _ = (3357, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 17000 initial 500)
        checkPeriod30030At17000).trans checkPeriod30030Block17500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block18000 :
    checkPeriodFrom 30030 5760 106530 17500 (3357, true) 500 = (3453, true) :=
  by decide +kernel

private theorem checkPeriod30030At18000 : checkPeriod 30030 5760 106530 18000 = (3453, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 17500
        (checkPeriod 30030 5760 106530 17500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 17500 500).symm
    _ = (3453, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 17500 initial 500)
        checkPeriod30030At17500).trans checkPeriod30030Block18000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block18500 :
    checkPeriodFrom 30030 5760 106530 18000 (3453, true) 500 = (3548, true) :=
  by decide +kernel

private theorem checkPeriod30030At18500 : checkPeriod 30030 5760 106530 18500 = (3548, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 18000
        (checkPeriod 30030 5760 106530 18000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 18000 500).symm
    _ = (3548, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 18000 initial 500)
        checkPeriod30030At18000).trans checkPeriod30030Block18500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block19000 :
    checkPeriodFrom 30030 5760 106530 18500 (3548, true) 500 = (3641, true) :=
  by decide +kernel

private theorem checkPeriod30030At19000 : checkPeriod 30030 5760 106530 19000 = (3641, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 18500
        (checkPeriod 30030 5760 106530 18500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 18500 500).symm
    _ = (3641, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 18500 initial 500)
        checkPeriod30030At18500).trans checkPeriod30030Block19000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block19500 :
    checkPeriodFrom 30030 5760 106530 19000 (3641, true) 500 = (3739, true) :=
  by decide +kernel

private theorem checkPeriod30030At19500 : checkPeriod 30030 5760 106530 19500 = (3739, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 19000
        (checkPeriod 30030 5760 106530 19000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 19000 500).symm
    _ = (3739, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 19000 initial 500)
        checkPeriod30030At19000).trans checkPeriod30030Block19500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block20000 :
    checkPeriodFrom 30030 5760 106530 19500 (3739, true) 500 = (3837, true) :=
  by decide +kernel

private theorem checkPeriod30030At20000 : checkPeriod 30030 5760 106530 20000 = (3837, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 19500
        (checkPeriod 30030 5760 106530 19500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 19500 500).symm
    _ = (3837, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 19500 initial 500)
        checkPeriod30030At19500).trans checkPeriod30030Block20000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block20500 :
    checkPeriodFrom 30030 5760 106530 20000 (3837, true) 500 = (3932, true) :=
  by decide +kernel

private theorem checkPeriod30030At20500 : checkPeriod 30030 5760 106530 20500 = (3932, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 20000
        (checkPeriod 30030 5760 106530 20000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 20000 500).symm
    _ = (3932, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 20000 initial 500)
        checkPeriod30030At20000).trans checkPeriod30030Block20500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block21000 :
    checkPeriodFrom 30030 5760 106530 20500 (3932, true) 500 = (4027, true) :=
  by decide +kernel

private theorem checkPeriod30030At21000 : checkPeriod 30030 5760 106530 21000 = (4027, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 20500
        (checkPeriod 30030 5760 106530 20500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 20500 500).symm
    _ = (4027, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 20500 initial 500)
        checkPeriod30030At20500).trans checkPeriod30030Block21000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block21500 :
    checkPeriodFrom 30030 5760 106530 21000 (4027, true) 500 = (4124, true) :=
  by decide +kernel

private theorem checkPeriod30030At21500 : checkPeriod 30030 5760 106530 21500 = (4124, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 21000
        (checkPeriod 30030 5760 106530 21000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 21000 500).symm
    _ = (4124, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 21000 initial 500)
        checkPeriod30030At21000).trans checkPeriod30030Block21500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block22000 :
    checkPeriodFrom 30030 5760 106530 21500 (4124, true) 500 = (4219, true) :=
  by decide +kernel

private theorem checkPeriod30030At22000 : checkPeriod 30030 5760 106530 22000 = (4219, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 21500
        (checkPeriod 30030 5760 106530 21500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 21500 500).symm
    _ = (4219, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 21500 initial 500)
        checkPeriod30030At21500).trans checkPeriod30030Block22000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block22500 :
    checkPeriodFrom 30030 5760 106530 22000 (4219, true) 500 = (4316, true) :=
  by decide +kernel

private theorem checkPeriod30030At22500 : checkPeriod 30030 5760 106530 22500 = (4316, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 22000
        (checkPeriod 30030 5760 106530 22000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 22000 500).symm
    _ = (4316, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 22000 initial 500)
        checkPeriod30030At22000).trans checkPeriod30030Block22500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block23000 :
    checkPeriodFrom 30030 5760 106530 22500 (4316, true) 500 = (4410, true) :=
  by decide +kernel

private theorem checkPeriod30030At23000 : checkPeriod 30030 5760 106530 23000 = (4410, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 22500
        (checkPeriod 30030 5760 106530 22500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 22500 500).symm
    _ = (4410, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 22500 initial 500)
        checkPeriod30030At22500).trans checkPeriod30030Block23000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block23500 :
    checkPeriodFrom 30030 5760 106530 23000 (4410, true) 500 = (4507, true) :=
  by decide +kernel

private theorem checkPeriod30030At23500 : checkPeriod 30030 5760 106530 23500 = (4507, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 23000
        (checkPeriod 30030 5760 106530 23000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 23000 500).symm
    _ = (4507, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 23000 initial 500)
        checkPeriod30030At23000).trans checkPeriod30030Block23500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block24000 :
    checkPeriodFrom 30030 5760 106530 23500 (4507, true) 500 = (4604, true) :=
  by decide +kernel

private theorem checkPeriod30030At24000 : checkPeriod 30030 5760 106530 24000 = (4604, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 23500
        (checkPeriod 30030 5760 106530 23500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 23500 500).symm
    _ = (4604, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 23500 initial 500)
        checkPeriod30030At23500).trans checkPeriod30030Block24000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block24500 :
    checkPeriodFrom 30030 5760 106530 24000 (4604, true) 500 = (4699, true) :=
  by decide +kernel

private theorem checkPeriod30030At24500 : checkPeriod 30030 5760 106530 24500 = (4699, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 24000
        (checkPeriod 30030 5760 106530 24000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 24000 500).symm
    _ = (4699, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 24000 initial 500)
        checkPeriod30030At24000).trans checkPeriod30030Block24500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block25000 :
    checkPeriodFrom 30030 5760 106530 24500 (4699, true) 500 = (4794, true) :=
  by decide +kernel

private theorem checkPeriod30030At25000 : checkPeriod 30030 5760 106530 25000 = (4794, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 24500
        (checkPeriod 30030 5760 106530 24500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 24500 500).symm
    _ = (4794, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 24500 initial 500)
        checkPeriod30030At24500).trans checkPeriod30030Block25000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block25500 :
    checkPeriodFrom 30030 5760 106530 25000 (4794, true) 500 = (4891, true) :=
  by decide +kernel

private theorem checkPeriod30030At25500 : checkPeriod 30030 5760 106530 25500 = (4891, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 25000
        (checkPeriod 30030 5760 106530 25000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 25000 500).symm
    _ = (4891, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 25000 initial 500)
        checkPeriod30030At25000).trans checkPeriod30030Block25500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block26000 :
    checkPeriodFrom 30030 5760 106530 25500 (4891, true) 500 = (4986, true) :=
  by decide +kernel

private theorem checkPeriod30030At26000 : checkPeriod 30030 5760 106530 26000 = (4986, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 25500
        (checkPeriod 30030 5760 106530 25500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 25500 500).symm
    _ = (4986, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 25500 initial 500)
        checkPeriod30030At25500).trans checkPeriod30030Block26000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block26500 :
    checkPeriodFrom 30030 5760 106530 26000 (4986, true) 500 = (5084, true) :=
  by decide +kernel

private theorem checkPeriod30030At26500 : checkPeriod 30030 5760 106530 26500 = (5084, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 26000
        (checkPeriod 30030 5760 106530 26000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 26000 500).symm
    _ = (5084, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 26000 initial 500)
        checkPeriod30030At26000).trans checkPeriod30030Block26500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block27000 :
    checkPeriodFrom 30030 5760 106530 26500 (5084, true) 500 = (5179, true) :=
  by decide +kernel

private theorem checkPeriod30030At27000 : checkPeriod 30030 5760 106530 27000 = (5179, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 26500
        (checkPeriod 30030 5760 106530 26500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 26500 500).symm
    _ = (5179, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 26500 initial 500)
        checkPeriod30030At26500).trans checkPeriod30030Block27000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block27500 :
    checkPeriodFrom 30030 5760 106530 27000 (5179, true) 500 = (5277, true) :=
  by decide +kernel

private theorem checkPeriod30030At27500 : checkPeriod 30030 5760 106530 27500 = (5277, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 27000
        (checkPeriod 30030 5760 106530 27000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 27000 500).symm
    _ = (5277, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 27000 initial 500)
        checkPeriod30030At27000).trans checkPeriod30030Block27500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block28000 :
    checkPeriodFrom 30030 5760 106530 27500 (5277, true) 500 = (5370, true) :=
  by decide +kernel

private theorem checkPeriod30030At28000 : checkPeriod 30030 5760 106530 28000 = (5370, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 27500
        (checkPeriod 30030 5760 106530 27500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 27500 500).symm
    _ = (5370, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 27500 initial 500)
        checkPeriod30030At27500).trans checkPeriod30030Block28000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block28500 :
    checkPeriodFrom 30030 5760 106530 28000 (5370, true) 500 = (5468, true) :=
  by decide +kernel

private theorem checkPeriod30030At28500 : checkPeriod 30030 5760 106530 28500 = (5468, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 28000
        (checkPeriod 30030 5760 106530 28000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 28000 500).symm
    _ = (5468, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 28000 initial 500)
        checkPeriod30030At28000).trans checkPeriod30030Block28500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block29000 :
    checkPeriodFrom 30030 5760 106530 28500 (5468, true) 500 = (5564, true) :=
  by decide +kernel

private theorem checkPeriod30030At29000 : checkPeriod 30030 5760 106530 29000 = (5564, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 28500
        (checkPeriod 30030 5760 106530 28500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 28500 500).symm
    _ = (5564, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 28500 initial 500)
        checkPeriod30030At28500).trans checkPeriod30030Block29000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block29500 :
    checkPeriodFrom 30030 5760 106530 29000 (5564, true) 500 = (5658, true) :=
  by decide +kernel

private theorem checkPeriod30030At29500 : checkPeriod 30030 5760 106530 29500 = (5658, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 29000
        (checkPeriod 30030 5760 106530 29000) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 29000 500).symm
    _ = (5658, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 29000 initial 500)
        checkPeriod30030At29000).trans checkPeriod30030Block29500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block30000 :
    checkPeriodFrom 30030 5760 106530 29500 (5658, true) 500 = (5755, true) :=
  by decide +kernel

private theorem checkPeriod30030At30000 : checkPeriod 30030 5760 106530 30000 = (5755, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 29500
        (checkPeriod 30030 5760 106530 29500) 500 :=
      (checkPeriodFrom_eq 30030 5760 106530 29500 500).symm
    _ = (5755, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 29500 initial 500)
        checkPeriod30030At29500).trans checkPeriod30030Block30000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod30030Block30029 :
    checkPeriodFrom 30030 5760 106530 30000 (5755, true) 29 = (5760, true) :=
  by decide +kernel

private theorem checkPeriod30030At30029 : checkPeriod 30030 5760 106530 30029 = (5760, true) := by
  calc
    _ = checkPeriodFrom 30030 5760 106530 30000
        (checkPeriod 30030 5760 106530 30000) 29 :=
      (checkPeriodFrom_eq 30030 5760 106530 30000 29).symm
    _ = (5760, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 30030 5760 106530 30000 initial 29)
        checkPeriod30030At30000).trans checkPeriod30030Block30029

private theorem check30030 : (checkPeriod 30030 5760 106530 30029).2 = true :=
  congrArg Prod.snd checkPeriod30030At30029

private theorem checkPeriod2310At0 :
    checkPeriod 2310 480 5820 0 = (0, true) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod2310Block500 :
    checkPeriodFrom 2310 480 5820 0 (0, true) 500 = (104, true) :=
  by decide +kernel

private theorem checkPeriod2310At500 : checkPeriod 2310 480 5820 500 = (104, true) := by
  calc
    _ = checkPeriodFrom 2310 480 5820 0
        (checkPeriod 2310 480 5820 0) 500 :=
      (checkPeriodFrom_eq 2310 480 5820 0 500).symm
    _ = (104, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 2310 480 5820 0 initial 500)
        checkPeriod2310At0).trans checkPeriod2310Block500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod2310Block1000 :
    checkPeriodFrom 2310 480 5820 500 (104, true) 500 = (207, true) :=
  by decide +kernel

private theorem checkPeriod2310At1000 : checkPeriod 2310 480 5820 1000 = (207, true) := by
  calc
    _ = checkPeriodFrom 2310 480 5820 500
        (checkPeriod 2310 480 5820 500) 500 :=
      (checkPeriodFrom_eq 2310 480 5820 500 500).symm
    _ = (207, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 2310 480 5820 500 initial 500)
        checkPeriod2310At500).trans checkPeriod2310Block1000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod2310Block1500 :
    checkPeriodFrom 2310 480 5820 1000 (207, true) 500 = (313, true) :=
  by decide +kernel

private theorem checkPeriod2310At1500 : checkPeriod 2310 480 5820 1500 = (313, true) := by
  calc
    _ = checkPeriodFrom 2310 480 5820 1000
        (checkPeriod 2310 480 5820 1000) 500 :=
      (checkPeriodFrom_eq 2310 480 5820 1000 500).symm
    _ = (313, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 2310 480 5820 1000 initial 500)
        checkPeriod2310At1000).trans checkPeriod2310Block1500

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod2310Block2000 :
    checkPeriodFrom 2310 480 5820 1500 (313, true) 500 = (416, true) :=
  by decide +kernel

private theorem checkPeriod2310At2000 : checkPeriod 2310 480 5820 2000 = (416, true) := by
  calc
    _ = checkPeriodFrom 2310 480 5820 1500
        (checkPeriod 2310 480 5820 1500) 500 :=
      (checkPeriodFrom_eq 2310 480 5820 1500 500).symm
    _ = (416, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 2310 480 5820 1500 initial 500)
        checkPeriod2310At1500).trans checkPeriod2310Block2000

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkPeriod2310Block2309 :
    checkPeriodFrom 2310 480 5820 2000 (416, true) 309 = (480, true) :=
  by decide +kernel

private theorem checkPeriod2310At2309 : checkPeriod 2310 480 5820 2309 = (480, true) := by
  calc
    _ = checkPeriodFrom 2310 480 5820 2000
        (checkPeriod 2310 480 5820 2000) 309 :=
      (checkPeriodFrom_eq 2310 480 5820 2000 309).symm
    _ = (480, true) :=
      (congrArg (fun initial ↦ checkPeriodFrom 2310 480 5820 2000 initial 309)
        checkPeriod2310At2000).trans checkPeriod2310Block2309

private theorem check2310 : (checkPeriod 2310 480 5820 2309).2 = true :=
  congrArg Prod.snd checkPeriod2310At2309

private theorem totient2310 : Nat.totient 2310 = 480 := by
  change Nat.totient (2 * 3 * 5 * 7 * 11) = 480
  rw [Nat.totient_mul (show Nat.Coprime (2 * 3 * 5 * 7) 11 by decide),
    Nat.totient_mul (show Nat.Coprime (2 * 3 * 5) 7 by decide),
    Nat.totient_mul (show Nat.Coprime (2 * 3) 5 by decide),
    Nat.totient_mul (show Nat.Coprime 2 3 by decide),
    Nat.totient_prime (show Nat.Prime 2 by decide), Nat.totient_prime (show Nat.Prime 3 by decide),
    Nat.totient_prime (show Nat.Prime 5 by decide), Nat.totient_prime (show Nat.Prime 7 by decide),
    Nat.totient_prime (show Nat.Prime 11 by decide)]

private theorem totient30030 : Nat.totient 30030 = 5760 := by
  change Nat.totient (2310 * 13) = 5760
  rw [Nat.totient_mul (show Nat.Coprime 2310 13 by decide), totient2310,
    Nat.totient_prime (show Nat.Prime 13 by decide)]

private theorem primeFactors2310_le (q : ℕ) (hq : q ∈ Nat.primeFactors 2310) : q ≤ 11 := by
  change q ∈ Nat.primeFactors (2 * 3 * 5 * 7 * 11) at hq
  rw [Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide), (show Nat.Prime 2 by decide).primeFactors,
    (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 5 by decide).primeFactors,
    (show Nat.Prime 7 by decide).primeFactors, (show Nat.Prime 11 by decide).primeFactors] at hq
  simp only [Finset.mem_union, Finset.mem_singleton] at hq
  omega

private theorem primeFactors30030_le (q : ℕ) (hq : q ∈ Nat.primeFactors 30030) : q ≤ 13 := by
  change q ∈ Nat.primeFactors (2310 * 13) at hq
  rw [Nat.primeFactors_mul (by decide) (by decide), (show Nat.Prime 13 by decide).primeFactors] at hq
  rcases Finset.mem_union.1 hq with h | h
  · exact (primeFactors2310_le q h).trans (by decide)
  · exact (Finset.mem_singleton.1 h).le

theorem roughError_30030 (x : ℚ) (hx : 0 ≤ x) :
    |roughError 30030 ((5760 : ℚ) / 30030) x| ≤ (106530 : ℚ) / 30030 := by
  have ht := totient30030
  simpa only [ht, Nat.cast_ofNat] using roughError_checked 30030 5760 106530 (by decide) ht check30030 x hx


end AbundantRecords

namespace AbundantRecords

open Finset in
private theorem weighted_markov {α : Type*} (s : Finset α) (weight : α → ℚ) (threshold : ℚ)
    (hnonneg : ∀ a ∈ s, 0 ≤ weight a) :
    threshold * ((s.filter (fun a ↦ threshold ≤ weight a)).card : ℚ) ≤ ∑ a ∈ s, weight a := by
  calc
    threshold * ((s.filter (fun a ↦ threshold ≤ weight a)).card : ℚ) =
        ∑ _a ∈ s.filter (fun a ↦ threshold ≤ weight a), threshold := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ s.filter (fun a ↦ threshold ≤ weight a), weight a :=
      sum_le_sum (fun _ ha ↦ (mem_filter.1 ha).2)
    _ ≤ ∑ a ∈ s, weight a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ ↦ hnonneg a ha)

open Finset in
private theorem weighted_divisibility_sum {α : Type*} (a : Finset α) (divisor : α → ℕ)
    (coeff : α → ℚ) (s : Finset ℕ) (upper : α → ℚ)
    (hn : ∀ i ∈ a, 0 ≤ coeff i)
    (hb : ∀ i ∈ a, ((s.filter (divisor i ∣ ·)).card : ℚ) ≤ upper i) :
    (∑ n ∈ s, ∑ i ∈ a, if divisor i ∣ n then coeff i else 0) ≤ ∑ i ∈ a, coeff i * upper i := by
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hb i hi) (hn i hi)

private def abundancy (n : ℕ) : ℚ := (↑(∑ d ∈ n.divisors, d) : ℚ) / n

private theorem abundancy_mul {a m : ℕ} (h : a.Coprime m) :
    abundancy (a * m) = abundancy a * abundancy m := by
  simp only [abundancy, h.sum_divisors_mul, Nat.cast_mul, mul_div_mul_comm]

private theorem abundant_iff_abundancy {n : ℕ} (hn : 0 < n) :
    (n < ∑ d ∈ n.properDivisors, d) ↔ 2 < abundancy n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [abundancy, lt_div_iff₀ hnq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  push_cast
  have h : ((n : ℚ) < ↑(∑ d ∈ n.properDivisors, d)) ↔ n < ∑ d ∈ n.properDivisors, d := by
    exact_mod_cast (Iff.rfl : n < ∑ d ∈ n.properDivisors, d ↔ _)
  rw [← h]
  push_cast
  constructor <;> intro ha <;> linarith

private theorem abundancy_le_support_product {n : ℕ} (hn : 0 < n) :
    abundancy n ≤ ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hnum : (↑(∑ d ∈ n.divisors, d) : ℚ) =
      ∏ p ∈ n.primeFactors, ∑ k ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ k := by
    exact_mod_cast Nat.sum_divisors hn.ne'
  have hden : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  unfold abundancy
  rw [hnum, hden, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro p _
    positivity
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpq : (1 : ℚ) < p := by exact_mod_cast hp'.one_lt
    have hpos : (0 : ℚ) < p := by linarith
    have hpow : 0 < (p : ℚ) ^ n.factorization p := pow_pos hpos _
    rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
    linarith

section

open Finset

def prefixSum (y : ℕ) (f : ℕ → ℚ) : ℚ := ∑ m ∈ Icc 1 y, f m

private theorem prefix_multiples (f : ℕ → ℚ) {p : ℕ} (hp : 0 < p) (y : ℕ)
    (hf : ∀ m, f (m * p) = f m) :
    ∑ n ∈ (Icc 1 y).filter (p ∣ ·), f n = prefixSum (y / p) f := by
  unfold prefixSum
  symm
  refine sum_nbij' (· * p) (· / p) ?_ ?_ ?_ ?_ fun m _ ↦ (hf m).symm
  · intro a ha
    simp only [mem_Icc, mem_filter] at ha ⊢
    exact ⟨⟨Nat.mul_pos ha.1 hp, (Nat.le_div_iff_mul_le hp).1 ha.2⟩, dvd_mul_left _ _⟩
  · intro b hb
    simp only [mem_Icc, mem_filter] at hb ⊢
    have heq : b / p * p = b := Nat.div_mul_cancel hb.2
    refine ⟨?_, Nat.div_le_div_right hb.1.2⟩
    by_contra! h
    simp [Nat.lt_one_iff.mp h] at heq
    omega
  · intro a _
    exact Nat.mul_div_cancel _ hp
  · intro b hb
    exact Nat.div_mul_cancel (mem_filter.1 hb).2

private theorem moment_recurrence {p : ℕ} (hp : 0 < p) (y k : ℕ) (z : ℕ → ℚ) (M : ℕ → ℚ)
    (c : ℕ → ℚ) (hc : ∀ i ∈ range (k + 1), 0 ≤ c i)
    (hM : ∀ i ∈ range (k + 1), 0 ≤ M i)
    (hinvariant : ∀ m, z (m * p) = z m)
    (hbound : ∀ n i, i ∈ range (k + 1) → prefixSum n (fun m ↦ z m ^ i) ≤ (n : ℚ) * M i) :
    prefixSum y (fun m ↦ z m ^ k + if p ∣ m then ∑ i ∈ range (k+1), c i * z m ^ i else 0) ≤
      (y : ℚ) * (M k + (∑ i ∈ range (k+1), c i * M i) / p) := by
  have hy : ((y / p : ℕ) : ℚ) ≤ (y : ℚ) / p := by
    apply (le_div_iff₀ (by exact_mod_cast hp : (0 : ℚ) < p)).2
    exact_mod_cast Nat.div_mul_le_self y p
  unfold prefixSum at *
  rw [sum_add_distrib, ← sum_filter, sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ (y : ℚ) * M k + ∑ i ∈ range (k+1), c i * ((y : ℚ) / p * M i) := by
      apply add_le_add (hbound y k (by simp))
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hc i hi)
      rw [prefix_multiples (fun m ↦ z m ^ i) hp y (by simp [hinvariant]), prefixSum]
      exact (hbound (y / p) i hi).trans (mul_le_mul_of_nonneg_right hy (hM i hi))
    _ = _ := by
      simp only [div_eq_mul_inv, mul_add, sum_mul, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring

private def primeWeight (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)

private def excess (primes : Finset ℕ) (n : ℕ) : ℚ :=
  (∏ p ∈ primes, if p ∣ n then 1 + primeWeight p else 1) - 1

private theorem excess_mul {primes : Finset ℕ} {p : ℕ}
    (hc : ∀ q ∈ primes, q.Coprime p) (m : ℕ) :
    excess primes (m * p) = excess primes m := by
  unfold excess
  congr 1
  apply prod_congr rfl
  intro q hq
  have hd : q ∣ m * p ↔ q ∣ m :=
    ⟨(hc q hq).dvd_of_dvd_mul_right, fun hm ↦ dvd_mul_of_dvd_left hm p⟩
  simp only [hd]

private theorem excess_insert {primes : Finset ℕ} {p : ℕ} (hp : p ∉ primes) (m : ℕ) :
    excess (insert p primes) m = if p ∣ m then
      (1 + primeWeight p) * excess primes m + primeWeight p else excess primes m := by
  rw [excess, prod_insert hp]
  by_cases h : p ∣ m
  · simp only [h, if_true, excess]
    ring
  · simp only [h, if_false, excess, one_mul]

private def binomialIncrement (a u : ℚ) (k i : ℕ) : ℚ :=
  if i = k then a ^ k - 1 else a ^ i * u ^ (k - i) * k.choose i

private theorem power_increment (a u x : ℚ) (k : ℕ) :
    (a * x + u) ^ k = x ^ k + ∑ i ∈ range (k + 1), binomialIncrement a u k i * x ^ i := by
  rw [add_pow, sum_range_succ, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    binomialIncrement, if_true, mul_pow]
  have heq : ∑ i ∈ range k, a ^ i * x ^ i * u ^ (k - i) * (k.choose i : ℚ) =
      ∑ i ∈ range k, (if i = k then a ^ k - 1 else a ^ i * u ^ (k - i) * k.choose i) * x ^ i := by
    apply sum_congr rfl
    intro i hi
    rw [if_neg (ne_of_lt (mem_range.1 hi))]
    ring
  rw [heq]
  ring

private theorem excess_moment_step {primes : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ primes) (hc : ∀ q ∈ primes, q.Coprime p) (y k : ℕ) (M : ℕ → ℚ)
    (hM : ∀ i ∈ range (k + 1), 0 ≤ M i)
    (hbound : ∀ n i, i ∈ range (k + 1) →
      prefixSum n (fun m ↦ excess primes m ^ i) ≤ (n : ℚ) * M i) :
    prefixSum y (fun m ↦ excess (insert p primes) m ^ k) ≤
      (y : ℚ) * (M k + (∑ i ∈ range (k+1),
        binomialIncrement (1 + primeWeight p) (primeWeight p) k i * M i) / p) := by
  let u := primeWeight p
  let a := 1 + u
  have hu : 0 ≤ u := by
    unfold u primeWeight
    have hpq : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
    positivity
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hc' (i : ℕ) (_ : i ∈ range (k + 1)) : 0 ≤ binomialIncrement a u k i := by
    unfold binomialIncrement
    split
    · exact sub_nonneg.2 (one_le_pow₀ ha)
    · have hapos : 0 ≤ a := by linarith
      positivity
  have heq (m : ℕ) : excess (insert p primes) m ^ k = excess primes m ^ k +
      if p ∣ m then ∑ i ∈ range (k+1), binomialIncrement a u k i * excess primes m ^ i else 0 := by
    rw [excess_insert hnot]
    by_cases h : p ∣ m
    · simpa only [h, if_true] using power_increment a u (excess primes m) k
    · simp [h]
  simp only [heq]
  exact moment_recurrence hp.pos y k (excess primes) M (binomialIncrement a u k) hc' hM
    (excess_mul hc) hbound

private theorem numerical_moment_recurrence {p : ℕ} (hp : 1 < p) (k : ℕ) (M : ℕ → ℚ) :
    M k + (∑ i ∈ range (k + 1),
      binomialIncrement (1 + primeWeight p) (primeWeight p) k i * M i) / p =
      (((p : ℚ) - 1) ^ (k + 1) + (p : ℚ) ^ k) * M k / (p * ((p : ℚ) - 1) ^ k) +
      (∑ i ∈ range k, (k.choose i : ℚ) * (p : ℚ) ^ i * M i) / (p * ((p : ℚ) - 1) ^ k) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hd0 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have ha : 1 + primeWeight p = (p : ℚ) / ((p : ℚ) - 1) := by
    rw [primeWeight]
    field_simp
    ring
  have hterm (i : ℕ) (hi : i ∈ range k) :
      binomialIncrement (1 + primeWeight p) (primeWeight p) k i * M i =
      ((k.choose i : ℚ) * (p : ℚ) ^ i * M i) / ((p : ℚ) - 1) ^ k := by
    have hik := mem_range.1 hi
    rw [binomialIncrement, if_neg hik.ne, ha, primeWeight, div_pow, div_pow, one_pow]
    have heq : ((p : ℚ) - 1) ^ k = ((p : ℚ) - 1) ^ i * ((p : ℚ) - 1) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik.le]
    rw [heq]
    field_simp
  rw [sum_range_succ, sum_congr rfl hterm]
  rw [binomialIncrement, if_pos rfl, ha, div_pow]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, pow_succ]
  field_simp
  ring

private def crudeMoment : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | 2 => 10
  | 3 => 74
  | 4 => 730
  | _ => 0

private theorem crudeMoment_nonneg (k : ℕ) : 0 ≤ crudeMoment k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => norm_num [crudeMoment]
  | n + 5 => simp [crudeMoment]

private theorem crudeMoment_sum (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    ∑ i ∈ Finset.range k, (k.choose i : ℚ) * crudeMoment i = crudeMoment k / 2 := by
  interval_cases k <;> norm_num [Finset.sum_range_succ, crudeMoment, Nat.choose]

private theorem crudeMoment_step (p k : ℕ) (hp : 1 < p) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    let bound := fun i ↦ crudeMoment i / (p : ℚ) ^ i
    bound k + (∑ i ∈ Finset.range (k+1),
      binomialIncrement (1 + primeWeight p) (primeWeight p) k i * bound i) / p ≤
      crudeMoment k / ((p : ℚ) - 1) ^ k := by
  dsimp only
  rw [numerical_moment_recurrence hp k (fun i ↦ crudeMoment i / (p : ℚ)^i)]
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hp0 : (0 : ℚ) < p := by linarith
  have hd : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have denpos : 0 < (p : ℚ) * ((p : ℚ) - 1) ^ k := by positivity
  have hsum : ∑ i ∈ Finset.range k, (k.choose i : ℚ) * (p : ℚ)^i *
      (crudeMoment i / (p : ℚ)^i) = crudeMoment k / 2 := by
    rw [← crudeMoment_sum k hk hk']
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have hdiag : (((p : ℚ) - 1) ^ (k + 1) + (p : ℚ) ^ k) *
      (crudeMoment k / (p : ℚ) ^ k) =
      (((p : ℚ) - 1) ^ (k + 1) / (p : ℚ) ^ k + 1) * crudeMoment k := by
    field_simp
  have hrhs : crudeMoment k / ((p : ℚ) - 1) ^ k =
      ((p : ℚ) * crudeMoment k) / ((p : ℚ) * ((p : ℚ) - 1) ^ k) := by
    field_simp
  rw [hsum, hdiag, hrhs, ← add_div]
  apply (div_le_div_iff_of_pos_right denpos).2
  have hcoeff : ((p : ℚ) - 1) ^ (k + 1) / (p : ℚ) ^ k + 3 / 2 ≤ p := by
    let t := ((p : ℚ) - 1) / p
    have ht0 : 0 ≤ t := div_nonneg hd.le hp0.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hp0).2 (by linarith)
    have hpw : t ^ k ≤ t := by
      simpa only [pow_one] using pow_le_pow_of_le_one ht0 ht1 hk
    have hnormalize : ((p : ℚ) - 1) ^ (k + 1) / (p : ℚ) ^ k = ((p : ℚ) - 1) * t ^ k := by
      rw [pow_succ', div_pow, mul_div_assoc]
    have hbound := mul_le_mul_of_nonneg_left hpw hd.le
    rw [hnormalize]
    have hinv : (1 : ℚ) / p ≤ 1 / 2 := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hp2
    have heq : ((p : ℚ) - 1) * t + 3 / 2 = p - 1 / 2 + 1 / p := by
      unfold t
      field_simp
      ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoeff (crudeMoment_nonneg k)]

private theorem excess_moment_crude_bound (primes : Finset ℕ) (r y k : ℕ) (hr : 0 < r)
    (hprimes : ∀ p ∈ primes, p.Prime ∧ r < p) (hk : k ≤ 4) :
    prefixSum y (fun m ↦ excess primes m ^ k) ≤ (y : ℚ) * (crudeMoment k / (r : ℚ)^k) := by
  induction primes using Finset.induction_on_min generalizing r y k with
  | empty =>
    cases k with
    | zero => simp [prefixSum, crudeMoment]
    | succ k =>
      have hn := crudeMoment_nonneg (k+1)
      simp only [prefixSum, excess, Finset.prod_empty, sub_self, zero_pow (Nat.succ_ne_zero _),
        Finset.sum_const_zero]
      positivity
  | insert p primes hmin ih =>
    rcases n : k with _ | k'
    · simp [prefixSum, crudeMoment]
    have hp := hprimes p (Finset.mem_insert_self _ _)
    have hp1 : 1 < p := hp.1.one_lt
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.1.pos
    have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
    have hrd : (r : ℚ) ≤ (p : ℚ) - 1 := by
      have hradd : (r : ℚ) + 1 ≤ (p : ℚ) := by exact_mod_cast hp.2
      linarith
    have hnot : p ∉ primes := fun hp' ↦ (lt_irrefl p) (hmin p hp')
    have htail (q : ℕ) (hq : q ∈ primes) : q.Prime ∧ p < q :=
      ⟨(hprimes q (Finset.mem_insert_of_mem hq)).1, hmin q hq⟩
    have hcop (q : ℕ) (hq : q ∈ primes) : q.Coprime p :=
      (Nat.coprime_primes (htail q hq).1 hp.1).2 (hmin q hq).ne'
    have hcoef (i : ℕ) (_ : i ∈ Finset.range (k' + 1 + 1)) :
        0 ≤ crudeMoment i / (p : ℚ)^i := div_nonneg (crudeMoment_nonneg i) (by positivity)
    have hstep := excess_moment_step hp.1 hnot hcop y (k'+1)
      (fun i ↦ crudeMoment i / (p : ℚ)^i) hcoef
      (fun n i hi ↦ ih p n i hp.1.pos htail (by
        have := Finset.mem_range.mp hi
        omega))
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (crudeMoment_step p (k'+1) hp1 (by omega) (by omega)).trans ?_
    exact div_le_div_of_nonneg_left (crudeMoment_nonneg _) (by positivity)
      (pow_le_pow_left₀ hrQ.le hrd _)

end

private theorem excess_eq_support_product {primes : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hprimes : ∀ p ∈ primes, p.Prime) (hs : n.primeFactors ⊆ primes) :
    excess primes n + 1 = ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hset : primes.filter (· ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hn.ne']
    exact ⟨fun h ↦ ⟨hprimes p h.1, h.2⟩, fun h ↦
      ⟨hs ((Nat.mem_primeFactors_of_ne_zero hn.ne').2 h), h.2⟩⟩
  unfold excess
  rw [sub_add_cancel, ← Finset.prod_filter, hset]
  apply Finset.prod_congr rfl
  intro p hp
  have hpq : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  unfold primeWeight
  have hd : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
  field_simp
  ring

private theorem abundancy_pos {n : ℕ} (hn : 0 < n) : 0 < abundancy n := by
  apply div_pos _ (by exact_mod_cast hn)
  exact_mod_cast Finset.sum_pos' (fun d _ ↦ Nat.zero_le d)
    ⟨n, Nat.mem_divisors_self _ hn.ne', hn⟩

private theorem excess_gt_of_abundant {primes : Finset ℕ} {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hc : a.Coprime m) (hprimes : ∀ p ∈ primes, p.Prime) (hs : m.primeFactors ⊆ primes)
    (h : OMA.S_oeis_a342100.IsAbundant (a * m)) :
    (2 - abundancy a) / abundancy a < excess primes m := by
  have hab : 2 < abundancy (a * m) := (abundant_iff_abundancy (Nat.mul_pos ha hm)).1 h
  rw [abundancy_mul hc] at hab
  have hpos := abundancy_pos ha
  have hmass := (abundancy_le_support_product hm).trans_eq (excess_eq_support_product hm hprimes hs).symm
  have hm' := mul_le_mul_of_nonneg_left hmass hpos.le
  rw [div_lt_iff₀ hpos]
  linarith

section

open Finset

/-- Integer coefficients represent upper bounds in units of `1 / momentScale`. -/
private def momentScale : ℕ := 10 ^ 18

private def ceilingQuotient (numerator denominator : ℕ) : ℕ :=
  (numerator + (denominator - 1)) / denominator

private theorem le_ceilingQuotient_mul (n d : ℕ) (hd : 0 < d) :
    n ≤ ceilingQuotient n d * d := by
  have h := Nat.mod_add_div (n + (d - 1)) d
  have hr := Nat.mod_lt (n + (d - 1)) hd
  unfold ceilingQuotient
  rw [Nat.mul_comm]
  omega

private theorem rational_le_ceilingQuotient (n d : ℕ) (hd : 0 < d) :
    (n : ℚ) / d ≤ ceilingQuotient n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast le_ceilingQuotient_mul n d hd

/-- Store each row as data, so accessing a moment does not recompute the preceding rows. -/
private structure MomentRow where
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ

private def MomentRow.coefficient (row : MomentRow) : ℕ → ℕ
  | 0 => momentScale
  | 1 => row.first
  | 2 => row.second
  | 3 => row.third
  | 4 => row.fourth
  | _ => 0

private def MomentRow.bound (row : MomentRow) (k : ℕ) : ℚ :=
  (row.coefficient k : ℚ) / momentScale

private def initialMomentRow (limit : ℕ) : MomentRow :=
  ⟨ceilingQuotient (2 * momentScale) limit,
    ceilingQuotient (10 * momentScale) (limit ^ 2),
    ceilingQuotient (74 * momentScale) (limit ^ 3),
    ceilingQuotient (730 * momentScale) (limit ^ 4)⟩

private theorem initialMomentRow_bound {limit k : ℕ} (hl : 0 < limit) (hk : k ≤ 4) :
    crudeMoment k / (limit : ℚ)^k ≤ (initialMomentRow limit).bound k := by
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have h (c j : ℕ) :
      (c : ℚ) / (limit : ℚ)^j ≤
        (ceilingQuotient (c * momentScale) (limit^j) : ℚ) / momentScale := by
    apply (le_div_iff₀ hscale).2
    have hb := rational_le_ceilingQuotient (c * momentScale) (limit^j) (pow_pos hl _)
    push_cast at hb
    simpa only [div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hb
  interval_cases k
  · simp [MomentRow.bound, MomentRow.coefficient, crudeMoment, momentScale]
  · convert h 2 1 using 1 <;> norm_num [crudeMoment, MomentRow.bound, MomentRow.coefficient, initialMomentRow]
  · exact h 10 2
  · exact h 74 3
  · exact h 730 4

private def momentNumerator (p k : ℕ) (row : MomentRow) : ℕ :=
  ((p - 1)^(k+1) + p^k) * row.coefficient k +
    (((List.range k).map fun i ↦ k.choose i * p^i * row.coefficient i).sum)

private def roundedMoment (p k : ℕ) (row : MomentRow) : ℕ :=
  ceilingQuotient (momentNumerator p k row) (p * (p-1)^k)

private def updateMomentRow (p : ℕ) (row : MomentRow) : MomentRow :=
  ⟨roundedMoment p 1 row, roundedMoment p 2 row,
    roundedMoment p 3 row, roundedMoment p 4 row⟩

private theorem updateMomentRow_coefficient {p k : ℕ} (row : MomentRow)
    (hk : 0 < k) (hk' : k ≤ 4) :
    (updateMomentRow p row).coefficient k = roundedMoment p k row := by
  interval_cases k <;> rfl

private theorem momentNumerator_eq (p k : ℕ) (row : MomentRow) :
    momentNumerator p k row =
      ((p - 1)^(k+1) + p^k) * row.coefficient k +
        ∑ i ∈ range k, k.choose i * p^i * row.coefficient i := by
  have h (f : ℕ → ℕ) : ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [momentNumerator, h]

private theorem updateMomentRow_bound {p k : ℕ} (row : MomentRow)
    (hp : 1 < p) (hk : 0 < k) (hk' : k ≤ 4) :
    row.bound k + (∑ i ∈ range (k + 1),
      binomialIncrement (1 + primeWeight p) (primeWeight p) k i * row.bound i) / p ≤
      (updateMomentRow p row).bound k := by
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have hp0 : 0 < p := by omega
  have hpd : 0 < p - 1 := by omega
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  have hden : 0 < p * (p - 1)^k := Nat.mul_pos hp0 (pow_pos hpd _)
  have hnum := rational_le_ceilingQuotient (momentNumerator p k row) (p * (p-1)^k) hden
  have hsum : (∑ i ∈ range k, (k.choose i : ℚ) * (p : ℚ)^i * row.bound i) =
      (∑ i ∈ range k, (k.choose i : ℚ) * (p : ℚ)^i * (row.coefficient i : ℚ)) /
        momentScale := by
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    unfold MomentRow.bound
    ring
  rw [numerical_moment_recurrence hp, hsum, MomentRow.bound, MomentRow.bound,
    updateMomentRow_coefficient row hk hk']
  apply (le_div_iff₀ hscale).2
  rw [momentNumerator_eq] at hnum
  push_cast at hnum
  rw [hcast] at hnum
  unfold roundedMoment
  have heq :
      ((((p : ℚ) - 1)^(k+1) + (p : ℚ)^k) * (row.coefficient k / (momentScale : ℚ)) /
        ((p : ℚ) * ((p : ℚ) - 1)^k) +
      ((∑ i ∈ range k, (k.choose i : ℚ) * (p : ℚ)^i * (row.coefficient i : ℚ)) /
        momentScale) / ((p : ℚ) * ((p : ℚ) - 1)^k)) * momentScale =
      ((((p : ℚ) - 1)^(k+1) + (p : ℚ)^k) * (row.coefficient k : ℚ) +
        ∑ i ∈ range k, (k.choose i : ℚ) * (p : ℚ)^i * (row.coefficient i : ℚ)) /
        ((p : ℚ) * ((p : ℚ) - 1)^k) := by
    field_simp
  rw [heq]
  exact hnum

end

section

open Finset

/-- Prime factors up to a finite cutoff may be considered even if they do not divide the input. -/
private def primeWindow (lo hi : ℕ) : Finset ℕ := (Icc lo hi).filter Nat.Prime

private theorem mem_primeWindow {lo hi p : ℕ} : p ∈ primeWindow lo hi ↔
    lo ≤ p ∧ p ≤ hi ∧ p.Prime := by
  simp [primeWindow, and_assoc]

private theorem primeWindow_step (lo hi : ℕ) (hlo : lo ≤ hi) :
    primeWindow lo hi = if lo.Prime then insert lo (primeWindow (lo+1) hi)
      else primeWindow (lo+1) hi := by
  split <;> rename_i hp
  · ext n
    simp only [mem_insert, mem_primeWindow]
    constructor
    · rintro ⟨hl, hh, hn⟩
      by_cases he : n = lo
      · exact Or.inl he
      · exact Or.inr ⟨by omega, hh, hn⟩
    · rintro (rfl | ⟨hl, hh, hn⟩)
      · exact ⟨le_rfl, hlo, hp⟩
      · exact ⟨by omega, hh, hn⟩
  · ext n
    simp only [mem_primeWindow]
    constructor
    · rintro ⟨hl, hh, hn⟩
      have hn' : n ≠ lo := fun he ↦ hp (he ▸ hn)
      exact ⟨by omega, hh, hn⟩
    · rintro ⟨hl, hh, hn⟩
      exact ⟨by omega, hh, hn⟩

private def momentRowAt (limit : ℕ) : ℕ → MomentRow
  | 0 => initialMomentRow limit
  | i + 1 =>
    let p := limit - i
    let row := momentRowAt limit i
    if p.Prime then updateMomentRow p row else row

private theorem momentRowAt_valid {limit n top : ℕ} (hlim : 0 < limit) (hn : n ≤ limit)
    (htop : limit ≤ top) (y k : ℕ) (hk : k ≤ 4) :
    prefixSum y (fun m ↦ excess (primeWindow (limit+1-n) top) m ^ k) ≤
      (y : ℚ) * (momentRowAt limit n).bound k := by
  induction n generalizing y k with
  | zero =>
    have hprime (p : ℕ) (hp : p ∈ primeWindow (limit+1) top) : p.Prime ∧ limit < p := by
      obtain ⟨hl, _, hpr⟩ := mem_primeWindow.mp hp
      exact ⟨hpr, by omega⟩
    simpa only [Nat.sub_zero, momentRowAt] using
      (excess_moment_crude_bound (primeWindow (limit+1) top) limit y k hlim hprime hk).trans
        (mul_le_mul_of_nonneg_left (initialMomentRow_bound hlim hk) (by positivity))
  | succ n ih =>
    let p := limit-n
    have hlower : limit+1-(n+1) = p := by dsimp [p]; omega
    have hnext : limit+1-n = p+1 := by dsimp [p]; omega
    rw [hlower, momentRowAt]
    change prefixSum y (fun m ↦ excess (primeWindow p top) m ^ k) ≤
      (y : ℚ) * (if p.Prime then updateMomentRow p (momentRowAt limit n)
        else momentRowAt limit n).bound k
    rw [primeWindow_step p top (by dsimp [p]; omega)]
    by_cases hp : p.Prime
    · simp only [hp, if_true]
      by_cases hk0 : k = 0
      · subst k
        simp [prefixSum, MomentRow.bound, MomentRow.coefficient, momentScale]
      have hnot : p ∉ primeWindow (p+1) top := by simp [mem_primeWindow]
      have hcop (q : ℕ) (hq : q ∈ primeWindow (p+1) top) : q.Coprime p := by
        obtain ⟨hl, _, hq'⟩ := mem_primeWindow.mp hq
        exact (Nat.coprime_primes hq' hp).2 (by omega)
      apply (excess_moment_step hp hnot hcop y k (momentRowAt limit n).bound
        (fun i _ ↦ by unfold MomentRow.bound; positivity) ?_).trans
      · exact mul_le_mul_of_nonneg_left (updateMomentRow_bound _ hp.one_lt (by omega) hk)
          (by positivity)
      · intro z i hi
        rw [← hnext]
        exact ih (by omega) z i (by have := mem_range.mp hi; omega)
    · simpa only [hp, if_false, ← hnext] using ih (by omega) y k hk

end

section

open Finset

/-- The positive cofactors still allowed after all primes below `lo` have been treated. -/
private def roughAtLeast (lo m : ℕ) : Prop := ∀ p ∈ m.primeFactors, lo ≤ p

private instance (lo : ℕ) : DecidablePred (roughAtLeast lo) := fun _ ↦ by
  unfold roughAtLeast
  infer_instance

private def exactCofactors (a lo y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun m ↦ roughAtLeast lo m ∧ a.Coprime m ∧ abundant (a*m))

private theorem excess_nonneg {primes : Finset ℕ} (hpr : ∀ p ∈ primes, p.Prime) (m : ℕ) :
    0 ≤ excess primes m := by
  unfold excess
  apply sub_nonneg.mpr
  exact Finset.one_le_prod (fun p hp ↦ by
    have hpp : (1 : ℚ) < p := by exact_mod_cast (hpr p hp).one_lt
    have hn : 0 ≤ primeWeight p := by unfold primeWeight; positivity
    split <;> linarith)

private theorem moment_card_bound (primes s : Finset ℕ) (y k : ℕ) (delta mBound : ℚ)
    (hs : s ⊆ Icc 1 y) (hpr : ∀ p ∈ primes, p.Prime) (hd : 0 < delta)
    (he : ∀ m ∈ s, delta ≤ excess primes m)
    (hsum : prefixSum y (fun m ↦ excess primes m ^ k) ≤ (y : ℚ) * mBound) :
    (s.card : ℚ) ≤ (y : ℚ) * (mBound / delta ^ k) := by
  have hnonneg (m : ℕ) : 0 ≤ excess primes m ^ k := pow_nonneg (excess_nonneg hpr _) _
  have halmost : delta ^ k * (s.card : ℚ) ≤ ∑ m ∈ s, excess primes m ^ k := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun m hm ↦ pow_le_pow_left₀ hd.le (he m hm) _)
  have htotal : (∑ m ∈ s, excess primes m ^ k) ≤ prefixSum y (fun m ↦ excess primes m ^ k) :=
    sum_le_sum_of_subset_of_nonneg hs (fun m _ _ ↦ hnonneg m)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hd _)).2
  rw [mul_comm (s.card : ℚ)]
  exact halmost.trans (htotal.trans hsum)

private theorem exactCofactors_markov (a lo y limit k : ℕ) (ha : 0 < a) (hlim : 0 < limit)
    (hlo : 1 ≤ lo) (hlo' : lo ≤ limit+1) (hk : k ≤ 4) (hdef : abundancy a < 2) :
    let delta := (2 - abundancy a) / abundancy a
    let row := momentRowAt limit (limit+1-lo)
    ((exactCofactors a lo y).card : ℚ) ≤ (y : ℚ) * (row.bound k / delta ^ k) := by
  dsimp only
  let top := max limit y
  have hpr (p : ℕ) (hp : p ∈ primeWindow lo top) : p.Prime := (mem_primeWindow.1 hp).2.2
  apply moment_card_bound (primeWindow lo top) (exactCofactors a lo y) y k
    ((2 - abundancy a) / abundancy a) _ (filter_subset _ _) hpr
    (div_pos (sub_pos.mpr hdef) (abundancy_pos ha))
  · intro m hm
    obtain ⟨hm₀, hrough, hco, hab⟩ := mem_filter.1 hm
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.1 hm₀
    apply le_of_lt (excess_gt_of_abundant ha hm₁ hco hpr ?_ hab)
    intro p hp
    have hp' := (Nat.mem_primeFactors_of_ne_zero (show m ≠ 0 by omega)).1 hp
    exact mem_primeWindow.2 ⟨hrough p hp, (Nat.le_of_dvd hm₁ hp'.2).trans
      (hm₂.trans (le_max_right _ _)), hp'.1⟩
  · have hs : limit+1-lo ≤ limit := by omega
    have hw : limit+1-(limit+1-lo) = lo := by omega
    simpa only [hw] using momentRowAt_valid hlim hs (le_max_left limit y) y k hk

/-- The abundant multiples of `a`, represented by their cofactors up to `y`. -/
private def abundantSlice (a lo y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun m ↦ roughAtLeast lo m ∧ abundant (a*m))

private theorem root_count (y : ℕ) : (abundantSlice 1 2 y).card = count y := by
  have heq : abundantSlice 1 2 y = (Icc 1 y).filter abundant := by
    ext n
    simp only [abundantSlice, mem_filter, one_mul]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦
      ⟨h.1, fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le, h.2⟩⟩
  exact congrArg Finset.card heq

private theorem roughAtLeast_of_not_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    roughAtLeast p n ∧ ¬ p ∣ n ↔ roughAtLeast (p+1) n := by
  constructor
  · rintro ⟨h, hd⟩ q hq
    have hl := h q hq
    have hne : q ≠ p := fun he ↦ hd (he ▸ Nat.dvd_of_mem_primeFactors hq)
    omega
  · intro h
    refine ⟨fun q hq ↦ (Nat.le_succ p).trans (h q hq), ?_⟩
    intro hd
    have hh : p ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn.ne').2 ⟨hp, hd⟩
    have hl := h p hh
    omega

private theorem roughAtLeast_mul_prime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    roughAtLeast p (n*p) ↔ roughAtLeast p n := by
  unfold roughAtLeast
  rw [Nat.primeFactors_mul hn.ne' hp.ne_zero, hp.primeFactors]
  constructor
  · intro h q hq
    exact h q (mem_union.2 (Or.inl hq))
  · intro h q hq
    rcases mem_union.1 hq with hleft | hright
    · exact h q hleft
    · exact (mem_singleton.1 hright).symm.le

private theorem abundantSlice_multiples {p : ℕ} (hp : p.Prime) (a y : ℕ) :
    ((abundantSlice a p y).filter (p ∣ ·)).card = (abundantSlice (a*p) p (y/p)).card := by
  symm
  refine Finset.card_bij' (fun m _ ↦ m*p) (fun n _ ↦ n/p) ?_ ?_ ?_ ?_
  · intro m hm
    rcases mem_filter.1 hm with ⟨hm₀, hrough, hab⟩
    rcases mem_Icc.1 hm₀ with ⟨hm₁, hm₂⟩
    have hm' : 0 < m := hm₁
    have hmp : (a*p)*m = a*(m*p) := by ac_rfl
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hm' hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).1 hm₂⟩, (roughAtLeast_mul_prime hp hm').2 hrough,
      hmp ▸ hab⟩, dvd_mul_left _ _⟩
  · intro n hn
    rcases mem_filter.1 hn with ⟨hn₀, hd⟩
    rcases mem_filter.1 hn₀ with ⟨hn₁, hrough, hab⟩
    rcases mem_Icc.1 hn₁ with ⟨hn₂, hn₃⟩
    have hm : 0 < n/p := Nat.div_pos_iff.mpr ⟨hp.pos, Nat.le_of_dvd hn₂ hd⟩
    have heq := Nat.div_mul_cancel hd
    have hn' : roughAtLeast p ((n/p)*p) := by rwa [heq]
    apply mem_filter.2
    refine ⟨mem_Icc.2 ⟨hm, Nat.div_le_div_right hn₃⟩,
      (roughAtLeast_mul_prime hp hm).1 hn', ?_⟩
    rwa [mul_assoc, mul_comm p (n/p), heq]
  · intro m _
    exact Nat.mul_div_cancel _ hp.pos
  · intro n hn
    exact Nat.div_mul_cancel (mem_filter.1 hn).2

/-- Split by whether the current prime divides the cofactor. The divisible part can be split again. -/
private theorem abundantSlice_split {p : ℕ} (hp : p.Prime) (a y : ℕ) :
    (abundantSlice a p y).card =
      (abundantSlice a (p+1) y).card + (abundantSlice (a*p) p (y/p)).card := by
  have hz : (abundantSlice a p y).filter (fun m ↦ ¬ p ∣ m) = abundantSlice a (p+1) y := by
    ext n
    simp only [abundantSlice, mem_filter]
    constructor
    · rintro ⟨⟨h, hrough, ha⟩, hd⟩
      exact ⟨h, (roughAtLeast_of_not_dvd hp (mem_Icc.1 h).1).1 ⟨hrough, hd⟩, ha⟩
    · rintro ⟨h, hrough, ha⟩
      have h' := (roughAtLeast_of_not_dvd hp (mem_Icc.1 h).1).2 hrough
      exact ⟨⟨h, h'.1, ha⟩, h'.2⟩
  have heq := Finset.card_filter_add_card_filter_not (s := abundantSlice a p y) (p ∣ ·)
  rw [abundantSlice_multiples hp, hz, add_comm] at heq
  exact heq.symm

private theorem abundanceSlice_eq_exactCofactors {a lo y : ℕ}
    (hcop : ∀ m ∈ abundantSlice a lo y, a.Coprime m) :
    abundantSlice a lo y = exactCofactors a lo y := by
  apply Finset.Subset.antisymm
  · intro n hn
    have hc := hcop n hn
    rcases mem_filter.1 hn with ⟨hs, hr, ha⟩
    exact mem_filter.2 ⟨hs, hr, hc, ha⟩
  · intro n hn
    rcases mem_filter.1 hn with ⟨hs, hr, _, ha⟩
    exact mem_filter.2 ⟨hs, hr, ha⟩

/-- The primes already incorporated into the fixed factor of a class. -/
private def smoothBelow (lo n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p < lo

private theorem smooth_rough_coprime {a m lo : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hs : smoothBelow lo a) (hr : roughAtLeast lo m) : a.Coprime m := by
  apply (Nat.disjoint_primeFactors ha.ne' hm.ne').1
  rw [Finset.disjoint_left]
  intro p hpa hpm
  exact (not_lt_of_ge (hr p hpm)) (hs p hpa)

private theorem abundanceSlice_eq_exact_of_smooth {a lo y : ℕ} (ha : 0 < a)
    (hs : smoothBelow lo a) : abundantSlice a lo y = exactCofactors a lo y := by
  apply abundanceSlice_eq_exactCofactors
  intro m hm
  obtain ⟨hb, hr, _⟩ := mem_filter.1 hm
  exact smooth_rough_coprime ha (mem_Icc.1 hb).1 hs hr

private theorem roughAtLeast_of_dvd {m n lo : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : m ∣ n) (hr : roughAtLeast lo n) : roughAtLeast lo m := by
  intro p hp
  obtain ⟨hp', hpm⟩ := (Nat.mem_primeFactors_of_ne_zero hm.ne').1 hp
  exact hr p ((Nat.mem_primeFactors_of_ne_zero hn.ne').2 ⟨hp', hpm.trans hd⟩)

private theorem abundancy_prime_pow_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p^e) ≤ (p : ℚ) / ((p : ℚ)-1) := by
  by_cases he : e = 0
  · subst e
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have h : (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ)-1) := (le_div_iff₀ (sub_pos.mpr hp')).2 (by linarith)
    simpa [abundancy] using h
  · have h := abundancy_le_support_product (pow_pos hp.pos e)
    simpa only [Nat.primeFactors_prime_pow he hp, prod_singleton] using h

private theorem excess_mul_prime_pow {primes : Finset ℕ} {p : ℕ}
    (hcop : ∀ q ∈ primes, q.Coprime p) (e m : ℕ) :
    excess primes (p^e*m) = excess primes m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    have heq : p^e * p * m = (p^e*m)*p := by ac_rfl
    rw [heq, excess_mul hcop, ih]

private def saturatedAbundancy (a p : ℕ) : ℚ := abundancy a * ((p : ℚ) / ((p : ℚ)-1))

private theorem saturatedAbundancy_pos {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    0 < saturatedAbundancy a p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  unfold saturatedAbundancy
  exact mul_pos (abundancy_pos ha) (div_pos (by linarith) (sub_pos.mpr hpq))

private theorem saturated_excess_gt_of_abundant {a p m top e : ℕ} (ha : 0 < a)
    (hp : p.Prime) (hm : 0 < m) (hmt : m ≤ top) (hs : smoothBelow p a)
    (hr : roughAtLeast p m) (hab : abundant ((a*p^e)*m)) :
    (2 - saturatedAbundancy a p) / saturatedAbundancy a p <
      excess (primeWindow (p+1) top) m := by
  obtain ⟨j, f, hd, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hfn : f ≠ 0 := by intro hf; simp [hf] at heq; exact hm.ne' heq
  have hf : 0 < f := Nat.pos_of_ne_zero hfn
  have hfm : f ∣ m := by rw [heq]; exact dvd_mul_left _ _
  have hft := (Nat.le_of_dvd hm hfm).trans hmt
  have hfr := (roughAtLeast_of_not_dvd hp hf).1 ⟨roughAtLeast_of_dvd hf hm hfm hr, hd⟩
  have hpa : a.Coprime p := smooth_rough_coprime ha hp.pos hs (by simp [roughAtLeast, hp.primeFactors])
  have hfa : a.Coprime f := smooth_rough_coprime ha hf hs
    (fun q hq ↦ (Nat.le_succ p).trans (hfr q hq))
  have hpf : p.Coprime f := by
    by_contra hn
    exact hd (hp.dvd_iff_not_coprime.2 hn)
  have h1 : a.Coprime (p^(e+j)*f) := (hpa.pow_right _).mul_right hfa
  have h2 : (p^(e+j)).Coprime f := hpf.pow_left _
  have hab' : 2 < abundancy ((a*p^e)*m) :=
    (abundant_iff_abundancy (Nat.mul_pos (Nat.mul_pos ha (pow_pos hp.pos _)) hm)).1 hab
  have hfactor : (a*p^e)*m = a*(p^(e+j)*f) := by rw [heq, pow_add]; ac_rfl
  rw [hfactor, abundancy_mul h1, abundancy_mul h2, ← mul_assoc] at hab'
  have hle : abundancy a * abundancy (p^(e+j)) ≤ saturatedAbundancy a p :=
    mul_le_mul_of_nonneg_left (abundancy_prime_pow_le hp _) (abundancy_pos ha).le
  have hbound := mul_le_mul_of_nonneg_right hle (abundancy_pos hf).le
  have hspos := saturatedAbundancy_pos ha hp
  have hlt : 2 < saturatedAbundancy a p * abundancy f := hab'.trans_le hbound
  let primes := primeWindow (p+1) top
  have hpr (q : ℕ) (hq : q ∈ primes) : q.Prime := (mem_primeWindow.1 hq).2.2
  have hsub : f.primeFactors ⊆ primes := by
    intro q hq
    have hq' := (Nat.mem_primeFactors_of_ne_zero hfn).1 hq
    exact mem_primeWindow.2 ⟨hfr q hq, (Nat.le_of_dvd hf hq'.2).trans hft, hq'.1⟩
  have hcop (q : ℕ) (hq : q ∈ primes) : q.Coprime p := by
    refine (Nat.coprime_primes (hpr q hq) hp).2 ?_
    have hq' := (mem_primeWindow.1 hq).1
    omega
  have hmass := (abundancy_le_support_product hf).trans_eq
    (excess_eq_support_product hf hpr hsub).symm
  have hm' := mul_le_mul_of_nonneg_left hmass hspos.le
  have hex : excess primes m = excess primes f := by rw [heq, excess_mul_prime_pow hcop]
  rw [div_lt_iff₀ hspos]
  change 2 - saturatedAbundancy a p < excess primes m * saturatedAbundancy a p
  rw [hex, mul_comm]
  linarith

end

section

open Finset

/-- The abundant integers up to `x` whose cofactor after `a` has no prime below `lo`. -/
private def classCount (a lo x : ℕ) : ℕ := (abundantSlice a lo (x/a)).card

private theorem classCount_split {p : ℕ} (hp : p.Prime) (a x : ℕ) :
    classCount a p x = classCount a (p+1) x + classCount (a*p) p x := by
  unfold classCount
  rw [abundantSlice_split hp, Nat.div_div_eq_div_mul]

private theorem smoothBelow_mul_pow {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hs : smoothBelow p a) (e : ℕ) : smoothBelow (p+1) (a*p^e) := by
  intro q hq
  rw [Nat.primeFactors_mul ha.ne' (pow_ne_zero _ hp.ne_zero)] at hq
  rcases mem_union.1 hq with hleft | hright
  · have hl := hs q hleft
    omega
  · by_cases he : e = 0
    · simp [he] at hright
    · rw [Nat.primeFactors_prime_pow he hp, mem_singleton] at hright
      omega

private theorem divisorSum_mul_prime_pow {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hs : smoothBelow p a) (e : ℕ) :
    divisorSum (a*p^e) = divisorSum a * geometric p (e+1) := by
  have hpa : a.Coprime p := smooth_rough_coprime ha hp.pos hs (by simp [roughAtLeast, hp.primeFactors])
  rw [divisorSum_eq _ (Nat.mul_pos ha (pow_pos hp.pos _)), divisorSum_eq _ ha,
    (hpa.pow_right e).sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply (p^e),
    ArithmeticFunction.sigma_one_apply_prime_pow hp, ← geometric_eq_sum]

private theorem classCount_skip {p q : ℕ} (hpq : p < q)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) (a x : ℕ) :
    classCount a (p+1) x = classCount a q x := by
  have hr (m : ℕ) : roughAtLeast (p+1) m ↔ roughAtLeast q m := by
    constructor
    · intro hm r hrf
      by_contra! hlt
      exact hgap r (hm r hrf) hlt (Nat.prime_of_mem_primeFactors hrf)
    · intro hm r hrf
      exact hpq.trans_le (hm r hrf)
  unfold classCount abundantSlice
  congr 1
  ext m
  simp only [mem_filter, hr]

/-- Split by successive powers of a prime, with one certified remainder bound. -/
private def primePowerBound (rich child remainder : ℕ → ℕ) (a p sigma smoothLimit : ℕ) :
    ℕ → ℕ → ℕ
  | 0, e => remainder e
  | fuel + 1, e =>
    let d := a*p^e
    if 2*d ≤ sigma * geometric p (e+1) then rich d
    else
      let next := child e
      if smoothLimit < d*p then next + remainder (e+1)
      else next + primePowerBound rich child remainder a p sigma smoothLimit fuel (e+1)

private theorem primePowerBound_valid (rich child remainder : ℕ → ℕ)
    (a p sigma smoothLimit x : ℕ) (hp : p.Prime)
    (hrich : ∀ d : ℕ, momentScale * classCount d p x ≤ x * rich d)
    (hchild : ∀ e : ℕ, momentScale * classCount (a*p^e) (p+1) x ≤ x * child e)
    (htail : ∀ e : ℕ, momentScale * classCount (a*p^e) p x ≤ x * remainder e)
    (fuel e : ℕ) :
    momentScale * classCount (a*p^e) p x ≤
      x * primePowerBound rich child remainder a p sigma smoothLimit fuel e := by
  induction fuel generalizing e with
  | zero => exact htail e
  | succ fuel ih =>
    rw [primePowerBound]
    split
    · exact hrich (a*p^e)
    · have hsplit : classCount (a*p^e) p x =
          classCount (a*p^e) (p+1) x + classCount (a*p^(e+1)) p x := by
        rw [classCount_split hp, pow_succ, Nat.mul_assoc]
      rw [hsplit, Nat.mul_add]
      split <;> rw [Nat.mul_add]
      · exact Nat.add_le_add (hchild e) (htail (e+1))
      · exact Nat.add_le_add (hchild e) (ih (e+1))

private inductive PrimeChain : ℕ → List ℕ → Prop where
  | endAt (p : ℕ) : PrimeChain p []
  | next {p q : ℕ} {rest : List ℕ} (hp : p.Prime) (hpq : p < q)
      (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) (tail : PrimeChain q rest) :
      PrimeChain p (q::rest)

private structure ClassBounds where
  rich : ℕ → ℕ → ℕ
  deficient : ℕ → ℕ → ℕ → ℕ
  remainder : ℕ → ℕ → ℕ → ℕ → ℕ
  stop : ℕ → ℕ → ℕ → Bool
  smoothLimit : ℕ
  exponentFuel : ℕ

private def coverClasses (params : ClassBounds) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], p, a, sigma => params.deficient a p sigma
  | q::rest, p, a, sigma =>
    if 2*a ≤ sigma then params.rich a p
    else if params.stop a p sigma then params.deficient a p sigma
    else primePowerBound (fun d ↦ params.rich d p)
      (fun e ↦ coverClasses params rest q (a*p^e) (sigma*geometric p (e+1)))
      (params.remainder a p sigma) a p sigma params.smoothLimit params.exponentFuel 0

private theorem coverClasses_valid (params : ClassBounds) (x : ℕ)
    (hrich : ∀ a p : ℕ, momentScale * classCount a p x ≤ x * params.rich a p)
    (hexact : ∀ a p sigma : ℕ, 0 < a → smoothBelow p a → divisorSum a = sigma →
      momentScale * classCount a p x ≤ x * params.deficient a p sigma)
    (htail : ∀ a p sigma e : ℕ, 0 < a → p.Prime → smoothBelow p a → divisorSum a = sigma →
      momentScale * classCount (a*p^e) p x ≤ x * params.remainder a p sigma e)
    {p : ℕ} {rest : List ℕ} (hchain : PrimeChain p rest) (a sigma : ℕ) (ha : 0 < a)
    (hsm : smoothBelow p a) (hsig : divisorSum a = sigma) :
    momentScale * classCount a p x ≤ x * coverClasses params rest p a sigma := by
  induction hchain generalizing a sigma with
  | endAt p => exact hexact a p sigma ha hsm hsig
  | @next p q rest hp hpq hgap hrest ih =>
    rw [coverClasses]
    split
    · exact hrich _ _
    split
    · exact hexact _ _ _ ha hsm hsig
    · have hc (e : ℕ) : momentScale * classCount (a*p^e) (p+1) x ≤
          x * coverClasses params rest q (a*p^e) (sigma * geometric p (e+1)) := by
        have hs (r : ℕ) (hr : r ∈ (a*p^e).primeFactors) :=
          (smoothBelow_mul_pow ha hp hsm e r hr).trans_le hpq
        rw [classCount_skip hpq hgap]
        exact ih (a*p^e) (sigma * geometric p (e+1)) (Nat.mul_pos ha (pow_pos hp.pos _)) hs
          ((divisorSum_mul_prime_pow ha hp hsm e).trans (by rw [hsig]))
      simpa only [pow_zero, mul_one] using primePowerBound_valid (fun d ↦ params.rich d p)
        (fun e ↦ coverClasses params rest q (a*p^e) (sigma * geometric p (e+1)))
        (params.remainder a p sigma) a p sigma params.smoothLimit x hp (fun d ↦ hrich d p) hc
        (fun e ↦ htail a p sigma e ha hp hsm hsig) params.exponentFuel 0

end

section

open Finset

/-- The probability bound from one moment, rounded upward in units of `1 / momentScale`. -/
private def momentRisk (row : MomentRow) (k deficit sigma : ℕ) : ℕ :=
  ceilingQuotient (row.coefficient k * sigma^k) (deficit^k)

private def cofactorRisk (row : MomentRow) (deficit sigma : ℕ) : ℕ :=
  min momentScale (min (momentRisk row 1 deficit sigma) (min (momentRisk row 2 deficit sigma)
    (min (momentRisk row 3 deficit sigma) (momentRisk row 4 deficit sigma))))

private theorem momentRisk_bound (row : MomentRow) {k deficit sigma : ℕ}
    (hd : 0 < deficit) (hs : 0 < sigma) :
    row.bound k / ((deficit : ℚ)/sigma)^k ≤ (momentRisk row k deficit sigma : ℚ) / momentScale := by
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have hdq : (0 : ℚ) < deficit := by exact_mod_cast hd
  have hsq : (0 : ℚ) < sigma := by exact_mod_cast hs
  have h := rational_le_ceilingQuotient (row.coefficient k * sigma^k) (deficit^k) (pow_pos hd _)
  push_cast at h
  rw [← div_le_div_iff_of_pos_right hscale] at h
  have heq : row.bound k / ((deficit : ℚ)/sigma)^k =
      (row.coefficient k : ℚ) * (sigma : ℚ)^k / (deficit : ℚ)^k / momentScale := by
    unfold MomentRow.bound
    rw [div_pow]
    field_simp
  rw [heq]
  exact h

private theorem card_le_cofactorRisk (s : Finset ℕ) (y : ℕ) (row : MomentRow) {deficit sigma : ℕ}
    (hs : s ⊆ Icc 1 y) (hd : 0 < deficit) (hσ : 0 < sigma)
    (hbound : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (s.card : ℚ) ≤ (y : ℚ) * (row.bound k / ((deficit : ℚ)/sigma)^k)) :
    (s.card : ℚ) ≤ (y : ℚ) * ((cofactorRisk row deficit sigma : ℚ) / momentScale) := by
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have hmono (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) := (hbound k hk hk').trans
    (mul_le_mul_of_nonneg_left (momentRisk_bound row hd hσ) (by positivity : 0 ≤ (y : ℚ)))
  have htriv : (s.card : ℚ) ≤ y := by exact_mod_cast (show s.card ≤ y by
    simpa using card_le_card hs)
  have htriv' : (s.card : ℚ) ≤ (y : ℚ) * ((momentScale : ℚ) / momentScale) := by
    rwa [div_self hscale.ne', mul_one]
  have hy : (0 : ℚ) ≤ y := by positivity
  unfold cofactorRisk
  simp only [Nat.cast_min, ← min_div_div_right hscale.le, mul_min_of_nonneg _ _ hy, le_min_iff]
  exact ⟨htriv', hmono 1 (by decide) (by decide), hmono 2 (by decide) (by decide),
    hmono 3 (by decide) (by decide), hmono 4 (by decide) (by decide)⟩

private theorem abundancy_eq_of_sigma {a sigma : ℕ} (ha : 0 < a) (hσ : divisorSum a = sigma) :
    abundancy a = (sigma : ℚ) / a := by
  unfold abundancy
  rw [← divisorSum_eq a ha, hσ]

private theorem positive_sigma {a sigma : ℕ} (ha : 0 < a) (hσ : divisorSum a = sigma) :
    0 < sigma := by
  have hn := abundancy_pos ha
  rw [abundancy_eq_of_sigma ha hσ] at hn
  by_contra! h
  have hz : sigma = 0 := by omega
  simp [hz] at hn

private theorem sigma_deficit {a sigma : ℕ} (ha : 0 < a) (hσ : divisorSum a = sigma)
    (hd : sigma < 2*a) :
    (2-abundancy a) / abundancy a = ((2*a-sigma : ℕ) : ℚ) / sigma := by
  have hσq : (0 : ℚ) < sigma := by exact_mod_cast positive_sigma ha hσ
  rw [abundancy_eq_of_sigma ha hσ, Nat.cast_sub hd.le]
  push_cast
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  field_simp

private theorem exactCofactors_risk (a lo y limit sigma : ℕ) (ha : 0 < a) (hlim : 0 < limit)
    (hlo : 1 ≤ lo) (hlo' : lo ≤ limit+1) (hσ : divisorSum a = sigma) (hd : sigma < 2*a) :
    let row := momentRowAt limit (limit+1-lo)
    ((exactCofactors a lo y).card : ℚ) ≤
      (y : ℚ) * ((cofactorRisk row (2*a-sigma) sigma : ℕ) : ℚ) / momentScale := by
  dsimp only
  rw [mul_div_assoc]
  apply card_le_cofactorRisk (exactCofactors a lo y) y _ (filter_subset _ _) (by omega)
    (positive_sigma ha hσ)
  intro k _ hkl
  have hdef : abundancy a < 2 := by
    have haq : (0 : ℚ) < a := by exact_mod_cast ha
    rw [abundancy_eq_of_sigma ha hσ, div_lt_iff₀ haq]
    exact_mod_cast hd
  simpa only [sigma_deficit ha hσ hd] using exactCofactors_markov a lo y limit k ha hlim hlo hlo' hkl hdef

private theorem saturatedCofactors_markov (a p e y limit k : ℕ) (ha : 0 < a) (hp : p.Prime)
    (hlim : 0 < limit) (hle : p ≤ limit) (hs : smoothBelow p a) (hk : k ≤ 4)
    (hdef : saturatedAbundancy a p < 2) :
    let delta := (2 - saturatedAbundancy a p) / saturatedAbundancy a p
    let row := momentRowAt limit (limit-p)
    ((abundantSlice (a*p^e) p y).card : ℚ) ≤ (y : ℚ) * (row.bound k / delta ^ k) := by
  dsimp only
  let top := max limit y
  have hpr (q : ℕ) (hq : q ∈ primeWindow (p+1) top) : q.Prime := (mem_primeWindow.1 hq).2.2
  apply moment_card_bound (primeWindow (p+1) top) (abundantSlice (a*p^e) p y) y k
    ((2-saturatedAbundancy a p) / saturatedAbundancy a p) _ (filter_subset _ _) hpr
    (div_pos (sub_pos.mpr hdef) (saturatedAbundancy_pos ha hp))
  · intro m hm
    obtain ⟨hb, hr, hab⟩ := mem_filter.1 hm
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.1 hb
    exact (saturated_excess_gt_of_abundant ha hp hm₁ (hm₂.trans (le_max_right _ _)) hs hr hab).le
  · have hn : limit-p ≤ limit := by omega
    have hw : limit+1-(limit-p) = p+1 := by omega
    simpa only [hw] using momentRowAt_valid hlim hn (le_max_left limit y) y k hk

private theorem saturated_ratio {a p sigma : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hσ : divisorSum a = sigma) :
    saturatedAbundancy a p = ((sigma*p : ℕ) : ℚ) / ((a*(p-1) : ℕ) : ℚ) := by
  unfold saturatedAbundancy
  rw [abundancy_eq_of_sigma ha hσ]
  push_cast
  rw [Nat.cast_sub hp.one_lt.le, div_mul_div_comm]
  norm_num


private theorem saturatedCofactors_risk (a p e y limit sigma : ℕ) (ha : 0 < a) (hp : p.Prime)
    (hlim : 0 < limit) (hle : p ≤ limit) (hs : smoothBelow p a) (hσ : divisorSum a = sigma)
    (hd : sigma*p < 2*(a*(p-1))) :
    let row := momentRowAt limit (limit-p)
    ((abundantSlice (a*p^e) p y).card : ℚ) ≤
      (y : ℚ) * ((cofactorRisk row (2*(a*(p-1))-sigma*p) (sigma*p) : ℕ) : ℚ) / momentScale := by
  dsimp only
  rw [mul_div_assoc]
  have hspos : 0 < sigma*p := Nat.mul_pos (positive_sigma ha hσ) hp.pos
  have hapos : 0 < a*(p-1) := Nat.mul_pos ha (by have := hp.one_lt; omega)
  have hsposq : (0 : ℚ) < (sigma*p : ℕ) := by exact_mod_cast hspos
  have haposq : (0 : ℚ) < (a*(p-1) : ℕ) := by exact_mod_cast hapos
  have hdef : saturatedAbundancy a p < 2 := by
    rw [saturated_ratio ha hp hσ, div_lt_iff₀ haposq]
    exact_mod_cast hd
  have hrat := saturated_ratio ha hp hσ
  have hdelta : (2-saturatedAbundancy a p) / saturatedAbundancy a p =
      ((2*(a*(p-1))-sigma*p : ℕ) : ℚ) / ((sigma*p : ℕ) : ℚ) := by
    rw [hrat, Nat.cast_sub hd.le, Nat.cast_mul 2, Nat.cast_ofNat]
    field_simp
  apply card_le_cofactorRisk (abundantSlice (a*p^e) p y) y _ (filter_subset _ _) (by omega) hspos
  intro k _ hkl
  simpa only [hdelta] using saturatedCofactors_markov a p e y limit k ha hp hlim hle hs hkl hdef

private theorem integralClassBound {a c prob x : ℕ} (ha : 0 < a)
    (hc : (c : ℚ) ≤ ((x/a : ℕ) : ℚ) * (prob : ℚ) / momentScale) :
    momentScale*c ≤ x*ceilingQuotient prob a := by
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have hc' : c*momentScale ≤ (x/a)*prob := by
    exact_mod_cast (le_div_iff₀ hscale).1 hc
  calc
    momentScale*c = c*momentScale := Nat.mul_comm _ _
    _ ≤ (x/a)*prob := hc'
    _ ≤ (x/a)*(ceilingQuotient prob a*a) := Nat.mul_le_mul_left _ (le_ceilingQuotient_mul _ _ ha)
    _ = ((x/a)*a)*ceilingQuotient prob a := by ac_rfl
    _ ≤ x*ceilingQuotient prob a := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

private theorem classCount_triv (a p x : ℕ) (ha : 0 < a) :
    momentScale * classCount a p x ≤ x * ceilingQuotient momentScale a := by
  apply integralClassBound ha
  rw [mul_div_assoc, div_self (by norm_num [momentScale]), mul_one]
  exact_mod_cast (show classCount a p x ≤ x/a by
    simpa [classCount, abundantSlice] using
      (card_filter_le (s := Icc 1 (x/a)) (fun m ↦ roughAtLeast p m ∧ abundant (a*m))))

end

section

open Finset

/-- Density and discrepancy for a prime wheel, represented by exact integer fractions. -/
private structure Wheel where
  modulus : ℕ
  residues : ℕ
  lastPrime : ℕ
  discrepancy : ℕ
  discrepancyDen : ℕ

private def Wheel.density (wheel : Wheel) : ℚ := (wheel.residues : ℚ) / wheel.modulus

private def Wheel.error (wheel : Wheel) : ℚ := (wheel.discrepancy : ℚ) / wheel.discrepancyDen

private def Wheel.valid (wheel : Wheel) : Prop :=
  0 < wheel.modulus ∧ 0 < wheel.discrepancyDen ∧
  (∀ p ∈ wheel.modulus.primeFactors, p ≤ wheel.lastPrime) ∧
  ∀ x : ℚ, 0 ≤ x → |roughError wheel.modulus wheel.density x| ≤ wheel.error

private def Wheel.append (wheel : Wheel) (p : ℕ) : Wheel :=
  ⟨wheel.modulus*p, wheel.residues*(p-1), p,
    2*wheel.discrepancy, wheel.discrepancyDen⟩

private theorem Wheel.append_valid {wheel : Wheel} (hw : wheel.valid) {p : ℕ}
    (hp : p.Prime) (hlast : wheel.lastPrime < p) : (wheel.append p).valid := by
  obtain ⟨hm, hd, hpr, herror⟩ := hw
  have hcp : wheel.modulus.Coprime p := by
    apply (Nat.disjoint_primeFactors hm.ne' hp.ne_zero).1
    rw [hp.primeFactors, disjoint_left]
    intro q hq hq'
    have he := mem_singleton.1 hq'
    have hle := hpr q hq
    omega
  refine ⟨Nat.mul_pos hm hp.pos, hd, ?_, ?_⟩
  · intro q hq
    rw [Wheel.append, Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors] at hq
    rcases mem_union.1 hq with hleft | hright
    · exact (hpr q hleft).trans hlast.le
    · exact (mem_singleton.1 hright).le
  · intro x hx
    have hb := roughError_bounded_mul wheel.modulus p hp hcp wheel.density wheel.error herror x hx
    have hm' : (0 : ℚ) < wheel.modulus := by exact_mod_cast hm
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have heq : (wheel.append p).density = wheel.density * (1-(1 : ℚ)/p) := by
      simp only [Wheel.density, Wheel.append, Nat.cast_mul, Nat.cast_sub hp.one_lt.le,
        Nat.cast_one]
      field_simp
    have her : (wheel.append p).error = 2*wheel.error := by
      simp [Wheel.error, Wheel.append, mul_div_assoc]
    rw [heq, her]
    exact hb

private def smallWheel (p d n e : ℕ) : Wheel := ⟨d, n, p, e, d⟩

private theorem smallWheel_valid (p d n e : ℕ) (hd : 0 < d)
    (hpr : ∀ q ∈ d.primeFactors, q ≤ p) (ht : d.totient = n)
    (hc : (checkPeriod d n e (d-1)).2 = true) : (smallWheel p d n e).valid := by
  refine ⟨hd, hd, hpr, fun x hx ↦ ?_⟩
  simpa only [smallWheel, Wheel.density, Wheel.error, ht] using
    roughError_checked d n e hd ht hc x hx

private def wheelTwo : Wheel := smallWheel 2 2 1 1
private def wheelThree : Wheel := smallWheel 3 6 2 4
private def wheelFive : Wheel := smallWheel 5 30 8 28
private def wheelSeven : Wheel := smallWheel 7 210 48 318
private def wheelEleven : Wheel := smallWheel 11 2310 480 5820
private def wheelThirteen : Wheel := smallWheel 13 30030 5760 106530

private theorem wheelTwo_valid : wheelTwo.valid := by
  apply smallWheel_valid 2 2 1 1 <;> decide +kernel
private theorem wheelThree_valid : wheelThree.valid := by
  apply smallWheel_valid 3 6 2 4 <;> decide +kernel
private theorem wheelFive_valid : wheelFive.valid := by
  apply smallWheel_valid 5 30 8 28 <;> decide +kernel
private theorem wheelSeven_valid : wheelSeven.valid := by
  apply smallWheel_valid 7 210 48 318 <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem wheelEleven_valid : wheelEleven.valid := by
  exact smallWheel_valid 11 2310 480 5820 (by decide) primeFactors2310_le totient2310 check2310
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem wheelThirteen_valid : wheelThirteen.valid := by
  apply smallWheel_valid 13 30030 5760 106530
  · decide
  · exact primeFactors30030_le
  · exact totient30030
  · exact check30030

private def largerWheels (wheel : Wheel) : List ℕ → List Wheel
  | [] => []
  | p::rest => let next := wheel.append p; next :: largerWheels next rest

private theorem largerWheels_valid {wheel : Wheel} (h : wheel.valid) (primes : List ℕ)
    (hs : (wheel.lastPrime::primes).Pairwise (· < ·)) (hp : ∀ p ∈ primes, Nat.Prime p) :
    ∀ w ∈ largerWheels wheel primes, w.valid := by
  induction primes generalizing wheel with
  | nil => simp [largerWheels]
  | cons p rest ih =>
    have hp' := hp p (List.mem_cons_self)
    have hwp := (List.pairwise_cons.mp hs).1 _ List.mem_cons_self
    have htail := (List.pairwise_cons.mp hs).2
    have hv := Wheel.append_valid h hp' hwp
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hv
    · exact ih hv (by simpa only [Wheel.append] using htail)
        (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) w hw

private def roughWheels : List Wheel :=
  [wheelTwo, wheelThree, wheelFive, wheelSeven, wheelEleven, wheelThirteen] ++
    largerWheels wheelThirteen [17,19,23,29,31,37,41,43,47,53]

private theorem roughWheels_valid (wheel : Wheel) (h : wheel ∈ roughWheels) : wheel.valid := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wheelTwo_valid
    · exact wheelThree_valid
    · exact wheelFive_valid
    · exact wheelSeven_valid
    · exact wheelEleven_valid
    · exact wheelThirteen_valid
  · exact largerWheels_valid wheelThirteen_valid _ (by decide) (by decide) wheel h

private theorem classCount_le_wheel {a p x : ℕ} (wheel : Wheel) (hw : wheel.valid)
    (hp : wheel.lastPrime < p) : classCount a p x ≤ roughCount wheel.modulus (x/a) := by
  apply card_le_card
  intro m hm
  rcases mem_filter.1 hm with ⟨hb, hr, _⟩
  exact mem_filter.2 ⟨hb, smooth_rough_coprime hw.1 (mem_Icc.1 hb).1
    (fun q hq ↦ (hw.2.2.1 q hq).trans_lt hp) hr⟩

private theorem Wheel.count_le {wheel : Wheel} (hw : wheel.valid) (y : ℕ) :
    (roughCount wheel.modulus y : ℚ) ≤ wheel.density*y + wheel.error := by
  have hq := (abs_le.1 (hw.2.2.2 y (by positivity))).2
  simp only [roughError, Nat.floor_natCast] at hq
  linarith

private def uniformWheelRate (wheel : Wheel) (start a : ℕ) : ℕ :=
  ceilingQuotient (momentScale*wheel.residues) (wheel.modulus*a) +
  ceilingQuotient (momentScale*wheel.discrepancy) (wheel.discrepancyDen*start)

private theorem uniformWheelRate_valid {a p x start : ℕ} (wheel : Wheel) (hw : wheel.valid)
    (hp : wheel.lastPrime < p) (ha : 0 < a) (hstart : 0 < start) (hx : start ≤ x) :
    momentScale*classCount a p x ≤ x*uniformWheelRate wheel start a := by
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hstq : (0 : ℚ) < start := by exact_mod_cast hstart
  have hxq : (start : ℚ) ≤ x := by exact_mod_cast hx
  have hdiv : ((x/a : ℕ) : ℚ) ≤ (x : ℚ)/a := by
    apply (le_div_iff₀ haq).2
    exact_mod_cast Nat.div_mul_le_self x a
  have hc : (classCount a p x : ℚ) ≤ (roughCount wheel.modulus (x/a) : ℚ) := by
    exact_mod_cast classCount_le_wheel wheel hw hp
  have hdens : 0 ≤ wheel.density := by unfold Wheel.density; positivity
  have herr : 0 ≤ wheel.error := by unfold Wheel.error; positivity
  have herr' : wheel.error ≤ (x : ℚ) * (wheel.error / start) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hstq).2
    rw [mul_comm (x : ℚ)]
    exact mul_le_mul_of_nonneg_left hxq herr
  have haRate := rational_le_ceilingQuotient (momentScale*wheel.residues) (wheel.modulus*a)
    (Nat.mul_pos hw.1 ha)
  have heRate := rational_le_ceilingQuotient (momentScale*wheel.discrepancy)
    (wheel.discrepancyDen*start) (Nat.mul_pos hw.2.1 hstart)
  push_cast at haRate heRate
  change (momentScale : ℚ) * wheel.residues / (wheel.modulus*a) ≤ _ at haRate
  change (momentScale : ℚ) * wheel.discrepancy / (wheel.discrepancyDen*start) ≤ _ at heRate
  have hrate : (momentScale : ℚ) * (wheel.density/a + wheel.error/start) ≤
      (uniformWheelRate wheel start a : ℚ) := by
    unfold uniformWheelRate Wheel.density Wheel.error
    push_cast
    simpa only [mul_add, div_div, ← mul_div_assoc] using add_le_add haRate heRate
  have htotal : (classCount a p x : ℚ) ≤
      (x : ℚ) * (wheel.density/a + wheel.error/start) := calc
    _ ≤ wheel.density * ((x/a : ℕ) : ℚ) + wheel.error := hc.trans (Wheel.count_le hw (x/a))
    _ ≤ wheel.density*((x : ℚ)/a) + (x : ℚ)*(wheel.error/start) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiv hdens) herr'
    _ = _ := by ring
  have hres := (mul_le_mul_of_nonneg_left htotal hscale.le).trans
    (show (momentScale : ℚ) * ((x : ℚ) * (wheel.density/a + wheel.error/start)) ≤
        (x : ℚ) * (uniformWheelRate wheel start a : ℚ) from by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hrate (by positivity))
  exact_mod_cast hres

end

section

open Finset

/-- Use all retained wheels whose primes are already excluded by the current class. -/
private def bestUniformRate (start a p : ℕ) : ℕ :=
  (roughWheels.filter (fun wheel ↦ decide (wheel.lastPrime < p))).foldl
    (fun current wheel ↦ min current (uniformWheelRate wheel start a))
    (ceilingQuotient momentScale a)

private theorem le_foldl_min {α : Type*} (f : α → ℕ) (xs : List α) (a b : ℕ)
    (ha : b ≤ a) (hs : ∀ t ∈ xs, b ≤ f t) :
    b ≤ xs.foldl (fun current t ↦ min current (f t)) a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons t xs ih =>
    exact ih _ (le_min ha (hs t List.mem_cons_self)) (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))

private theorem bestUniformRate_valid (a p x start : ℕ) (hstart : 0 < start) (hx : start ≤ x) :
    momentScale*classCount a p x ≤ x*bestUniformRate start a p := by
  by_cases ha : a = 0
  · subst a
    simp [classCount, abundantSlice]
  · let ws := roughWheels.filter (fun wheel ↦ decide (wheel.lastPrime < p))
    let rate := fun wheel ↦ uniformWheelRate wheel start a
    have heq (xs : List Wheel) (b : ℕ) :
        xs.foldl (fun c wheel ↦ min c (x * rate wheel)) (x*b) =
          x * xs.foldl (fun c wheel ↦ min c (rate wheel)) b := by
      induction xs generalizing b with
      | nil => rfl
      | cons w xs ih =>
        simp only [List.foldl_cons, ← mul_min]
        exact ih _
    have hb := le_foldl_min (fun wheel ↦ x * rate wheel) ws
      (x * ceilingQuotient momentScale a) (momentScale * classCount a p x)
      (classCount_triv _ _ _ (Nat.pos_of_ne_zero ha)) (fun wheel h ↦ by
        obtain ⟨hw, hp⟩ := List.mem_filter.1 h
        exact uniformWheelRate_valid wheel (roughWheels_valid wheel hw) (of_decide_eq_true hp)
          (Nat.pos_of_ne_zero ha) hstart hx)
    rw [heq] at hb
    exact hb

private def exactProbability (rows : ℕ → MomentRow) (limit a p sigma : ℕ) : ℕ :=
  if 0 < p ∧ p ≤ limit+1 ∧ sigma < 2*a then cofactorRisk (rows p) (2*a-sigma) sigma
  else momentScale

private def saturatedProbability (rows : ℕ → MomentRow) (limit a p sigma : ℕ) : ℕ :=
  if p ≤ limit ∧ sigma*p < 2*(a*(p-1)) then
    cofactorRisk (rows (p+1)) (2*(a*(p-1))-sigma*p) (sigma*p)
  else momentScale

private def roundedClassParams (rows : ℕ → MomentRow) (limit start smoothLimit threshold : ℕ) :
    ClassBounds where
  rich a p := bestUniformRate start a p
  deficient a p sigma := min (bestUniformRate start a p)
    (ceilingQuotient (exactProbability rows limit a p sigma) a)
  remainder a p sigma e := min (bestUniformRate start (a*p^e) p)
    (ceilingQuotient (saturatedProbability rows limit a p sigma) (a*p^e))
  stop a p sigma := decide (exactProbability rows limit a p sigma ≤ threshold)
  smoothLimit := smoothLimit
  exponentFuel := 32

private theorem exactProbability_valid (rows : ℕ → MomentRow) (limit a p sigma x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hs : smoothBelow p a) (hσ : divisorSum a = sigma) :
    momentScale*classCount a p x ≤ x*ceilingQuotient (exactProbability rows limit a p sigma) a := by
  unfold exactProbability
  split
  · rename_i h
    obtain ⟨hp0, hpl, hd⟩ := h
    apply integralClassBound ha
    rw [classCount, abundanceSlice_eq_exact_of_smooth ha hs, hrows p hp0 hpl]
    exact exactCofactors_risk a p (x/a) limit sigma ha hlimit hp0 hpl hσ hd
  · exact classCount_triv _ _ _ ha

private theorem saturatedProbability_valid (rows : ℕ → MomentRow) (limit a p sigma e x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hp : p.Prime) (hs : smoothBelow p a)
    (hσ : divisorSum a = sigma) :
    momentScale*classCount (a*p^e) p x ≤
      x*ceilingQuotient (saturatedProbability rows limit a p sigma) (a*p^e) := by
  have hdpos : 0 < a*p^e := Nat.mul_pos ha (pow_pos hp.pos _)
  unfold saturatedProbability
  split
  · rename_i h
    obtain ⟨hpl, hd⟩ := h
    have hrew : limit+1-(p+1) = limit-p := by omega
    apply integralClassBound hdpos
    rw [classCount, hrows (p+1) (by omega) (by omega), hrew]
    exact saturatedCofactors_risk a p e (x/(a*p^e)) limit sigma ha hp hlimit hpl hs hσ hd
  · exact classCount_triv _ _ _ hdpos

private theorem roundedClassParams_valid (rows : ℕ → MomentRow) (limit start smoothLimit threshold x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (hstart : 0 < start) (hx : start ≤ x)
    (schedule : List ℕ) (hschedule : PrimeChain 2 schedule) :
    momentScale*count x ≤ x*coverClasses (roundedClassParams rows limit start smoothLimit threshold)
      schedule 2 1 1 := by
  have hr : ∀ a p : ℕ, momentScale*classCount a p x ≤ x*bestUniformRate start a p :=
    fun a p ↦ bestUniformRate_valid a p x start hstart hx
  have he (a p sigma : ℕ) (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma) :
      momentScale*classCount a p x ≤
        x*(roundedClassParams rows limit start smoothLimit threshold).deficient a p sigma := by
    show _ ≤ x * min _ _
    rw [mul_min]
    exact le_min (hr a p) (exactProbability_valid rows limit a p sigma x hrows hlimit ha hsm hσ)
  have ht (a p sigma e : ℕ) (ha : 0 < a) (hp : p.Prime) (hsm : smoothBelow p a)
      (hσ : divisorSum a = sigma) : momentScale*classCount (a*p^e) p x ≤
        x*(roundedClassParams rows limit start smoothLimit threshold).remainder a p sigma e := by
    show _ ≤ x * min _ _
    rw [mul_min]
    exact le_min (hr (a*p^e) p)
      (saturatedProbability_valid rows limit a p sigma e x hrows hlimit ha hp hsm hσ)
  have hroot : classCount 1 2 x = count x := by simpa [classCount] using root_count x
  rw [← hroot]
  exact coverClasses_valid _ x hr he ht hschedule 1 1 (by decide)
    (by simp [smoothBelow]) (by decide +kernel)

end



section

/-- Trial division with a fixed cutoff. Used only on inputs covered by the cutoff. -/
private def testPrimeUpTo (bound n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (bound-1)).all (fun d ↦ decide (n ≤ d ∨ n%d ≠ 0))

private theorem testPrimeUpTo_correct {bound n : ℕ} (h : n ≤ bound^2) :
    testPrimeUpTo bound n = true ↔ n.Prime := by
  simp only [testPrimeUpTo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn, htests⟩
    by_contra hnprime
    let d := n.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hd2 := hd.two_le
    have hdlt : d < n := (Nat.not_prime_iff_minFac_lt hn).1 hnprime
    have hdle : d ≤ bound := by
      by_contra! hlt
      have hd' : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnprime
      have hw : (bound+1)^2 ≤ d^2 := Nat.pow_le_pow_left hlt 2
      have hb : bound^2 < (bound+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self bound) (by decide)
      exact (hb.trans_le (hw.trans (hd'.trans h))).false
    have hr : d ∈ List.range' 2 (bound-1) := by
      rw [List.mem_range'_1]
      omega
    have hdiv : n%d = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    exact ((htests d hr).resolve_left (not_le_of_gt hdlt)) hdiv
  · intro hn
    refine ⟨hn.two_le, fun d hd ↦ ?_⟩
    by_cases hlt : n ≤ d
    · exact Or.inl hlt
    · apply Or.inr
      intro hdiv
      have hd2 : 2 ≤ d := (List.mem_range'_1.1 hd).1
      have he := (Nat.dvd_prime_two_le hn hd2).1 (Nat.dvd_of_mod_eq_zero hdiv)
      exact hlt (he ▸ le_rfl)

/-- Updating after a supplied row in a short descending block keeps kernel computations small. -/
private def runMomentBlock (test : ℕ → Bool) (start : ℕ) (row : MomentRow) : ℕ → MomentRow
  | 0 => row
  | i + 1 =>
    let p := start-i
    let prev := runMomentBlock test start row i
    if test p then updateMomentRow p prev else prev

private theorem momentRowAt_block (limit start count : ℕ) (test : ℕ → Bool)
    (hstart : start ≤ limit) (htest : ∀ p ≤ start, test p = true ↔ p.Prime) :
    momentRowAt limit ((limit-start)+count) =
      runMomentBlock test start (momentRowAt limit (limit-start)) count := by
  induction count with
  | zero => rfl
  | succ i ih =>
    have heq : limit - (limit-start+i) = start-i := by omega
    have htest' := htest (start-i) (Nat.sub_le _ _)
    change momentRowAt limit (Nat.succ (limit-start+i)) = _
    rw [momentRowAt, runMomentBlock]
    rw [heq, ih]
    by_cases h : (start-i).Prime
    · simp [h, htest'.2 h]
    · have hnot : test (start-i) = false := Bool.eq_false_iff.mpr (fun he ↦ h (htest'.1 he))
      simp [h, hnot]

end


section

private def smallPrimeDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
  191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283]

private theorem smallPrimeDivisors_exact :
    smallPrimeDivisors = (List.range' 2 282).filter (testPrimeUpTo 17) := by decide

private theorem smallPrimeDivisors_mem {p : ℕ} (hp : p ≤ 283) (hprime : p.Prime) :
    p ∈ smallPrimeDivisors := by
  rw [smallPrimeDivisors_exact]
  refine List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨hprime.two_le, by omega⟩, ?_⟩
  exact (testPrimeUpTo_correct (show p ≤ 17^2 by omega)).2 hprime

private theorem smallPrimeDivisors_isPrime {p : ℕ} (hp : p ∈ smallPrimeDivisors) : p.Prime := by
  rw [smallPrimeDivisors_exact, List.mem_filter] at hp
  have hpp := (List.mem_range'_1.1 hp.1).2
  exact (testPrimeUpTo_correct (show p ≤ 17^2 by omega)).1 hp.2

private def testPrime80000 (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimeDivisors.all (fun d ↦ decide (n ≤ d ∨ n%d ≠ 0))

private theorem testPrime80000_correct {n : ℕ} (h : n ≤ 80000) : testPrime80000 n = true ↔ n.Prime := by
  simp only [testPrime80000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn, htests⟩
    by_contra hnprime
    let d := n.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdlt : d < n := (Nat.not_prime_iff_minFac_lt hn).1 hnprime
    have hdle : d ≤ 283 := by
      by_contra! hlt
      have hd' : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnprime
      have hw : 284^2 ≤ d^2 := Nat.pow_le_pow_left hlt 2
      omega
    have hdiv : n%d = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    exact ((htests d (smallPrimeDivisors_mem hdle hd)).resolve_left (not_le_of_gt hdlt)) hdiv
  · intro hn
    refine ⟨hn.two_le, fun d hd ↦ ?_⟩
    by_cases hlt : n ≤ d
    · exact Or.inl hlt
    · apply Or.inr
      intro hdiv
      have hd2 : 2 ≤ d := (smallPrimeDivisors_isPrime hd).two_le
      have he := (Nat.dvd_prime_two_le hn hd2).1 (Nat.dvd_of_mod_eq_zero hdiv)
      exact hlt (he ▸ le_rfl)

end


section

private def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

private theorem withNat_spec {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by
  cases n <;> rfl

private def withMomentRow {α : Type} (row : MomentRow) (f : MomentRow → α) : α :=
  withNat row.first fun m₁ ↦ withNat row.second fun m₂ ↦
    withNat row.third fun m₃ ↦ withNat row.fourth fun m₄ ↦ f ⟨m₁,m₂,m₃,m₄⟩

private theorem withMomentRow_spec {α : Type} (row : MomentRow) (f : MomentRow → α) :
    withMomentRow row f = f row := by
  cases row
  simp only [withMomentRow, withNat_spec]

private def eagerMomentBlock (test : ℕ → Bool) : ℕ → ℕ → MomentRow → MomentRow
  | 0, _, row => row
  | n+1, p, row =>
    if test p then withMomentRow (updateMomentRow p row) fun next ↦ eagerMomentBlock test n (p-1) next
    else eagerMomentBlock test n (p-1) row

private theorem runMomentBlock_push (test : ℕ → Bool) (start n : ℕ) (row : MomentRow) :
    runMomentBlock test start row (n+1) =
      runMomentBlock test (start-1) (if test start then updateMomentRow start row else row) n := by
  induction n with
  | zero => simp [runMomentBlock]
  | succ n ih =>
    conv_lhs => rw [runMomentBlock]
    conv_rhs => rw [runMomentBlock]
    have heq : start-(n+1) = start-1-n := by omega
    rw [heq, ih]

private theorem eagerMomentBlock_spec (test : ℕ → Bool) (n p : ℕ) (row : MomentRow) :
    eagerMomentBlock test n p row = runMomentBlock test p row n := by
  induction n generalizing p row with
  | zero => rfl
  | succ n ih =>
    rw [eagerMomentBlock, runMomentBlock_push]
    cases test p <;> simp only [Bool.false_eq_true, ↓reduceIte, withMomentRow_spec, ih]

end


section

private theorem PrimeChain.of_increasing {p cap : ℕ} (hp : p.Prime) (rest : List ℕ)
    (hsorted : (p::rest).Pairwise (· < ·)) (hpr : ∀ q ∈ rest, q.Prime ∧ q ≤ cap)
    (hcomplete : ∀ q : ℕ, p < q → q ≤ cap → q.Prime → q ∈ rest) : PrimeChain p rest := by
  induction rest generalizing p with
  | nil => exact .endAt p
  | cons q rest ih =>
    obtain ⟨hl, hrs⟩ := List.pairwise_cons.1 hsorted
    have hpq := hl _ List.mem_cons_self
    obtain ⟨hq, hqcap⟩ := hpr q List.mem_cons_self
    refine .next hp hpq (fun r hpr' hrq hprime ↦ ?_) (ih hq hrs ?_ ?_)
    · have hmem := hcomplete r hpr' (hrq.le.trans hqcap) hprime
      rcases List.mem_cons.1 hmem with he | hr
      · exact hrq.ne he
      · exact hrq.not_ge ((List.pairwise_cons.1 hrs).1 _ hr).le
    · intro r hr
      exact hpr r (List.mem_cons_of_mem _ hr)
    · intro r hqr hrcap hprime
      have hmem := hcomplete r (hpq.trans hqr) hrcap hprime
      exact (List.mem_cons.1 hmem).resolve_left hqr.ne'

private def primeSchedule (test : ℕ → Bool) (cap : ℕ) : List ℕ :=
  (List.range' 3 (cap-2)).filter test

private theorem primeSchedule_chain (test : ℕ → Bool) (cap : ℕ) (hcap : 2 ≤ cap)
    (htest : ∀ q ≤ cap, test q = true ↔ q.Prime) : PrimeChain 2 (primeSchedule test cap) := by
  apply PrimeChain.of_increasing Nat.prime_two _ (cap := cap)
  · apply List.pairwise_cons.2
    constructor
    · intro q hq
      have hm := (List.mem_range'_1.1 (List.mem_filter.1 hq).1).1
      omega
    · exact (List.pairwise_lt_range' (s := 3) (n := cap-2)).filter _
  · intro q hq
    obtain ⟨hin, htrue⟩ := List.mem_filter.1 hq
    have hn := (List.mem_range'_1.1 hin).2
    have hqc : q ≤ cap := by omega
    exact ⟨(htest q hqc).1 htrue, hqc⟩
  · intro q hq hqc hpr
    apply List.mem_filter.2
    exact ⟨List.mem_range'_1.2 ⟨by omega, by omega⟩, (htest q hqc).2 hpr⟩

/-- Make one forward pass through the rows needed by the class traversal. -/
private def collectMomentRows (test : ℕ → Bool) :
    ℕ → ℕ → MomentRow → Array MomentRow → Array MomentRow
  | 0, _, _, out => out
  | count + 1, p, row, out =>
    withMomentRow (if test p then updateMomentRow p row else row) fun next ↦
      collectMomentRows test count (p-1) next (out.push next)

private theorem collectMomentRows_prefix (test : ℕ → Bool) (count p : ℕ) (row : MomentRow)
    (out : Array MomentRow) {i : ℕ} (hi : i < out.size) :
    (collectMomentRows test count p row out)[i]? = out[i]? := by
  induction count generalizing p row out with
  | zero => rfl
  | succ count ih =>
    rw [collectMomentRows, withMomentRow_spec, ih]
    · rw [Array.getElem?_push, if_neg hi.ne]
    · simpa using hi.trans_le (Nat.le_succ out.size)

private theorem collectMomentRows_valid (test : ℕ → Bool) (limit count p : ℕ) (row : MomentRow)
    (out : Array MomentRow) (hrows : row = momentRowAt limit (limit-p))
    (htest : ∀ q ≤ p, test q = true ↔ q.Prime) (hp : p ≤ limit) (hc : count ≤ p)
    {i : ℕ} (hi : i < count) :
    (collectMomentRows test count p row out)[out.size+i]? =
      some (momentRowAt limit (limit+1-(p-i))) := by
  induction count generalizing p row out i with
  | zero => omega
  | succ count ih =>
    have hp0 : 0 < p := by omega
    let next := if test p then updateMomentRow p row else row
    have heq : next = momentRowAt limit (limit-p+1) := by
      have hsub : limit-(limit-p) = p := by omega
      rw [momentRowAt]
      rw [hsub, ← hrows]
      by_cases h : p.Prime
      · simp [next, h, (htest _ le_rfl).2 h]
      · have hb : test p = false := Bool.eq_false_iff.mpr (fun he ↦ h ((htest _ le_rfl).1 he))
        simp [next, h, hb]
    rw [collectMomentRows, withMomentRow_spec]
    change (collectMomentRows test count (p-1) next (out.push next))[out.size+i]? = _
    rcases i with _ | i
    · rw [Nat.add_zero, collectMomentRows_prefix _ _ _ _ _ (by simp), Array.getElem?_push_size, heq]
      congr 2
      omega
    · have hi' : i < count := by omega
      have hn : next = momentRowAt limit (limit-(p-1)) := by rw [heq]; congr 1; omega
      rw [show out.size+(i+1) = (out.push next).size+i by simp; omega]
      rw [ih (p-1) next (out.push next) hn (fun q hq ↦ htest q (by omega)) (by omega)
        (by omega) hi']
      congr 2
      omega

private def mainMomentRows (limit cap : ℕ) (test : ℕ → Bool) : Array MomentRow :=
  let first := eagerMomentBlock test (limit-cap) limit (initialMomentRow limit)
  collectMomentRows test cap cap first #[]

private def storedMomentRow (limit cap : ℕ) (rows : Array MomentRow) (p : ℕ) : MomentRow :=
  if p ≤ cap then (rows[cap-p]?).getD (initialMomentRow limit)
  else momentRowAt limit (limit+1-p)

private theorem storedMomentRow_valid (test : ℕ → Bool) (limit cap p : ℕ)
    (htest : ∀ q ≤ limit, test q = true ↔ q.Prime) (hcap : cap ≤ limit) (hp : 0 < p) :
    storedMomentRow limit cap (mainMomentRows limit cap test) p = momentRowAt limit (limit+1-p) := by
  unfold storedMomentRow
  split
  · rename_i hpc
    have hs : eagerMomentBlock test (limit-cap) limit (initialMomentRow limit) =
        momentRowAt limit (limit-cap) := by
      rw [eagerMomentBlock_spec]
      simpa only [Nat.sub_self, Nat.zero_add, momentRowAt] using
        (momentRowAt_block limit limit (limit-cap) test le_rfl htest).symm
    unfold mainMomentRows
    have he := collectMomentRows_valid test limit cap cap _ #[] hs
      (fun q h ↦ htest q (h.trans hcap)) hcap le_rfl (i := cap-p) (by omega)
    simp only [Array.size_empty, Nat.zero_add] at he
    rw [he]
    simp only [Option.getD_some]
    congr 1
    omega
  · rfl

end


section

deriving instance DecidableEq for MomentRow

private theorem eagerMomentBlock_add (test : ℕ → Bool) (n m p : ℕ) (row : MomentRow) :
    eagerMomentBlock test (n+m) p row =
      eagerMomentBlock test m (p-n) (eagerMomentBlock test n p row) := by
  induction n generalizing p row with
  | zero => simp [eagerMomentBlock]
  | succ n ih =>
    rw [Nat.succ_add]
    conv_lhs => rw [eagerMomentBlock]
    conv_rhs => rhs; rw [eagerMomentBlock]
    simp only [withMomentRow_spec]
    have heq : p-(n+1) = p-1-n := by omega
    rw [heq]
    cases test p <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]

private structure MomentCheckpoint where
  length : ℕ
  row : MomentRow

private def checkMomentCheckpoints (test : ℕ → Bool) :
    ℕ → MomentRow → List MomentCheckpoint → Bool
  | _, _, [] => true
  | start, row, checkpoint::rest =>
    decide (eagerMomentBlock test checkpoint.length start row = checkpoint.row) &&
      checkMomentCheckpoints test (start-checkpoint.length) checkpoint.row rest

private def MomentCheckpoint.totalLength (checkpoints : List MomentCheckpoint) : ℕ :=
  (checkpoints.map (·.length)).sum

private def MomentCheckpoint.lastRow (row : MomentRow) : List MomentCheckpoint → MomentRow
  | [] => row
  | point::rest => lastRow point.row rest

private theorem checkedMomentCheckpoints (test : ℕ → Bool) (start : ℕ) (row : MomentRow)
    (points : List MomentCheckpoint) (h : checkMomentCheckpoints test start row points = true) :
    eagerMomentBlock test (MomentCheckpoint.totalLength points) start row =
      MomentCheckpoint.lastRow row points := by
  induction points generalizing start row with
  | nil => rfl
  | cons point rest ih =>
    simp only [checkMomentCheckpoints, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    change eagerMomentBlock test (point.length + MomentCheckpoint.totalLength rest) start row = _
    rw [eagerMomentBlock_add, of_decide_eq_true hl]
    exact ih _ _ hr

end


section

private inductive MomentTrace (test : ℕ → Bool) : ℕ → MomentRow → List MomentCheckpoint → Prop where
  | done (start row) : MomentTrace test start row []
  | add {start row point rest}
      (h : eagerMomentBlock test point.length start row = point.row)
      (tail : MomentTrace test (start-point.length) point.row rest) :
      MomentTrace test start row (point::rest)

private theorem MomentTrace.run {test : ℕ → Bool} {start : ℕ} {row : MomentRow}
    {points : List MomentCheckpoint} (h : MomentTrace test start row points) :
    eagerMomentBlock test (MomentCheckpoint.totalLength points) start row =
      MomentCheckpoint.lastRow row points := by
  induction h with
  | done => rfl
  | @add start row point rest hstep tail ih =>
    change eagerMomentBlock test (point.length + MomentCheckpoint.totalLength rest) start row = _
    rw [eagerMomentBlock_add, hstep]
    exact ih

end



private def checkerTestPrime : ℕ → Bool := testPrime80000

private theorem checkerTestPrime_valid {p : ℕ} (h : p ≤ 80000) : checkerTestPrime p = true ↔ p.Prime :=
  testPrime80000_correct h

private def momentCheckpoints80000 : List MomentCheckpoint := [
  ⟨1000, ⟨25014389235748, 1563400687, 144623, 109⟩⟩,
  ⟨1000, ⟨25028020618264, 1564256557, 144707, 193⟩⟩,
  ⟨1000, ⟨25043839820228, 1565252873, 144802, 288⟩⟩,
  ⟨1000, ⟨25058022922511, 1566148950, 144925, 371⟩⟩,
  ⟨1000, ⟨25073986295007, 1567160734, 145107, 462⟩⟩,
  ⟨1000, ⟨25090567576031, 1568215216, 145291, 554⟩⟩,
  ⟨1000, ⟨25105929730992, 1569195412, 145457, 637⟩⟩,
  ⟨1000, ⟨25123047571071, 1570291384, 145637, 727⟩⟩,
  ⟨1000, ⟨25141622544405, 1571484879, 145827, 822⟩⟩,
  ⟨1000, ⟨25161341686329, 1572756627, 146023, 920⟩⟩,
  ⟨1000, ⟨25178121076189, 1573842874, 146185, 1001⟩⟩,
  ⟨1000, ⟨25195161248821, 1574950016, 146345, 1081⟩⟩,
  ⟨1000, ⟨25216887257157, 1576367220, 146543, 1180⟩⟩,
  ⟨1000, ⟨25235871910821, 1577610543, 146711, 1264⟩⟩,
  ⟨1000, ⟨25258719160223, 1579113163, 146907, 1362⟩⟩,
  ⟨1000, ⟨25277951572990, 1580383390, 147067, 1442⟩⟩,
  ⟨1000, ⟨25301007833326, 1581912681, 147253, 1535⟩⟩,
  ⟨1000, ⟨25323536288135, 1583413732, 147429, 1623⟩⟩,
  ⟨1000, ⟨25346531318051, 1584952840, 147603, 1710⟩⟩,
  ⟨1000, ⟨25370578254306, 1586570045, 147779, 1798⟩⟩,
  ⟨1000, ⟨25397169230469, 1588367359, 147967, 1892⟩⟩,
  ⟨1000, ⟨25423489461197, 1590155187, 148147, 1982⟩⟩,
  ⟨1000, ⟨25451015601790, 1592034420, 148329, 2073⟩⟩,
  ⟨1000, ⟨25481999169587, 1594160769, 148595, 2172⟩⟩,
  ⟨1000, ⟨25512174441678, 1596243210, 148874, 2265⟩⟩,
  ⟨1000, ⟨25542476872384, 1598346441, 149144, 2355⟩⟩,
  ⟨1000, ⟨25574620842744, 1600590518, 149420, 2447⟩⟩,
  ⟨1000, ⟨25606898230642, 1602857346, 149687, 2536⟩⟩,
  ⟨1000, ⟨25643459685803, 1605441106, 149978, 2633⟩⟩,
  ⟨1000, ⟨25678385540113, 1607925589, 150245, 2722⟩⟩,
  ⟨1000, ⟨25718402896280, 1610791170, 150539, 2820⟩⟩,
  ⟨1000, ⟨25756225255452, 1613517921, 150806, 2909⟩⟩,
  ⟨1000, ⟨25798310312790, 1616573561, 151178, 3004⟩⟩,
  ⟨1000, ⟨25839947211786, 1619619357, 151538, 3094⟩⟩,
  ⟨1000, ⟨25881480393474, 1622680425, 151882, 3180⟩⟩,
  ⟨1000, ⟨25929967060648, 1626282480, 152266, 3276⟩⟩,
  ⟨1000, ⟨25974856543761, 1629644248, 152606, 3361⟩⟩,
  ⟨1000, ⟨26031341589957, 1633911301, 153078, 3463⟩⟩,
  ⟨1000, ⟨26089978846833, 1638380689, 153583, 3564⟩⟩,
  ⟨1000, ⟨26143623016489, 1642507439, 154023, 3652⟩⟩,
  ⟨1000, ⟨26205171956349, 1647288205, 154504, 3748⟩⟩,
  ⟨1000, ⟨26265821430917, 1652045246, 155044, 3838⟩⟩,
  ⟨1000, ⟨26332677850142, 1657345125, 155608, 3932⟩⟩,
  ⟨1000, ⟨26406928334190, 1663294892, 156233, 4031⟩⟩,
  ⟨1000, ⟨26479951061142, 1669214513, 156877, 4123⟩⟩,
  ⟨1000, ⟨26558941320692, 1675694277, 157554, 4217⟩⟩,
  ⟨1000, ⟨26648058850659, 1683096837, 158354, 4317⟩⟩,
  ⟨1000, ⟨26748489953306, 1691551486, 159261, 4423⟩⟩,
  ⟨1000, ⟨26841454843046, 1699489230, 160099, 4515⟩⟩,
  ⟨1000, ⟨26943638180172, 1708337132, 161049, 4610⟩⟩,
  ⟨1000, ⟨27049596099517, 1717654781, 162054, 4702⟩⟩,
  ⟨1000, ⟨27170246108777, 1728430561, 163220, 4800⟩⟩,
  ⟨1000, ⟨27294361364613, 1739701472, 164454, 4894⟩⟩,
  ⟨1000, ⟨27438119410730, 1752994588, 165912, 4995⟩⟩,
  ⟨1000, ⟨27588757378825, 1767191104, 167477, 5093⟩⟩,
  ⟨1000, ⟨27745720298145, 1782292434, 169156, 5187⟩⟩,
  ⟨1000, ⟨27934256706985, 1800819921, 171234, 5291⟩⟩,
  ⟨1000, ⟨28132272454196, 1820736083, 173496, 5391⟩⟩,
  ⟨1000, ⟨28357643975912, 1843961912, 176163, 5495⟩⟩,
  ⟨1000, ⟨28591323514059, 1868684446, 179045, 5593⟩⟩,
  ⟨1000, ⟨28864824528633, 1898429464, 182574, 5697⟩⟩,
  ⟨1000, ⟨29140925956512, 1929414136, 186320, 5791⟩⟩,
  ⟨1000, ⟨29480559530612, 1968741421, 191175, 5895⟩⟩,
  ⟨1000, ⟨29840854122771, 2011971668, 196645, 5993⟩⟩,
  ⟨1000, ⟨30291117124838, 2068134476, 203960, 6101⟩⟩,
  ⟨1000, ⟨30775285172347, 2131077653, 212422, 6203⟩⟩,
  ⟨1000, ⟨31352378112032, 2209745307, 223397, 6308⟩⟩,
  ⟨1000, ⟨32050867607271, 2309990097, 237997, 6417⟩⟩,
  ⟨1000, ⟨32829543303811, 2428281912, 256080, 6520⟩⟩,
  ⟨1000, ⟨33794723395796, 2584791287, 281423, 6626⟩⟩,
  ⟨1000, ⟨35042496911237, 2802563256, 319129, 6738⟩⟩,
  ⟨1000, ⟨36569666449638, 3092173951, 373339, 6848⟩⟩,
  ⟨1000, ⟨38477363582391, 3490597604, 455159, 6955⟩⟩,
  ⟨1000, ⟨41262654184012, 4143765023, 605506, 7072⟩⟩,
  ⟨1000, ⟨45067024695722, 5169927426, 877327, 7186⟩⟩,
  ⟨1000, ⟨51043607484187, 7092601980, 1487031, 7462⟩⟩,
  ⟨797, ⟨58653253865940, 10070879257, 2641450, 7990⟩⟩ ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment1 : eagerMomentBlock checkerTestPrime 1000 80000 (initialMomentRow 80000) = ⟨25014389235748, 1563400687, 144623, 109⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment2 : eagerMomentBlock checkerTestPrime 1000 79000 ⟨25014389235748, 1563400687, 144623, 109⟩ = ⟨25028020618264, 1564256557, 144707, 193⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment3 : eagerMomentBlock checkerTestPrime 1000 78000 ⟨25028020618264, 1564256557, 144707, 193⟩ = ⟨25043839820228, 1565252873, 144802, 288⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment4 : eagerMomentBlock checkerTestPrime 1000 77000 ⟨25043839820228, 1565252873, 144802, 288⟩ = ⟨25058022922511, 1566148950, 144925, 371⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment5 : eagerMomentBlock checkerTestPrime 1000 76000 ⟨25058022922511, 1566148950, 144925, 371⟩ = ⟨25073986295007, 1567160734, 145107, 462⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment6 : eagerMomentBlock checkerTestPrime 1000 75000 ⟨25073986295007, 1567160734, 145107, 462⟩ = ⟨25090567576031, 1568215216, 145291, 554⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment7 : eagerMomentBlock checkerTestPrime 1000 74000 ⟨25090567576031, 1568215216, 145291, 554⟩ = ⟨25105929730992, 1569195412, 145457, 637⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment8 : eagerMomentBlock checkerTestPrime 1000 73000 ⟨25105929730992, 1569195412, 145457, 637⟩ = ⟨25123047571071, 1570291384, 145637, 727⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment9 : eagerMomentBlock checkerTestPrime 1000 72000 ⟨25123047571071, 1570291384, 145637, 727⟩ = ⟨25141622544405, 1571484879, 145827, 822⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment10 : eagerMomentBlock checkerTestPrime 1000 71000 ⟨25141622544405, 1571484879, 145827, 822⟩ = ⟨25161341686329, 1572756627, 146023, 920⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment11 : eagerMomentBlock checkerTestPrime 1000 70000 ⟨25161341686329, 1572756627, 146023, 920⟩ = ⟨25178121076189, 1573842874, 146185, 1001⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment12 : eagerMomentBlock checkerTestPrime 1000 69000 ⟨25178121076189, 1573842874, 146185, 1001⟩ = ⟨25195161248821, 1574950016, 146345, 1081⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment13 : eagerMomentBlock checkerTestPrime 1000 68000 ⟨25195161248821, 1574950016, 146345, 1081⟩ = ⟨25216887257157, 1576367220, 146543, 1180⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment14 : eagerMomentBlock checkerTestPrime 1000 67000 ⟨25216887257157, 1576367220, 146543, 1180⟩ = ⟨25235871910821, 1577610543, 146711, 1264⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment15 : eagerMomentBlock checkerTestPrime 1000 66000 ⟨25235871910821, 1577610543, 146711, 1264⟩ = ⟨25258719160223, 1579113163, 146907, 1362⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment16 : eagerMomentBlock checkerTestPrime 1000 65000 ⟨25258719160223, 1579113163, 146907, 1362⟩ = ⟨25277951572990, 1580383390, 147067, 1442⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment17 : eagerMomentBlock checkerTestPrime 1000 64000 ⟨25277951572990, 1580383390, 147067, 1442⟩ = ⟨25301007833326, 1581912681, 147253, 1535⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment18 : eagerMomentBlock checkerTestPrime 1000 63000 ⟨25301007833326, 1581912681, 147253, 1535⟩ = ⟨25323536288135, 1583413732, 147429, 1623⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment19 : eagerMomentBlock checkerTestPrime 1000 62000 ⟨25323536288135, 1583413732, 147429, 1623⟩ = ⟨25346531318051, 1584952840, 147603, 1710⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment20 : eagerMomentBlock checkerTestPrime 1000 61000 ⟨25346531318051, 1584952840, 147603, 1710⟩ = ⟨25370578254306, 1586570045, 147779, 1798⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment21 : eagerMomentBlock checkerTestPrime 1000 60000 ⟨25370578254306, 1586570045, 147779, 1798⟩ = ⟨25397169230469, 1588367359, 147967, 1892⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment22 : eagerMomentBlock checkerTestPrime 1000 59000 ⟨25397169230469, 1588367359, 147967, 1892⟩ = ⟨25423489461197, 1590155187, 148147, 1982⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment23 : eagerMomentBlock checkerTestPrime 1000 58000 ⟨25423489461197, 1590155187, 148147, 1982⟩ = ⟨25451015601790, 1592034420, 148329, 2073⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment24 : eagerMomentBlock checkerTestPrime 1000 57000 ⟨25451015601790, 1592034420, 148329, 2073⟩ = ⟨25481999169587, 1594160769, 148595, 2172⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment25 : eagerMomentBlock checkerTestPrime 1000 56000 ⟨25481999169587, 1594160769, 148595, 2172⟩ = ⟨25512174441678, 1596243210, 148874, 2265⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment26 : eagerMomentBlock checkerTestPrime 1000 55000 ⟨25512174441678, 1596243210, 148874, 2265⟩ = ⟨25542476872384, 1598346441, 149144, 2355⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment27 : eagerMomentBlock checkerTestPrime 1000 54000 ⟨25542476872384, 1598346441, 149144, 2355⟩ = ⟨25574620842744, 1600590518, 149420, 2447⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment28 : eagerMomentBlock checkerTestPrime 1000 53000 ⟨25574620842744, 1600590518, 149420, 2447⟩ = ⟨25606898230642, 1602857346, 149687, 2536⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment29 : eagerMomentBlock checkerTestPrime 1000 52000 ⟨25606898230642, 1602857346, 149687, 2536⟩ = ⟨25643459685803, 1605441106, 149978, 2633⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment30 : eagerMomentBlock checkerTestPrime 1000 51000 ⟨25643459685803, 1605441106, 149978, 2633⟩ = ⟨25678385540113, 1607925589, 150245, 2722⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment31 : eagerMomentBlock checkerTestPrime 1000 50000 ⟨25678385540113, 1607925589, 150245, 2722⟩ = ⟨25718402896280, 1610791170, 150539, 2820⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment32 : eagerMomentBlock checkerTestPrime 1000 49000 ⟨25718402896280, 1610791170, 150539, 2820⟩ = ⟨25756225255452, 1613517921, 150806, 2909⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment33 : eagerMomentBlock checkerTestPrime 1000 48000 ⟨25756225255452, 1613517921, 150806, 2909⟩ = ⟨25798310312790, 1616573561, 151178, 3004⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment34 : eagerMomentBlock checkerTestPrime 1000 47000 ⟨25798310312790, 1616573561, 151178, 3004⟩ = ⟨25839947211786, 1619619357, 151538, 3094⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment35 : eagerMomentBlock checkerTestPrime 1000 46000 ⟨25839947211786, 1619619357, 151538, 3094⟩ = ⟨25881480393474, 1622680425, 151882, 3180⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment36 : eagerMomentBlock checkerTestPrime 1000 45000 ⟨25881480393474, 1622680425, 151882, 3180⟩ = ⟨25929967060648, 1626282480, 152266, 3276⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment37 : eagerMomentBlock checkerTestPrime 1000 44000 ⟨25929967060648, 1626282480, 152266, 3276⟩ = ⟨25974856543761, 1629644248, 152606, 3361⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment38 : eagerMomentBlock checkerTestPrime 1000 43000 ⟨25974856543761, 1629644248, 152606, 3361⟩ = ⟨26031341589957, 1633911301, 153078, 3463⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment39 : eagerMomentBlock checkerTestPrime 1000 42000 ⟨26031341589957, 1633911301, 153078, 3463⟩ = ⟨26089978846833, 1638380689, 153583, 3564⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment40 : eagerMomentBlock checkerTestPrime 1000 41000 ⟨26089978846833, 1638380689, 153583, 3564⟩ = ⟨26143623016489, 1642507439, 154023, 3652⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment41 : eagerMomentBlock checkerTestPrime 1000 40000 ⟨26143623016489, 1642507439, 154023, 3652⟩ = ⟨26205171956349, 1647288205, 154504, 3748⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment42 : eagerMomentBlock checkerTestPrime 1000 39000 ⟨26205171956349, 1647288205, 154504, 3748⟩ = ⟨26265821430917, 1652045246, 155044, 3838⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment43 : eagerMomentBlock checkerTestPrime 1000 38000 ⟨26265821430917, 1652045246, 155044, 3838⟩ = ⟨26332677850142, 1657345125, 155608, 3932⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment44 : eagerMomentBlock checkerTestPrime 1000 37000 ⟨26332677850142, 1657345125, 155608, 3932⟩ = ⟨26406928334190, 1663294892, 156233, 4031⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment45 : eagerMomentBlock checkerTestPrime 1000 36000 ⟨26406928334190, 1663294892, 156233, 4031⟩ = ⟨26479951061142, 1669214513, 156877, 4123⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment46 : eagerMomentBlock checkerTestPrime 1000 35000 ⟨26479951061142, 1669214513, 156877, 4123⟩ = ⟨26558941320692, 1675694277, 157554, 4217⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment47 : eagerMomentBlock checkerTestPrime 1000 34000 ⟨26558941320692, 1675694277, 157554, 4217⟩ = ⟨26648058850659, 1683096837, 158354, 4317⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment48 : eagerMomentBlock checkerTestPrime 1000 33000 ⟨26648058850659, 1683096837, 158354, 4317⟩ = ⟨26748489953306, 1691551486, 159261, 4423⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment49 : eagerMomentBlock checkerTestPrime 1000 32000 ⟨26748489953306, 1691551486, 159261, 4423⟩ = ⟨26841454843046, 1699489230, 160099, 4515⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment50 : eagerMomentBlock checkerTestPrime 1000 31000 ⟨26841454843046, 1699489230, 160099, 4515⟩ = ⟨26943638180172, 1708337132, 161049, 4610⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment51 : eagerMomentBlock checkerTestPrime 1000 30000 ⟨26943638180172, 1708337132, 161049, 4610⟩ = ⟨27049596099517, 1717654781, 162054, 4702⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment52 : eagerMomentBlock checkerTestPrime 1000 29000 ⟨27049596099517, 1717654781, 162054, 4702⟩ = ⟨27170246108777, 1728430561, 163220, 4800⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment53 : eagerMomentBlock checkerTestPrime 1000 28000 ⟨27170246108777, 1728430561, 163220, 4800⟩ = ⟨27294361364613, 1739701472, 164454, 4894⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment54 : eagerMomentBlock checkerTestPrime 1000 27000 ⟨27294361364613, 1739701472, 164454, 4894⟩ = ⟨27438119410730, 1752994588, 165912, 4995⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment55 : eagerMomentBlock checkerTestPrime 1000 26000 ⟨27438119410730, 1752994588, 165912, 4995⟩ = ⟨27588757378825, 1767191104, 167477, 5093⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment56 : eagerMomentBlock checkerTestPrime 1000 25000 ⟨27588757378825, 1767191104, 167477, 5093⟩ = ⟨27745720298145, 1782292434, 169156, 5187⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment57 : eagerMomentBlock checkerTestPrime 1000 24000 ⟨27745720298145, 1782292434, 169156, 5187⟩ = ⟨27934256706985, 1800819921, 171234, 5291⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment58 : eagerMomentBlock checkerTestPrime 1000 23000 ⟨27934256706985, 1800819921, 171234, 5291⟩ = ⟨28132272454196, 1820736083, 173496, 5391⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment59 : eagerMomentBlock checkerTestPrime 1000 22000 ⟨28132272454196, 1820736083, 173496, 5391⟩ = ⟨28357643975912, 1843961912, 176163, 5495⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment60 : eagerMomentBlock checkerTestPrime 1000 21000 ⟨28357643975912, 1843961912, 176163, 5495⟩ = ⟨28591323514059, 1868684446, 179045, 5593⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment61 : eagerMomentBlock checkerTestPrime 1000 20000 ⟨28591323514059, 1868684446, 179045, 5593⟩ = ⟨28864824528633, 1898429464, 182574, 5697⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment62 : eagerMomentBlock checkerTestPrime 1000 19000 ⟨28864824528633, 1898429464, 182574, 5697⟩ = ⟨29140925956512, 1929414136, 186320, 5791⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment63 : eagerMomentBlock checkerTestPrime 1000 18000 ⟨29140925956512, 1929414136, 186320, 5791⟩ = ⟨29480559530612, 1968741421, 191175, 5895⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment64 : eagerMomentBlock checkerTestPrime 1000 17000 ⟨29480559530612, 1968741421, 191175, 5895⟩ = ⟨29840854122771, 2011971668, 196645, 5993⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment65 : eagerMomentBlock checkerTestPrime 1000 16000 ⟨29840854122771, 2011971668, 196645, 5993⟩ = ⟨30291117124838, 2068134476, 203960, 6101⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment66 : eagerMomentBlock checkerTestPrime 1000 15000 ⟨30291117124838, 2068134476, 203960, 6101⟩ = ⟨30775285172347, 2131077653, 212422, 6203⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment67 : eagerMomentBlock checkerTestPrime 1000 14000 ⟨30775285172347, 2131077653, 212422, 6203⟩ = ⟨31352378112032, 2209745307, 223397, 6308⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment68 : eagerMomentBlock checkerTestPrime 1000 13000 ⟨31352378112032, 2209745307, 223397, 6308⟩ = ⟨32050867607271, 2309990097, 237997, 6417⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment69 : eagerMomentBlock checkerTestPrime 1000 12000 ⟨32050867607271, 2309990097, 237997, 6417⟩ = ⟨32829543303811, 2428281912, 256080, 6520⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment70 : eagerMomentBlock checkerTestPrime 1000 11000 ⟨32829543303811, 2428281912, 256080, 6520⟩ = ⟨33794723395796, 2584791287, 281423, 6626⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment71 : eagerMomentBlock checkerTestPrime 1000 10000 ⟨33794723395796, 2584791287, 281423, 6626⟩ = ⟨35042496911237, 2802563256, 319129, 6738⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment72 : eagerMomentBlock checkerTestPrime 1000 9000 ⟨35042496911237, 2802563256, 319129, 6738⟩ = ⟨36569666449638, 3092173951, 373339, 6848⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment73 : eagerMomentBlock checkerTestPrime 1000 8000 ⟨36569666449638, 3092173951, 373339, 6848⟩ = ⟨38477363582391, 3490597604, 455159, 6955⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment74 : eagerMomentBlock checkerTestPrime 1000 7000 ⟨38477363582391, 3490597604, 455159, 6955⟩ = ⟨41262654184012, 4143765023, 605506, 7072⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment75 : eagerMomentBlock checkerTestPrime 1000 6000 ⟨41262654184012, 4143765023, 605506, 7072⟩ = ⟨45067024695722, 5169927426, 877327, 7186⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment76 : eagerMomentBlock checkerTestPrime 1000 5000 ⟨45067024695722, 5169927426, 877327, 7186⟩ = ⟨51043607484187, 7092601980, 1487031, 7462⟩ :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem stepMoment77 : eagerMomentBlock checkerTestPrime 797 4000 ⟨51043607484187, 7092601980, 1487031, 7462⟩ = ⟨58653253865940, 10070879257, 2641450, 7990⟩ :=
  by decide +kernel

private theorem mainMomentTrace : MomentTrace checkerTestPrime 80000
    (initialMomentRow 80000) momentCheckpoints80000 :=
  .add stepMoment1 (
  .add stepMoment2 (
  .add stepMoment3 (
  .add stepMoment4 (
  .add stepMoment5 (
  .add stepMoment6 (
  .add stepMoment7 (
  .add stepMoment8 (
  .add stepMoment9 (
  .add stepMoment10 (
  .add stepMoment11 (
  .add stepMoment12 (
  .add stepMoment13 (
  .add stepMoment14 (
  .add stepMoment15 (
  .add stepMoment16 (
  .add stepMoment17 (
  .add stepMoment18 (
  .add stepMoment19 (
  .add stepMoment20 (
  .add stepMoment21 (
  .add stepMoment22 (
  .add stepMoment23 (
  .add stepMoment24 (
  .add stepMoment25 (
  .add stepMoment26 (
  .add stepMoment27 (
  .add stepMoment28 (
  .add stepMoment29 (
  .add stepMoment30 (
  .add stepMoment31 (
  .add stepMoment32 (
  .add stepMoment33 (
  .add stepMoment34 (
  .add stepMoment35 (
  .add stepMoment36 (
  .add stepMoment37 (
  .add stepMoment38 (
  .add stepMoment39 (
  .add stepMoment40 (
  .add stepMoment41 (
  .add stepMoment42 (
  .add stepMoment43 (
  .add stepMoment44 (
  .add stepMoment45 (
  .add stepMoment46 (
  .add stepMoment47 (
  .add stepMoment48 (
  .add stepMoment49 (
  .add stepMoment50 (
  .add stepMoment51 (
  .add stepMoment52 (
  .add stepMoment53 (
  .add stepMoment54 (
  .add stepMoment55 (
  .add stepMoment56 (
  .add stepMoment57 (
  .add stepMoment58 (
  .add stepMoment59 (
  .add stepMoment60 (
  .add stepMoment61 (
  .add stepMoment62 (
  .add stepMoment63 (
  .add stepMoment64 (
  .add stepMoment65 (
  .add stepMoment66 (
  .add stepMoment67 (
  .add stepMoment68 (
  .add stepMoment69 (
  .add stepMoment70 (
  .add stepMoment71 (
  .add stepMoment72 (
  .add stepMoment73 (
  .add stepMoment74 (
  .add stepMoment75 (
  .add stepMoment76 (
  .add stepMoment77 (
  .done 3203 ⟨58653253865940, 10070879257, 2641450, 7990⟩)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def firstStoredMoment : MomentRow :=
  MomentCheckpoint.lastRow (initialMomentRow 80000) momentCheckpoints80000

private theorem momentCheckpoints80000_exact : eagerMomentBlock checkerTestPrime (80000-3203)
    80000 (initialMomentRow 80000) = firstStoredMoment := mainMomentTrace.run


section

/-- A binary lookup over intervals on which the prime-moment row is constant. -/
private inductive MomentIndex where
  | leaf (row : MomentRow)
  | fork (leftMax : ℕ) (left right : MomentIndex)

private def MomentIndex.row (q : ℕ) : MomentIndex → MomentRow
  | .leaf row => row
  | .fork leftMax left right => if q ≤ leftMax then left.row q else right.row q

private def MomentIndex.descending (tree : MomentIndex) (cap : ℕ) : Array MomentRow :=
  Array.ofFn (fun i : Fin cap ↦ tree.row (cap-i.val))

private def cachedMomentRow (limit cap : ℕ) (tree : MomentIndex) (q : ℕ) : MomentRow :=
  if q ≤ cap then tree.row q else momentRowAt limit (limit+1-q)

private theorem cachedMomentRow_eq (limit cap : ℕ) (tree : MomentIndex) (q : ℕ) (hq : 0 < q) :
    cachedMomentRow limit cap tree q = storedMomentRow limit cap (tree.descending cap) q := by
  unfold cachedMomentRow storedMomentRow
  split
  · rename_i hq'
    have hi : cap-q < cap := by omega
    simp only [MomentIndex.descending, Array.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    congr 1
    omega
  · rfl

end



private def momentLookup80000 : MomentIndex :=
  .fork 1429
    (.fork 617
      (.fork 263
        (.fork 107
          (.fork 43
            (.fork 17
              (.fork 5
                (.fork 2 (.leaf ⟨943643040817241138, 1544004253528539592, 3080818662906426746, 6988821107480883360⟩) (.fork 3 (.leaf ⟨295762027211494092, 180992079642220563, 135017800759693576, 114539203620372120⟩) (.leaf ⟨110653166181280650, 29881526977586050, 10180174283867363, 4044092921727186⟩)))
                (.fork 11 (.fork 7 (.leaf ⟨57764920172648238, 9133404005397771, 1853482067829395, 439289812997859⟩) (.leaf ⟨33165735982586651, 3159613228694434, 391410180784407, 58038274416014⟩)) (.fork 13 (.leaf ⟨23857936559320104, 1740142682657301, 166492656285086, 19056973399398⟩) (.leaf ⟨17336548428369020, 952449574484382, 68943169573025, 5998685058090⟩))))
              (.fork 29
                (.fork 19 (.leaf ⟨13610040924968400, 611703342464562, 36568182637350, 2630863524519⟩) (.fork 23 (.leaf ⟨10654909610318346, 381197999518770, 18168550993986, 1046321206380⟩) (.leaf ⟨8661507421737836, 254546549990427, 9933899943172, 469167509822⟩)))
                (.fork 37 (.fork 31 (.leaf ⟨7420841360948490, 191153492811272, 6566214764621, 273304290781⟩) (.leaf ⟨6338756676350263, 140916974911511, 4167886710404, 149363587436⟩)) (.fork 41 (.leaf ⟨5583813873142198, 111276388429864, 2957973968291, 95324616351⟩) (.leaf ⟨4971026661763074, 89707935243594, 2167387417105, 63555872901⟩)))))
            (.fork 73
              (.fork 59
                (.fork 47 (.leaf ⟨4414872247451085, 71438788611826, 1547704321806, 40711708931⟩) (.fork 53 (.leaf ⟨3950510309287677, 57595885639160, 1122331877631, 26537430508⟩) (.leaf ⟨3586364313528051, 47930349578399, 856475245362, 18566364974⟩)))
                (.fork 67 (.fork 61 (.leaf ⟨3293175191613494, 40909948438826, 681251331562, 13770124685⟩) (.leaf ⟨3019126250015129, 34659824389404, 533614162426, 9970545314⟩)) (.fork 71 (.leaf ⟨2792352764541465, 29937715284167, 431333356284, 7545886649⟩) (.leaf ⟨2590624268712750, 25995392787644, 351254152693, 5766728928⟩))))
              (.fork 89
                (.fork 79 (.leaf ⟨2399908913135669, 22418429492800, 281946621861, 4307412504⟩) (.fork 83 (.leaf ⟨2237260866906051, 19595994660342, 231228530721, 3314590843⟩) (.leaf ⟨2090024601169763, 17177435783492, 190162980183, 2556565592⟩)))
                (.fork 101 (.fork 97 (.leaf ⟨1962092771142804, 15215865359369, 159014450203, 2017780799⟩) (.leaf ⟨1854505302789841, 13691827657703, 136525892066, 1654024377⟩)) (.fork 103 (.leaf ⟨1755321607581169, 12348206910851, 117582154639, 1361445927⟩) (.leaf ⟨1659979899995028, 11093806913635, 100481442811, 1107250153⟩))))))
          (.fork 181
            (.fork 149
              (.fork 127
                (.fork 109 (.leaf ⟨1571673457263828, 9980509561340, 85962834061, 901167784⟩) (.fork 113 (.leaf ⟨1486599841918778, 8937530765362, 72800879451, 721383454⟩) (.leaf ⟨1407474725394963, 8006372533129, 61549894847, 574702922⟩)))
                (.fork 137 (.fork 131 (.leaf ⟨1344898491268524, 7340056392562, 54188400633, 485934952⟩) (.leaf ⟨1286103065369206, 6735369218573, 47744377985, 411087213⟩)) (.fork 139 (.leaf ⟨1232365819457899, 6206802500807, 42351859401, 351057160⟩) (.leaf ⟨1180172087204369, 5704494334042, 37356181683, 297063128⟩))))
              (.fork 163
                (.fork 151 (.leaf ⟨1134773267448000, 5293998150834, 33501208528, 257501641⟩) (.fork 157 (.leaf ⟨1090575008065745, 4902289764769, 29907597428, 221602392⟩) (.leaf ⟨1049702490407309, 4553920658594, 26832068183, 192015923⟩)))
                (.fork 173 (.fork 167 (.leaf ⟨1011793992566190, 4242725081263, 24184361848, 167450491⟩) (.leaf ⟨975686363738409, 3954320318538, 21799939409, 145982901⟩)) (.fork 179 (.leaf ⟨942048037080354, 3694997321943, 19729686323, 127974607⟩) (.leaf ⟨910634107191860, 3460975007585, 17923470497, 112775822⟩)))))
            (.fork 227
              (.fork 197
                (.fork 191 (.leaf ⟨879913422310880, 3235939738312, 16220713861, 98775278⟩) (.fork 193 (.leaf ⟨852334135065493, 3043520307001, 14829112416, 87795123⟩) (.leaf ⟨825325679601341, 2858035829661, 13512348133, 77627734⟩)))
                (.fork 211 (.fork 199 (.leaf ⟨799406291683292, 2684141895517, 12308034075, 68569775⟩) (.leaf ⟨774007225462656, 2516348809818, 11167143369, 60173909⟩)) (.fork 223 (.leaf ⟨751421998155092, 2374695326249, 10248965901, 53702294⟩) (.leaf ⟨731207656304481, 2253941774963, 9500212935, 48628310⟩))))
              (.fork 239
                (.fork 229 (.leaf ⟨711701366074741, 2139740210039, 8806857431, 44031996⟩) (.fork 233 (.leaf ⟨692535416955439, 2029015136344, 8145054345, 39724005⟩) (.leaf ⟨674023613943489, 1924159815615, 7531292613, 35816162⟩)))
                (.fork 251 (.fork 241 (.leaf ⟨656431819846589, 1827051374892, 6977311242, 32378035⟩) (.leaf ⟨639131696546164, 1732761456150, 6447493429, 29148110⟩)) (.fork 257 (.leaf ⟨623185510322891, 1649021836317, 5993104400, 26465959⟩) (.leaf ⟨607976853087161, 1571047283836, 5580011782, 24085019⟩)))))))
        (.fork 433
          (.fork 349
            (.fork 307
              (.fork 277
                (.fork 269 (.leaf ⟨593455716238174, 1498321572231, 5203641657, 21965701⟩) (.fork 271 (.leaf ⟨579576512213979, 1430384941079, 4860014065, 20074347⟩) (.leaf ⟨565901974808282, 1364204361864, 4529753937, 18285275⟩)))
                (.fork 283 (.fork 281 (.leaf ⟨552814641388078, 1302264414721, 4227525042, 16684608⟩) (.leaf ⟨540098066679553, 1243062926242, 3943713642, 15209751⟩)) (.fork 293 (.leaf ⟨527561069949107, 1185331203511, 3670558956, 13812423⟩) (.leaf ⟨515866789398480, 1133175952215, 3431188108, 12622438⟩))))
              (.fork 317
                (.fork 311 (.leaf ⟨505216545454924, 1087574541564, 3229545105, 11652582⟩) (.fork 313 (.leaf ⟨494839044790627, 1043795182487, 3038996335, 10751423⟩) (.leaf ⟨484594056320319, 1000997731293, 2854899037, 9892844⟩)))
                (.fork 337 (.fork 331 (.leaf ⟨474606488871442, 959881485447, 2680794456, 9094557⟩) (.leaf ⟨465447233655533, 923573984425, 2532281623, 8434260⟩)) (.fork 347 (.leaf ⟨456611775377171, 889185181163, 2394181124, 7831467⟩) (.leaf ⟨448279011646668, 857609492439, 2270530832, 7304142⟩)))))
            (.fork 389
              (.fork 367
                (.fork 353 (.leaf ⟨440041682976222, 826668616436, 2150627670, 6799059⟩) (.fork 359 (.leaf ⟨431990305253574, 796819433343, 2036563590, 6325724⟩) (.leaf ⟨424206235551612, 768453725668, 1930034761, 5891315⟩)))
                (.fork 379 (.fork 373 (.leaf ⟨416758336038977, 741879372524, 1832255903, 5500351⟩) (.leaf ⟨409548488908122, 716576639856, 1740695919, 5140330⟩)) (.fork 383 (.leaf ⟨402565460851408, 692465917494, 1654870772, 4808380⟩) (.leaf ⟨395727766377043, 669140363617, 1572908968, 4495749⟩))))
              (.fork 409
                (.fork 397 (.leaf ⟨389099688171704, 646886500468, 1495960354, 4206961⟩) (.fork 401 (.leaf ⟨382736416052425, 625934462333, 1424875924, 3945014⟩) (.leaf ⟨376499654832631, 605634620741, 1356852936, 3697669⟩)))
                (.fork 421 (.fork 419 (.leaf ⟨370504817443389, 586488325129, 1293868890, 3472686⟩) (.leaf ⟨364793081862649, 568646718109, 1236398162, 3271368⟩)) (.fork 431 (.leaf ⟨359135581944189, 551103243202, 1180380529, 3077166⟩) (.leaf ⟨353737892752516, 534722877569, 1129136581, 2902862⟩))))))
          (.fork 521
            (.fork 467
              (.fork 449
                (.fork 439 (.leaf ⟨348390037618023, 518608739423, 1079153550, 2734559⟩) (.fork 443 (.leaf ⟨343187557991443, 503151990179, 1031889666, 2577690⟩) (.leaf ⟨338078735592049, 488131469636, 986474877, 2428782⟩)))
                (.fork 461 (.fork 457 (.leaf ⟨333105714664021, 473710584712, 943480627, 2289801⟩) (.leaf ⟨328305490540779, 460025057280, 903351140, 2162151⟩)) (.fork 463 (.leaf ⟨323588318097517, 446710943451, 864732777, 2040743⟩) (.leaf ⟨318911876520952, 433599695396, 827009052, 1923293⟩))))
              (.fork 491
                (.fork 479 (.leaf ⟨314315308548465, 420840209038, 790693155, 1811556⟩) (.fork 487 (.leaf ⟨309946417874825, 408986457234, 757672870, 1711951⟩) (.leaf ⟨305720047808458, 397700818311, 726724095, 1620009⟩)))
                (.fork 503 (.fork 499 (.leaf ⟨301562345649824, 386703079087, 696872715, 1532310⟩) (.leaf ⟨297537035845332, 376220047467, 668851242, 1451209⟩)) (.fork 509 (.leaf ⟨293575571264010, 365998170108, 641800700, 1373769⟩) (.leaf ⟨289707056084268, 356137196748, 616029472, 1300930⟩)))))
            (.fork 571
              (.fork 547
                (.fork 523 (.leaf ⟨286014873835361, 346920818345, 592413519, 1235383⟩) (.fork 541 (.leaf ⟨282350916446452, 337828824929, 569282746, 1171735⟩) (.leaf ⟨278926945312936, 329574568186, 548827287, 1116722⟩)))
                (.fork 563 (.fork 557 (.leaf ⟨275577756002759, 321591260777, 529269267, 1064730⟩) (.leaf ⟨272347861953632, 314019656900, 511012564, 1016913⟩)) (.fork 569 (.leaf ⟨269186514866298, 306689504045, 493533614, 971644⟩) (.leaf ⟨266091555549373, 299590679995, 476791729, 928763⟩))))
              (.fork 599
                (.fork 587 (.fork 577 (.leaf ⟨263018267632613, 292579492962, 460363763, 887011⟩) (.leaf ⟨260008627225372, 285786685207, 444620454, 847440⟩)) (.fork 593 (.leaf ⟨257100750938964, 279326688025, 429873502, 810895⟩) (.leaf ⟨254251478311581, 273062451864, 415724250, 776205⟩)))
                (.fork 607 (.fork 601 (.leaf ⟨251459055435507, 266986175537, 402142954, 743259⟩) (.leaf ⟨248685209941303, 260981215928, 388804073, 711140⟩)) (.fork 613 (.leaf ⟨245965982756852, 255154204655, 375994692, 680622⟩) (.leaf ⟨243299776432612, 249498208263, 363689028, 651610⟩))))))))
      (.fork 1009
        (.fork 811
          (.fork 709
            (.fork 659
              (.fork 641
                (.fork 619 (.leaf ⟨240668062788716, 243957199061, 351731699, 623669⟩) (.fork 631 (.leaf ⟨238053348447941, 238479428206, 339982485, 596415⟩) (.leaf ⟨235537222527324, 233298458878, 329049925, 571434⟩)))
                (.fork 647 (.fork 643 (.leaf ⟨233099056821744, 228350419667, 318753715, 548215⟩) (.leaf ⟨230676052611406, 223456715645, 308629805, 525544⟩)) (.fork 653 (.leaf ⟨228282944427062, 218657959017, 298779750, 503674⟩) (.leaf ⟨225933650621101, 213991598491, 289294629, 482824⟩))))
              (.fork 677
                (.fork 661 (.leaf ⟨223626978849422, 209452830306, 280157874, 462938⟩) (.fork 673 (.leaf ⟨221334260437785, 204962615797, 271170479, 443513⟩) (.leaf ⟨219122638872479, 200700882692, 262770823, 425616⟩)))
                (.fork 691 (.fork 683 (.leaf ⟨216937098468201, 196518230172, 254588783, 408326⟩) (.leaf ⟨214789820868039, 192445997616, 246697200, 391810⟩)) (.fork 701 (.leaf ⟨212692015351951, 188512078723, 239158488, 376205⟩) (.leaf ⟨210653681026128, 184740221370, 232022947, 361615⟩)))))
            (.fork 757
              (.fork 733
                (.fork 719 (.leaf ⟨208661122355281, 181093198222, 225198154, 347809⟩) (.fork 727 (.leaf ⟨206723645893377, 177592637987, 218729008, 334877⟩) (.leaf ⟨204828607927230, 174205040743, 212534414, 322621⟩)))
                (.fork 743 (.fork 739 (.leaf ⟨202964491293567, 170900733673, 206544420, 310875⟩) (.leaf ⟨201130545306084, 167677020218, 200750734, 299614⟩)) (.fork 751 (.leaf ⟨199316309080994, 164507803864, 195093790, 288700⟩) (.leaf ⟨197540547801725, 161437649768, 189669611, 278340⟩))))
              (.fork 773
                (.fork 761 (.leaf ⟨195792845941755, 158440627136, 184419164, 268399⟩) (.fork 769 (.leaf ⟨194063483497112, 155493088708, 179289839, 258758⟩) (.leaf ⟨192369941474969, 152635566680, 174366866, 249596⟩)))
                (.fork 797 (.fork 787 (.leaf ⟨190693895161408, 149824504124, 169555781, 240707⟩) (.leaf ⟨189076988951739, 147155182646, 165054633, 232502⟩)) (.fork 809 (.leaf ⟨187500430657711, 144582654506, 160765445, 224767⟩) (.leaf ⟨185970326920168, 142119172586, 156709993, 217539⟩))))))
          (.fork 907
            (.fork 857
              (.fork 827
                (.fork 821 (.leaf ⟨184447767592759, 139677135792, 152708430, 210447⟩) (.fork 823 (.leaf ⟨182962097288701, 137321059846, 148889744, 203749⟩) (.leaf ⟨181483645532699, 134985198813, 145121094, 197175⟩)))
                (.fork 839 (.fork 829 (.leaf ⟨180019471779040, 132684818914, 141432418, 190783⟩) (.leaf ⟨178562360652834, 130404050999, 137791851, 184510⟩)) (.fork 853 (.leaf ⟨177139799500934, 128201923300, 134314528, 178579⟩) (.leaf ⟨175763580022071, 126102317622, 131044112, 173070⟩))))
              (.fork 877
                (.fork 859 (.leaf ⟨174400186745990, 124033483227, 127840652, 167709⟩) (.fork 863 (.leaf ⟨173043140357767, 121981665349, 124677493, 162443⟩) (.leaf ⟨171698653690562, 119959731736, 121578784, 157318⟩)))
                (.fork 883 (.fork 881 (.leaf ⟨170396775665154, 118029412921, 118659673, 152548⟩) (.leaf ⟨169106700973815, 116126624564, 115798774, 147903⟩)) (.fork 887 (.leaf ⟨167822468671458, 114239067273, 112972937, 143339⟩) (.leaf ⟨166549801082938, 112378268048, 110203190, 138894⟩)))))
            (.fork 953
              (.fork 929
                (.fork 911 (.leaf ⟨165332672917804, 110631972417, 107648512, 134856⟩) (.fork 919 (.leaf ⟨164126216872380, 108909758946, 105143093, 130920⟩) (.leaf ⟨162940686824460, 107231587917, 102722162, 127148⟩)))
                (.fork 941 (.fork 937 (.leaf ⟨161780557072691, 105605688600, 100399314, 123562⟩) (.leaf ⟨160640164658087, 104020560807, 98153246, 120122⟩)) (.fork 947 (.leaf ⟨159509453204163, 102456591854, 95949094, 116766⟩) (.leaf ⟨158393033049012, 100922421034, 93801500, 113519⟩))))
              (.fork 977
                (.fork 967 (.leaf ⟨157290634948988, 99417299194, 91708682, 110377⟩) (.fork 971 (.leaf ⟨156219943733125, 97974065803, 89725975, 107433⟩) (.leaf ⟨155158061352264, 96549498644, 87779117, 104558⟩)))
                (.fork 991 (.fork 983 (.leaf ⟨154109189230775, 95151237469, 85880674, 101774⟩) (.leaf ⟨153073089721303, 93778641080, 84029167, 99077⟩)) (.fork 997 (.leaf ⟨152053660256462, 92438600431, 82235589, 96484⟩) (.leaf ⟨151046470971266, 91122811045, 80485737, 93971⟩)))))))
        (.fork 1201
          (.fork 1093
            (.fork 1049
              (.fork 1021
                (.fork 1013 (.leaf ⟨150063108866017, 89851841785, 78812721, 91591⟩) (.fork 1019 (.leaf ⟨149087502141282, 88596628708, 77168709, 89265⟩) (.leaf ⟨148123357121262, 87363640159, 75563911, 87009⟩)))
                (.fork 1033 (.fork 1031 (.leaf ⟨147162988429486, 86139178317, 73976105, 84787⟩) (.leaf ⟨146221169080593, 84949109263, 72446384, 82664⟩)) (.fork 1039 (.leaf ⟨145282995773566, 83767175657, 70932681, 80573⟩) (.leaf ⟨144355632724731, 82605778586, 69454454, 78544⟩))))
              (.fork 1063
                (.fork 1051 (.leaf ⟨143445875480576, 81476452395, 68029419, 76604⟩) (.fork 1061 (.leaf ⟨142539579853209, 80354715815, 66619064, 74692⟩) (.leaf ⟨141650296291691, 79263610338, 65258913, 72863⟩)))
                (.fork 1087 (.fork 1069 (.leaf ⟨140764358255788, 78179755855, 63912623, 71061⟩) (.leaf ⟨139888342755685, 77114212313, 62597040, 69311⟩)) (.fork 1091 (.leaf ⟨139041113368779, 76098270632, 61359209, 67684⟩) (.leaf ⟨138200088637584, 75094028076, 60141344, 66091⟩)))))
            (.fork 1151
              (.fork 1109
                (.fork 1097 (.leaf ⟨137362141057293, 74096274273, 58935546, 64521⟩) (.fork 1103 (.leaf ⟨136530296635631, 73109953931, 57749124, 62984⟩) (.leaf ⟨135707482344724, 72139784619, 56588943, 61490⟩)))
                (.fork 1123 (.fork 1117 (.leaf ⟨134893551938145, 71185417083, 55454291, 60038⟩) (.leaf ⟨134091244417003, 70251158405, 54351268, 58636⟩)) (.fork 1129 (.leaf ⟨133297491611467, 69331927137, 53272218, 57273⟩) (.leaf ⟨132512157423679, 68427404051, 52216501, 55947⟩))))
              (.fork 1171
                (.fork 1153 (.leaf ⟨131756571161018, 67571103138, 51231818, 54726⟩) (.fork 1163 (.leaf ⟨131003605615516, 66720044530, 50256380, 53522⟩) (.leaf ⟨130263539148784, 65890191533, 49312648, 52365⟩)))
                (.fork 1187 (.fork 1181 (.leaf ⟨129533554889910, 65077007097, 48393975, 51246⟩) (.leaf ⟨128815886140440, 64283772152, 47504696, 50171⟩)) (.fork 1193 (.leaf ⟨128105457888439, 63502596995, 46633664, 49124⟩) (.leaf ⟨127402161110983, 62733239263, 45780418, 48104⟩))))))
          (.fork 1297
            (.fork 1249
              (.fork 1223
                (.fork 1213 (.leaf ⟨126708206969845, 61978947744, 44949262, 47117⟩) (.fork 1217 (.leaf ⟨126027921321300, 61246053506, 44148569, 46174⟩) (.leaf ⟨125352102499062, 60520720579, 43359452, 45249⟩)))
                (.fork 1231 (.fork 1229 (.leaf ⟨124682901650820, 59806089701, 42586052, 44347⟩) (.leaf ⟨124020222040386, 59101952090, 41827984, 43468⟩)) (.fork 1237 (.leaf ⟨123359695295855, 58401850410, 41076583, 42600⟩) (.leaf ⟨122705563715402, 57711965811, 40339998, 41753⟩))))
              (.fork 1279
                (.fork 1259 (.leaf ⟨122063946534512, 57041095982, 39629668, 40943⟩) (.fork 1277 (.leaf ⟨121432485781671, 56385666644, 38940674, 40163⟩) (.leaf ⟨120818708377544, 55756229628, 38286399, 39429⟩)))
                (.fork 1289 (.fork 1283 (.leaf ⟨120206850150783, 55130260876, 37637648, 38704⟩) (.leaf ⟨119598803001877, 54510416072, 36997793, 37992⟩)) (.fork 1291 (.leaf ⟨118996405869183, 53899246702, 36370030, 37297⟩) (.leaf ⟨118395874824878, 53291415664, 35747528, 36611⟩)))))
            (.fork 1361
              (.fork 1307
                (.fork 1301 (.leaf ⟨117800889602040, 52692042268, 35136730, 35941⟩) (.fork 1303 (.leaf ⟨117209559140525, 52098454822, 34534206, 35283⟩) (.leaf ⟨116620043618597, 51508081762, 33936696, 34633⟩)))
                (.fork 1321 (.fork 1319 (.leaf ⟨116034132653764, 50923384315, 33347255, 33994⟩) (.leaf ⟨115458838534754, 50353955500, 32777746, 33381⟩)) (.fork 1327 (.leaf ⟨114885286080640, 49787568688, 32212914, 32776⟩) (.leaf ⟨114316910779344, 49228889763, 31658485, 32185⟩))))
              (.fork 1399
                (.fork 1373 (.fork 1367 (.leaf ⟨113776589121075, 48708558655, 31151583, 31653⟩) (.leaf ⟨113241002199803, 48195091427, 30653710, 31133⟩)) (.fork 1381 (.leaf ⟨112710088052701, 47688368230, 30164668, 30625⟩) (.leaf ⟨112185309649469, 47190270179, 29686636, 30131⟩)))
                (.fork 1423 (.fork 1409 (.leaf ⟨111673953349622, 46710206908, 29230608, 29664⟩) (.leaf ⟨111169832534452, 46240006530, 28786798, 29212⟩)) (.fork 1427 (.leaf ⟨110675586075293, 45782961523, 28358915, 28780⟩) (.leaf ⟨110184107771125, 45329929526, 27936290, 28354⟩)))))))))
    (.fork 2281
      (.fork 1831
        (.fork 1609
          (.fork 1511
            (.fork 1471
              (.fork 1447
                (.fork 1433 (.leaf ⟨109694004951968, 44879127734, 27516851, 27933⟩) (.fork 1439 (.leaf ⟨109206635598190, 44432269211, 27102551, 27519⟩) (.leaf ⟨108723323645868, 43991006895, 26695254, 27114⟩)))
                (.fork 1453 (.fork 1451 (.leaf ⟨108245343140896, 43556908742, 26296699, 26719⟩) (.leaf ⟨107769995452027, 43126561017, 25902969, 26331⟩)) (.fork 1459 (.leaf ⟨107295956133756, 42698298050, 25512164, 25947⟩) (.leaf ⟨106825809235214, 42275326779, 25127882, 25571⟩))))
              (.fork 1487
                (.fork 1481 (.leaf ⟨106363304500453, 41862248914, 24755227, 25209⟩) (.fork 1483 (.leaf ⟨105907026826936, 41457246911, 24392081, 24858⟩) (.leaf ⟨105451979633516, 41054166639, 24031577, 24511⟩)))
                (.fork 1493 (.fork 1489 (.leaf ⟨104999378309262, 40654485182, 23675337, 24169⟩) (.leaf ⟨104547992633304, 40256693464, 23321682, 23831⟩)) (.fork 1499 (.leaf ⟨104099023404685, 39862243839, 22972198, 23498⟩) (.leaf ⟨103653642526091, 39472539715, 22628400, 23172⟩)))))
            (.fork 1567
              (.fork 1543
                (.fork 1523 (.leaf ⟨103215310289069, 39091713371, 22294743, 22857⟩) (.fork 1531 (.leaf ⟨102783860679421, 38719492387, 21970845, 22554⟩) (.leaf ⟨102356909881783, 38352984477, 21653528, 22258⟩)))
                (.fork 1553 (.fork 1549 (.leaf ⟨101936576416236, 37994648974, 21345367, 21973⟩) (.leaf ⟨101519494161161, 37640481874, 21042049, 21693⟩)) (.fork 1559 (.leaf ⟨101104558525876, 37289173172, 20742165, 21417⟩) (.leaf ⟨100692811795099, 36941925580, 20446967, 21147⟩))))
              (.fork 1583
                (.fork 1571 (.leaf ⟨100285260012581, 36599884787, 20157629, 20884⟩) (.fork 1579 (.leaf ⟨99879781786702, 36260573131, 19871531, 20624⟩) (.leaf ⟨99478403317871, 35926310969, 19591071, 20371⟩)))
                (.fork 1601 (.fork 1597 (.leaf ⟨99079051529770, 35594695813, 19313729, 20121⟩) (.leaf ⟨98686673164212, 35271355372, 19045287, 19881⟩)) (.fork 1607 (.leaf ⟨98296253779353, 34950545994, 18779794, 19645⟩) (.leaf ⟨97908745396916, 34633334125, 18518327, 19413⟩))))))
          (.fork 1721
            (.fork 1663
              (.fork 1621
                (.fork 1613 (.leaf ⟨97522200216432, 34317509232, 18258616, 19183⟩) (.fork 1619 (.leaf ⟨97137570548992, 34004139156, 18001741, 18957⟩) (.leaf ⟨96755787490813, 33694258438, 17748737, 18735⟩)))
                (.fork 1637 (.fork 1627 (.leaf ⟨96374946379569, 33385723233, 17497423, 18515⟩) (.leaf ⟨95996910000496, 33080607519, 17249880, 18299⟩)) (.fork 1657 (.leaf ⟨95623479705245, 32780892499, 17008072, 18089⟩) (.leaf ⟨95259012440394, 32491327949, 16776668, 17890⟩))))
              (.fork 1693
                (.fork 1667 (.leaf ⟨94897171300655, 32204900810, 16548656, 17695⟩) (.fork 1669 (.leaf ⟨94537065217286, 31920626964, 16323052, 17503⟩) (.leaf ⟨94177822050589, 31637551239, 16098910, 17312⟩)))
                (.fork 1699 (.fork 1697 (.leaf ⟨93828695055447, 31365660028, 15885956, 17133⟩) (.leaf ⟨93481212580403, 31095775633, 15675209, 16956⟩)) (.fork 1709 (.leaf ⟨93134548071678, 30827007883, 15465802, 16781⟩) (.leaf ⟨92791929919832, 30562793716, 15261035, 16610⟩)))))
            (.fork 1777
              (.fork 1741
                (.fork 1723 (.leaf ⟨92454074544349, 30303861095, 15061572, 16445⟩) (.fork 1733 (.leaf ⟨92117003396867, 30045984569, 14863359, 16281⟩) (.leaf ⟨91783812284053, 29792415947, 14669476, 16122⟩)))
                (.fork 1753 (.fork 1747 (.leaf ⟨91453677187405, 29542267657, 14479059, 15966⟩) (.leaf ⟨91125806622251, 29294698009, 14291298, 15813⟩)) (.fork 1759 (.leaf ⟨90800177368233, 29049671746, 14106147, 15663⟩) (.leaf ⟨90476766521378, 28807154210, 13923561, 15515⟩))))
              (.fork 1789
                (.fork 1783 (.leaf ⟨90159876353252, 28571554458, 13747615, 15374⟩) (.fork 1787 (.leaf ⟨89845116035827, 28338333298, 13574072, 15235⟩) (.leaf ⟨89531763744780, 28106745818, 13402236, 15098⟩)))
                (.fork 1811 (.fork 1801 (.leaf ⟨89219111975543, 27876067566, 13231436, 14962⟩) (.leaf ⟨88910613946480, 27649794850, 13064865, 14830⟩)) (.fork 1823 (.leaf ⟨88605514475928, 27427137732, 12901775, 14701⟩) (.leaf ⟨88304419639904, 27208680314, 12742671, 14576⟩)))))))
        (.fork 2053
          (.fork 1949
            (.fork 1879
              (.fork 1867
                (.fork 1847 (.leaf ⟨88005950946230, 26993022779, 12586268, 14454⟩) (.fork 1861 (.leaf ⟨87712632416567, 26782648049, 12434768, 14336⟩) (.leaf ⟨87423711723070, 26576772781, 12287435, 14222⟩)))
                (.fork 1873 (.fork 1871 (.leaf ⟨87136645639715, 26372880295, 12142019, 14110⟩) (.leaf ⟨86850806087299, 26170350201, 11997966, 14000⟩)) (.fork 1877 (.leaf ⟨86565576895369, 25968578389, 11854741, 13891⟩) (.leaf ⟨86281562493229, 25768150898, 11712855, 13783⟩))))
              (.fork 1907
                (.fork 1889 (.leaf ⟨85998152617994, 25568471689, 11571783, 13676⟩) (.fork 1901 (.leaf ⟨85717736303387, 25371849953, 11433536, 13571⟩) (.leaf ⟨85440850054916, 25178783201, 11298527, 13469⟩)))
                (.fork 1931 (.fork 1913 (.leaf ⟨85165703932934, 24987537238, 11165240, 13369⟩) (.leaf ⟨84892281584773, 24798089262, 11033648, 13271⟩)) (.fork 1933 (.leaf ⟨84623934323445, 24613610893, 10906456, 13176⟩) (.leaf ⟨84356142287084, 24429801405, 10779972, 13082⟩)))))
            (.fork 1999
              (.fork 1979
                (.fork 1951 (.leaf ⟨84092730182753, 24250257076, 10657244, 12992⟩) (.fork 1973 (.leaf ⟨83829858064612, 24071357533, 10535192, 12902⟩) (.leaf ⟨83572817126342, 23898029369, 10417952, 12816⟩)))
                (.fork 1993 (.fork 1987 (.leaf ⟨83317332894451, 23726274592, 10302149, 12732⟩) (.leaf ⟨83063902347177, 23556545154, 10188153, 12649⟩)) (.fork 1997 (.leaf ⟨82811995872307, 23388345522, 10075545, 12568⟩) (.leaf ⟨82561097841619, 23221197660, 9963925, 12488⟩))))
              (.fork 2017
                (.fork 2003 (.leaf ⟨82310701795071, 23054635295, 9852904, 12408⟩) (.fork 2011 (.leaf ⟨82061305145463, 22889111632, 9742855, 12329⟩) (.leaf ⟨81813889361654, 22725517101, 9634504, 12252⟩)))
                (.fork 2029 (.fork 2027 (.leaf ⟨81567943795803, 22563379966, 9527458, 12176⟩) (.leaf ⟨81324419594529, 22403554063, 9422407, 12102⟩)) (.fork 2039 (.leaf ⟨81081375421095, 22244279748, 9317913, 12028⟩) (.leaf ⟨80840709996311, 22087262566, 9215355, 11956⟩))))))
          (.fork 2143
            (.fork 2099
              (.fork 2081
                (.fork 2063 (.leaf ⟨80603316564715, 21933287708, 9115353, 11886⟩) (.fork 2069 (.leaf ⟨80368219604833, 21781468646, 9017181, 11817⟩) (.leaf ⟨80134484590841, 21630967339, 8920161, 11750⟩)))
                (.fork 2087 (.fork 2083 (.leaf ⟨79903438148801, 21482948654, 8825213, 11684⟩) (.leaf ⟨79672835333541, 21335427117, 8730754, 11619⟩)) (.fork 2089 (.leaf ⟨79443115894453, 21188787904, 8637088, 11554⟩) (.leaf ⟨79213836267489, 21042639944, 8543904, 11490⟩))))
              (.fork 2129
                (.fork 2111 (.leaf ⟨78986736662035, 20898503260, 8452396, 11427⟩) (.fork 2113 (.leaf ⟨78762212276742, 20756710606, 8362816, 11366⟩) (.leaf ⟨78538112875373, 20615387437, 8273691, 11305⟩)))
                (.fork 2137 (.fork 2131 (.leaf ⟨78317369984200, 20477064412, 8186988, 11246⟩) (.leaf ⟨78097041390416, 20339195380, 8100722, 11188⟩)) (.fork 2141 (.leaf ⟨77877948618435, 20202484682, 8015436, 11131⟩) (.leaf ⟨77659673976121, 20066570861, 7930848, 11074⟩)))))
            (.fork 2221
              (.fork 2179
                (.fork 2153 (.leaf ⟨77441806705005, 19931100763, 7846684, 11018⟩) (.fork 2161 (.leaf ⟨77225959096765, 19797448034, 7763997, 10963⟩) (.leaf ⟨77011707076158, 19665243930, 7682497, 10909⟩)))
                (.fork 2207 (.fork 2203 (.leaf ⟨76800981016070, 19536110720, 7603411, 10857⟩) (.leaf ⟨76594822418281, 19410893259, 7527355, 10807⟩)) (.fork 2213 (.leaf ⟨76389410644441, 19286383012, 7451901, 10758⟩) (.leaf ⟨76185111499508, 19162881941, 7377274, 10709⟩))))
              (.fork 2251
                (.fork 2239 (.fork 2237 (.leaf ⟨75982281838677, 19040681983, 7303687, 10661⟩) (.leaf ⟨75782343938212, 18920948745, 7232000, 10615⟩)) (.fork 2243 (.leaf ⟨75582763189201, 18801588878, 7160656, 10569⟩) (.leaf ⟨75383893838525, 18682892165, 7089868, 10523⟩)))
                (.fork 2269 (.fork 2267 (.leaf ⟨75186435881777, 18565429054, 7020053, 10478⟩) (.leaf ⟨74991755969610, 18450305374, 6952017, 10434⟩)) (.fork 2273 (.leaf ⟨74797419219039, 18335535839, 6884302, 10391⟩) (.leaf ⟨74603766037677, 18221395389, 6817107, 10348⟩))))))))
      (.fork 2713
        (.fork 2477
          (.fork 2381
            (.fork 2339
              (.fork 2297
                (.fork 2287 (.leaf ⟨74411469181983, 18108425368, 6750824, 10306⟩) (.fork 2293 (.leaf ⟨74220180250367, 17996340933, 6685243, 10264⟩) (.leaf ⟨74029891338995, 17885132845, 6620355, 10223⟩)))
                (.fork 2311 (.fork 2309 (.leaf ⟨73840264769521, 17774527951, 6555961, 10182⟩) (.leaf ⟨73652604537761, 17665565445, 6492805, 10142⟩)) (.fork 2333 (.leaf ⟨73465269082959, 17556932031, 6429941, 10103⟩) (.leaf ⟨73281450869994, 17451156605, 6369172, 10065⟩))))
              (.fork 2351
                (.fork 2341 (.leaf ⟨73098574742585, 17346191483, 6309032, 10028⟩) (.fork 2347 (.leaf ⟨72916011056963, 17241539139, 6249166, 9991⟩) (.leaf ⟨72734379841335, 17137685875, 6189918, 9954⟩)))
                (.fork 2371 (.fork 2357 (.leaf ⟨72553366319996, 17034382713, 6131110, 9918⟩) (.leaf ⟨72373273432416, 16931865039, 6072906, 9882⟩)) (.fork 2377 (.leaf ⟨72195301525869, 16831064378, 6015956, 9847⟩) (.leaf ⟨72018227175184, 16731023518, 5959586, 9813⟩)))))
            (.fork 2423
              (.fork 2393
                (.fork 2383 (.leaf ⟨71841747438588, 16631505766, 5903630, 9779⟩) (.fork 2389 (.leaf ⟨71665563902047, 16532279323, 5847925, 9745⟩) (.leaf ⟨71490264443567, 16433797211, 5792785, 9712⟩)))
                (.fork 2411 (.fork 2399 (.leaf ⟨71315550688923, 16335827587, 5738047, 9679⟩) (.leaf ⟨71141709986303, 16238589855, 5683862, 9646⟩)) (.fork 2417 (.leaf ⟨70969595839765, 16142734561, 5630675, 9614⟩) (.leaf ⟨70798335356225, 16047589886, 5578021, 9582⟩))))
              (.fork 2447
                (.fork 2437 (.leaf ⟨70627922200317, 15953148814, 5525894, 9551⟩) (.fork 2441 (.leaf ⟨70459461816466, 15860246504, 5474860, 9521⟩) (.leaf ⟨70291553224254, 15767817922, 5424191, 9491⟩)))
                (.fork 2467 (.fork 2459 (.leaf ⟨70124467236060, 15676066015, 5374024, 9461⟩) (.leaf ⟨69959008396360, 15585592676, 5324762, 9432⟩)) (.fork 2473 (.leaf ⟨69794621162139, 15495976350, 5276118, 9403⟩) (.leaf ⟨69631030821569, 15407009036, 5227951, 9375⟩))))))
          (.fork 2621
            (.fork 2551
              (.fork 2531
                (.fork 2503 (.leaf ⟨69467968537412, 15318488685, 5180123, 9347⟩) (.fork 2521 (.leaf ⟨69308276984497, 15232519476, 5134034, 9320⟩) (.leaf ⟨69150858167502, 15148272815, 5089122, 9294⟩)))
                (.fork 2543 (.fork 2539 (.leaf ⟨68994681088236, 15064984490, 5044877, 9268⟩) (.leaf ⟨68839486855929, 14982461878, 5001170, 9243⟩)) (.fork 2549 (.leaf ⟨68684780583549, 14900342554, 4957762, 9218⟩) (.leaf ⟨68530801935413, 14818799553, 4914765, 9193⟩))))
              (.fork 2591
                (.fork 2557 (.leaf ⟨68377064704021, 14737479024, 4871948, 9168⟩) (.fork 2579 (.leaf ⟨68224048279127, 14656727497, 4829536, 9144⟩) (.leaf ⟨68073631838400, 14577895570, 4788400, 9121⟩)))
                (.fork 2609 (.fork 2593 (.leaf ⟨67924605743526, 14500104604, 4747967, 9098⟩) (.leaf ⟨67775809516294, 14422522266, 4707700, 9075⟩)) (.fork 2617 (.leaf ⟨67628833083130, 14346279898, 4668322, 9053⟩) (.leaf ⟨67482754063985, 14270717057, 4629408, 9031⟩)))))
            (.fork 2677
              (.fork 2657
                (.fork 2633 (.leaf ⟨67337120683403, 14195512174, 4590752, 9009⟩) (.fork 2647 (.leaf ⟨67192812009301, 14121284182, 4552746, 8988⟩) (.leaf ⟨67050026104690, 14048167311, 4515471, 8967⟩)))
                (.fork 2663 (.fork 2659 (.leaf ⟨66908313189567, 13975841737, 4478722, 8947⟩) (.leaf ⟨66766813436635, 13903705111, 4442120, 8927⟩)) (.fork 2671 (.leaf ⟨66625738547824, 13831904666, 4405757, 8907⟩) (.leaf ⟨66485507646983, 13760730972, 4369813, 8887⟩))))
              (.fork 2693
                (.fork 2687 (.fork 2683 (.leaf ⟨66345904781586, 13690032275, 4334193, 8867⟩) (.leaf ⟨66206925742000, 13619804347, 4298893, 8848⟩)) (.fork 2689 (.leaf ⟨66068360272567, 13549900768, 4263821, 8829⟩) (.leaf ⟨65930000905867, 13480177801, 4228888, 8810⟩)))
                (.fork 2707 (.fork 2699 (.leaf ⟨65792052348458, 13410776194, 4194180, 8791⟩) (.leaf ⟨65654716573448, 13341834080, 4159782, 8772⟩)) (.fork 2711 (.leaf ⟨65518191504283, 13273485847, 4125776, 8753⟩) (.leaf ⟨65382069108022, 13205450536, 4091988, 8735⟩)))))))
        (.fork 2939
          (.fork 2819
            (.fork 2767
              (.fork 2731
                (.fork 2719 (.leaf ⟨65246147389726, 13137589486, 4058333, 8717⟩) (.fork 2729 (.leaf ⟨65110825013161, 13070174468, 4024977, 8699⟩) (.leaf ⟨64976492754707, 13003470000, 3992080, 8681⟩)))
                (.fork 2749 (.fork 2741 (.leaf ⟨64842357229961, 12936935252, 3959311, 8663⟩) (.leaf ⟨64709198849754, 12871098701, 3926991, 8646⟩)) (.fork 2753 (.leaf ⟨64576814521455, 12805820594, 3895034, 8629⟩) (.leaf ⟨64444814699271, 12740836775, 3863279, 8612⟩))))
              (.fork 2791
                (.fork 2777 (.leaf ⟨64314147496100, 12676783512, 3832109, 8595⟩) (.fork 2789 (.leaf ⟨64184419851613, 12613393460, 3801361, 8579⟩) (.leaf ⟨64055806358271, 12550780354, 3771101, 8563⟩)))
                (.fork 2801 (.fork 2797 (.leaf ⟨63927377174427, 12488323005, 3740956, 8547⟩) (.leaf ⟨63799498515412, 12426264473, 3711071, 8531⟩)) (.fork 2803 (.leaf ⟨63671984914149, 12364480793, 3681371, 8515⟩) (.leaf ⟨63544653263949, 12302850179, 3651784, 8499⟩)))))
            (.fork 2879
              (.fork 2843
                (.fork 2833 (.leaf ⟨63418763193406, 12242204138, 3622802, 8484⟩) (.fork 2837 (.leaf ⟨63294114519120, 12182405896, 3594341, 8469⟩) (.leaf ⟨63169817168696, 12122869020, 3566054, 8454⟩)))
                (.fork 2857 (.fork 2851 (.leaf ⟨63046044017949, 12063706031, 3538007, 8439⟩) (.leaf ⟨62922964652387, 12005026553, 3510263, 8425⟩)) (.fork 2861 (.leaf ⟨62800401808509, 11946713743, 3482753, 8411⟩) (.leaf ⟨62678181513123, 11888653657, 3455410, 8397⟩))))
              (.fork 2903
                (.fork 2887 (.leaf ⟨62557485002954, 11831610547, 3428678, 8383⟩) (.fork 2897 (.leaf ⟨62437456606313, 11775027642, 3402231, 8369⟩) (.leaf ⟨62318255575543, 11719005831, 3376127, 8356⟩)))
                (.fork 2917 (.fork 2909 (.leaf ⟨62199546870302, 11663328355, 3350239, 8343⟩) (.leaf ⟨62081327446764, 11607992388, 3324565, 8330⟩)) (.fork 2927 (.leaf ⟨61963755702611, 11553098173, 3299163, 8317⟩) (.leaf ⟨61846986096631, 11498742626, 3274086, 8304⟩))))))
          (.fork 3061
            (.fork 3001
              (.fork 2963
                (.fork 2953 (.leaf ⟨61731168264615, 11445018646, 3249386, 8291⟩) (.fork 2957 (.leaf ⟨61616446198812, 11392014488, 3225112, 8279⟩) (.leaf ⟨61502034362807, 11339232305, 3200980, 8267⟩)))
                (.fork 2971 (.fork 2969 (.leaf ⟨61388085510841, 11286767785, 3177044, 8255⟩) (.leaf ⟨61274596838291, 11234618375, 3153302, 8243⟩)) (.fork 2999 (.leaf ⟨61161260948113, 11182590589, 3129644, 8231⟩) (.leaf ⟨61050031849283, 11131904496, 3106754, 8219⟩))))
              (.fork 3023
                (.fork 3011 (.leaf ⟨60938950994129, 11081335349, 3083945, 8208⟩) (.fork 3019 (.leaf ⟨60828606881720, 11031248170, 3061420, 8197⟩) (.leaf ⟨60718846901373, 10981546911, 3039124, 8186⟩)))
                (.fork 3041 (.fork 3037 (.leaf ⟨60609377255205, 10932049114, 3016956, 8175⟩) (.leaf ⟨60500914729027, 10883195751, 2995159, 8164⟩)) (.fork 3049 (.leaf ⟨60392737407602, 10834541152, 2973486, 8153⟩) (.leaf ⟨60285127119610, 10786257671, 2952031, 8142⟩)))))
            (.fork 3121
              (.fork 3083
                (.fork 3067 (.leaf ⟨60178359053046, 10738512272, 2930885, 8132⟩) (.fork 3079 (.leaf ⟨60072008399846, 10691044185, 2909905, 8122⟩) (.leaf ⟨59966485252042, 10644101912, 2889225, 8112⟩)))
                (.fork 3109 (.fork 3089 (.leaf ⟨59861235801439, 10597347942, 2868661, 8102⟩) (.leaf ⟨59756394898863, 10550863551, 2848257, 8092⟩)) (.fork 3119 (.leaf ⟨59652898753771, 10505212518, 2828317, 8082⟩) (.leaf ⟨59550065310988, 10459981077, 2808616, 8072⟩))))
              (.fork 3169
                (.fork 3163 (.fork 3137 (.leaf ⟨59447363653136, 10414849823, 2788982, 8062⟩) (.leaf ⟨59345707142127, 10370364772, 2769707, 8053⟩)) (.fork 3167 (.leaf ⟨59245715276411, 10326890374, 2750984, 8044⟩) (.leaf ⟨59145975885414, 10283585507, 2732363, 8035⟩)))
                (.fork 3187 (.fork 3181 (.leaf ⟨59046362378304, 10240375016, 2713804, 8026⟩) (.leaf ⟨58947499144806, 10197627306, 2695501, 8017⟩)) (.fork 3191 (.leaf ⟨58849007878299, 10155118173, 2677336, 8008⟩) (.leaf ⟨58750763427972, 10112773548, 2659269, 7999⟩)))))))))

private def momentRows80000 : ℕ → MomentRow := cachedMomentRow 80000 3203 momentLookup80000



section

private def checkStoredMomentRows (test : ℕ → Bool) (tree : MomentIndex) (ending : MomentRow) :
    ℕ → ℕ → MomentRow → Bool
  | 0, _, row => decide (row = ending)
  | n+1, p, row =>
    withMomentRow (if test p then updateMomentRow p row else row) fun next ↦
      decide (tree.row p = next) && checkStoredMomentRows test tree ending n (p-1) next

private theorem checkStoredMomentRows_valid (test : ℕ → Bool) (tree : MomentIndex)
    {limit n p : ℕ} {row ending : MomentRow} (hp : p ≤ limit) (hn : n ≤ p)
    (htest : ∀ q ≤ limit, test q = true ↔ q.Prime)
    (initial : row = momentRowAt limit (limit-p))
    (checked : checkStoredMomentRows test tree ending n p row = true) :
    ending = momentRowAt limit (limit-p+n) ∧
      ∀ q : ℕ, p-n < q → q ≤ p → tree.row q = momentRowAt limit (limit+1-q) := by
  induction n generalizing p row with
  | zero =>
    have he : row = ending := of_decide_eq_true checked
    refine ⟨?_, fun q hq hq' ↦ (by omega : False).elim⟩
    simpa only [Nat.add_zero] using he.symm.trans initial
  | succ n ih =>
    let next := if test p then updateMomentRow p row else row
    have heq : next = momentRowAt limit (limit-p+1) := by
      rw [momentRowAt, show limit-(limit-p) = p by omega, ← initial]
      by_cases prime : p.Prime
      · simp [next, prime, (htest p hp).2 prime]
      · have hb : test p = false := Bool.eq_false_iff.mpr (fun he ↦ prime ((htest p hp).1 he))
        simp [next, prime, hb]
    simp only [checkStoredMomentRows, withMomentRow_spec, Bool.and_eq_true, decide_eq_true_eq] at checked
    have heq' : next = momentRowAt limit (limit-(p-1)) := by
      rw [heq, show limit-p+1 = limit-(p-1) by omega]
    obtain ⟨hending, hrows⟩ := ih (p := p-1) (row := next) (by omega) (by omega) heq' checked.2
    refine ⟨?_, fun q hq hq' ↦ ?_⟩
    · simpa only [show limit-(p-1)+n = limit-p+(n+1) by omega] using hending
    · by_cases he : q = p
      · subst q
        simpa only [show limit-p+1 = limit+1-p by omega] using checked.1.trans heq
      · exact hrows q (by omega) (by omega)

end


set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom3203 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨60392737407602, 10834541152, 2973486, 8153⟩
      160 3203 ⟨58653253865940, 10070879257, 2641450, 7990⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom3043 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨62557485002954, 11831610547, 3428678, 8383⟩
      160 3043 ⟨60392737407602, 10834541152, 2973486, 8153⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom2883 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨65110825013161, 13070174468, 4024977, 8699⟩
      160 2883 ⟨62557485002954, 11831610547, 3428678, 8383⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom2723 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨68224048279127, 14656727497, 4829536, 9144⟩
      160 2723 ⟨65110825013161, 13070174468, 4024977, 8699⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom2563 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨71141709986303, 16238589855, 5683862, 9646⟩
      160 2563 ⟨68224048279127, 14656727497, 4829536, 9144⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom2403 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨75383893838525, 18682892165, 7089868, 10523⟩
      160 2403 ⟨71141709986303, 16238589855, 5683862, 9646⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom2243 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨79672835333541, 21335427117, 8730754, 11619⟩
      160 2243 ⟨75383893838525, 18682892165, 7089868, 10523⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom2083 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨84892281584773, 24798089262, 11033648, 13271⟩
      160 2083 ⟨79672835333541, 21335427117, 8730754, 11619⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom1923 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨90476766521378, 28807154210, 13923561, 15515⟩
      160 1923 ⟨84892281584773, 24798089262, 11033648, 13271⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom1763 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨98296253779353, 34950545994, 18779794, 19645⟩
      160 1763 ⟨90476766521378, 28807154210, 13923561, 15515⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom1603 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨108723323645868, 43991006895, 26695254, 27114⟩
      160 1603 ⟨98296253779353, 34950545994, 18779794, 19645⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom1443 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨119598803001877, 54510416072, 36997793, 37992⟩
      160 1443 ⟨108723323645868, 43991006895, 26695254, 27114⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom1283 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨133297491611467, 69331927137, 53272218, 57273⟩
      160 1283 ⟨119598803001877, 54510416072, 36997793, 37992⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom1123 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨157290634948988, 99417299194, 91708682, 110377⟩
      160 1123 ⟨133297491611467, 69331927137, 53272218, 57273⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom963 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨187500430657711, 144582654506, 160765445, 224767⟩
      160 963 ⟨157290634948988, 99417299194, 91708682, 110377⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom803 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨230676052611406, 223456715645, 308629805, 525544⟩
      160 803 ⟨187500430657711, 144582654506, 160765445, 224767⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom643 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨309946417874825, 408986457234, 757672870, 1711951⟩
      160 643 ⟨230676052611406, 223456715645, 308629805, 525544⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom483 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨474606488871442, 959881485447, 2680794456, 9094557⟩
      160 483 ⟨309946417874825, 408986457234, 757672870, 1711951⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom323 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨1011793992566190, 4242725081263, 24184361848, 167450491⟩
      160 323 ⟨474606488871442, 959881485447, 2680794456, 9094557⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom163 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨110653166181280650, 29881526977586050, 10180174283867363, 4044092921727186⟩
      160 163 ⟨1011793992566190, 4242725081263, 24184361848, 167450491⟩ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkedStoredRowsFrom3 :
    checkStoredMomentRows testPrime80000 momentLookup80000 ⟨943643040817241138, 1544004253528539592, 3080818662906426746, 6988821107480883360⟩
      3 3 ⟨110653166181280650, 29881526977586050, 10180174283867363, 4044092921727186⟩ = true := by
  decide +kernel


section

private theorem stitchMomentRanges (tree : MomentIndex) (limit low middle high : ℕ)
    (upper : ∀ q : ℕ, middle < q → q ≤ high → tree.row q = momentRowAt limit (limit+1-q))
    (lower : ∀ q : ℕ, low < q → q ≤ middle → tree.row q = momentRowAt limit (limit+1-q)) :
    ∀ q : ℕ, low < q → q ≤ high → tree.row q = momentRowAt limit (limit+1-q) := by
  intro q hlow hhigh
  by_cases hm : q ≤ middle
  · exact lower q hlow hm
  · exact upper q (by omega) hhigh

private theorem firstStoredMoment_at3204 : firstStoredMoment = momentRowAt 80000 (80000-3203) := by
  rw [← momentCheckpoints80000_exact, eagerMomentBlock_spec]
  have h := (momentRowAt_block 80000 80000 (80000-3203) checkerTestPrime le_rfl
    (fun p hp ↦ checkerTestPrime_valid hp)).symm
  rw [Nat.sub_self, Nat.zero_add] at h
  exact h

set_option maxRecDepth 150000 in
private theorem momentRows80000_valid (p : ℕ) (hp : 0 < p) (_ : p ≤ 80000+1) :
    momentRows80000 p = momentRowAt 80000 (80000+1-p) := by
  unfold momentRows80000 cachedMomentRow
  split
  · rename_i hcap
    have htest (r : ℕ) (hr : r ≤ 80000) := checkerTestPrime_valid hr
    have block3203 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 3203) (by decide) (by decide) htest
      firstStoredMoment_at3204 checkedStoredRowsFrom3203
    have block3043 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 3043) (by decide) (by decide) htest
      block3203.1 checkedStoredRowsFrom3043
    have block2883 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 2883) (by decide) (by decide) htest
      block3043.1 checkedStoredRowsFrom2883
    have block2723 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 2723) (by decide) (by decide) htest
      block2883.1 checkedStoredRowsFrom2723
    have block2563 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 2563) (by decide) (by decide) htest
      block2723.1 checkedStoredRowsFrom2563
    have block2403 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 2403) (by decide) (by decide) htest
      block2563.1 checkedStoredRowsFrom2403
    have block2243 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 2243) (by decide) (by decide) htest
      block2403.1 checkedStoredRowsFrom2243
    have block2083 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 2083) (by decide) (by decide) htest
      block2243.1 checkedStoredRowsFrom2083
    have block1923 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 1923) (by decide) (by decide) htest
      block2083.1 checkedStoredRowsFrom1923
    have block1763 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 1763) (by decide) (by decide) htest
      block1923.1 checkedStoredRowsFrom1763
    have block1603 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 1603) (by decide) (by decide) htest
      block1763.1 checkedStoredRowsFrom1603
    have block1443 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 1443) (by decide) (by decide) htest
      block1603.1 checkedStoredRowsFrom1443
    have block1283 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 1283) (by decide) (by decide) htest
      block1443.1 checkedStoredRowsFrom1283
    have block1123 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 1123) (by decide) (by decide) htest
      block1283.1 checkedStoredRowsFrom1123
    have block963 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 963) (by decide) (by decide) htest
      block1123.1 checkedStoredRowsFrom963
    have block803 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 803) (by decide) (by decide) htest
      block963.1 checkedStoredRowsFrom803
    have block643 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 643) (by decide) (by decide) htest
      block803.1 checkedStoredRowsFrom643
    have block483 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 483) (by decide) (by decide) htest
      block643.1 checkedStoredRowsFrom483
    have block323 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 323) (by decide) (by decide) htest
      block483.1 checkedStoredRowsFrom323
    have block163 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 160) (p := 163) (by decide) (by decide) htest
      block323.1 checkedStoredRowsFrom163
    have block3 := checkStoredMomentRows_valid checkerTestPrime momentLookup80000
      (limit := 80000) (n := 3) (p := 3) (by decide) (by decide) htest
      block163.1 checkedStoredRowsFrom3
    have through3 := block3.2
    have through163 := stitchMomentRanges momentLookup80000 80000 0 3 163
      block163.2 through3
    have through323 := stitchMomentRanges momentLookup80000 80000 0 163 323
      block323.2 through163
    have through483 := stitchMomentRanges momentLookup80000 80000 0 323 483
      block483.2 through323
    have through643 := stitchMomentRanges momentLookup80000 80000 0 483 643
      block643.2 through483
    have through803 := stitchMomentRanges momentLookup80000 80000 0 643 803
      block803.2 through643
    have through963 := stitchMomentRanges momentLookup80000 80000 0 803 963
      block963.2 through803
    have through1123 := stitchMomentRanges momentLookup80000 80000 0 963 1123
      block1123.2 through963
    have through1283 := stitchMomentRanges momentLookup80000 80000 0 1123 1283
      block1283.2 through1123
    have through1443 := stitchMomentRanges momentLookup80000 80000 0 1283 1443
      block1443.2 through1283
    have through1603 := stitchMomentRanges momentLookup80000 80000 0 1443 1603
      block1603.2 through1443
    have through1763 := stitchMomentRanges momentLookup80000 80000 0 1603 1763
      block1763.2 through1603
    have through1923 := stitchMomentRanges momentLookup80000 80000 0 1763 1923
      block1923.2 through1763
    have through2083 := stitchMomentRanges momentLookup80000 80000 0 1923 2083
      block2083.2 through1923
    have through2243 := stitchMomentRanges momentLookup80000 80000 0 2083 2243
      block2243.2 through2083
    have through2403 := stitchMomentRanges momentLookup80000 80000 0 2243 2403
      block2403.2 through2243
    have through2563 := stitchMomentRanges momentLookup80000 80000 0 2403 2563
      block2563.2 through2403
    have through2723 := stitchMomentRanges momentLookup80000 80000 0 2563 2723
      block2723.2 through2563
    have through2883 := stitchMomentRanges momentLookup80000 80000 0 2723 2883
      block2883.2 through2723
    have through3043 := stitchMomentRanges momentLookup80000 80000 0 2883 3043
      block3043.2 through2883
    have through3203 := stitchMomentRanges momentLookup80000 80000 0 3043 3203
      block3203.2 through3043
    exact through3203 p hp hcap
  · rfl

end


section

private theorem ceilQuotient_le_iff {n d k : ℕ} (hd : 0 < d) :
    ceilingQuotient n d ≤ k ↔ n ≤ k*d := by
  constructor
  · intro h
    exact (le_ceilingQuotient_mul n d hd).trans (Nat.mul_le_mul_right d h)
  · intro h
    unfold ceilingQuotient
    have hl : n+(d-1) < (k+1)*d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 hl)

private theorem ceilQuotient_mono {a b d : ℕ} (hd : 0 < d) (h : a ≤ b) :
    ceilingQuotient a d ≤ ceilingQuotient b d :=
  (ceilQuotient_le_iff hd).2 (h.trans (le_ceilingQuotient_mul b d hd))

private theorem ceilQuotient_min {a b d : ℕ} (hd : 0 < d) :
    ceilingQuotient (min a b) d = min (ceilingQuotient a d) (ceilingQuotient b d) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (ceilQuotient_mono hd h)]
  · rw [min_eq_right h, min_eq_right (ceilQuotient_mono hd h)]

private theorem ceilQuotient_add_multiple {n d k : ℕ} (hd : 0 < d) :
    ceilingQuotient (n+k*d) d = ceilingQuotient n d + k := by
  unfold ceilingQuotient
  have heq : n+k*d+(d-1) = n+(d-1)+k*d := by omega
  rw [heq, Nat.add_mul_div_right _ _ hd]

private theorem ceilQuotient_nested {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ceilingQuotient (ceilingQuotient n a) b = ceilingQuotient n (a*b) := by
  have h (c : ℕ) : ceilingQuotient (ceilingQuotient n a) b ≤ c ↔
      ceilingQuotient n (a*b) ≤ c := by
    rw [ceilQuotient_le_iff hb, ceilQuotient_le_iff ha, ceilQuotient_le_iff (Nat.mul_pos ha hb)]
    simp only [Nat.mul_assoc, Nat.mul_comm b a]
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

private structure WheelLine where
  prime : ℕ
  density : ℕ
  correction : ℕ

private def Wheel.line (start : ℕ) (wheel : Wheel) : WheelLine :=
  ⟨wheel.lastPrime, ceilingQuotient (momentScale*wheel.residues) wheel.modulus,
    ceilingQuotient (momentScale*wheel.discrepancy) (wheel.discrepancyDen*start)⟩

private def WheelLine.weight (a : ℕ) (line : WheelLine) : ℕ := line.density + line.correction*a

private def fastUniformRate (lines : List WheelLine) (a p : ℕ) : ℕ :=
  ceilingQuotient ((lines.filter (fun line ↦ decide (line.prime < p))).foldl
    (fun best line ↦ min best (line.weight a)) momentScale) a

private theorem wheelLine_rate {a : ℕ} (start : ℕ) (wheel : Wheel) (ha : 0 < a)
    (hw : wheel.valid) :
    ceilingQuotient ((wheel.line start).weight a) a = uniformWheelRate wheel start a := by
  unfold WheelLine.weight Wheel.line uniformWheelRate
  dsimp only
  rw [ceilQuotient_add_multiple ha, ceilQuotient_nested hw.1 ha]

private theorem fastUniformRate_eq {a : ℕ} (start p : ℕ) (ha : 0 < a) :
    fastUniformRate (roughWheels.map (Wheel.line start)) a p = bestUniformRate start a p := by
  have hf : (roughWheels.map (Wheel.line start)).filter (fun line ↦ decide (line.prime < p)) =
      (roughWheels.filter (fun wheel ↦ decide (wheel.lastPrime < p))).map (Wheel.line start) := by
    rw [List.filter_map]
    rfl
  have hh (ws : List Wheel) (startWeight : ℕ) (hv : ∀ w ∈ ws, w.valid) :
      ceilingQuotient ((ws.map (Wheel.line start)).foldl
        (fun best line ↦ min best (line.weight a)) startWeight) a =
      ws.foldl (fun best wheel ↦ min best (uniformWheelRate wheel start a))
        (ceilingQuotient startWeight a) := by
    induction ws generalizing startWeight with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih _ (fun wheel hm ↦ hv wheel (List.mem_cons_of_mem _ hm)), ceilQuotient_min ha,
        wheelLine_rate start w ha (hv w List.mem_cons_self)]
  unfold fastUniformRate bestUniformRate
  rw [hf]
  exact hh _ _ (fun w h ↦ roughWheels_valid w (List.mem_filter.1 h).1)

end


section

private theorem fastUniformRate_eq_all (start a p : ℕ) :
    fastUniformRate (roughWheels.map (Wheel.line start)) a p = bestUniformRate start a p := by
  by_cases ha : a = 0
  · subst a
    unfold fastUniformRate bestUniformRate ceilingQuotient
    simp only [Nat.div_zero]
    generalize (roughWheels.filter (fun wheel ↦ decide (wheel.lastPrime < p))) = wheels
    induction wheels with
    | nil => rfl
    | cons wheel wheels ih => simpa only [List.foldl_cons, Nat.zero_min] using ih
  · exact fastUniformRate_eq start p (Nat.pos_of_ne_zero ha)

private def fastRoundedParams (rows : ℕ → MomentRow) (limit start smoothLimit threshold : ℕ) :
    ClassBounds :=
  let lines := roughWheels.map (Wheel.line start)
  let rate := fastUniformRate lines
  { rich := rate
    deficient := fun a p sigma ↦ min (rate a p)
      (ceilingQuotient (exactProbability rows limit a p sigma) a)
    remainder := fun a p sigma e ↦ min (rate (a*p^e) p)
      (ceilingQuotient (saturatedProbability rows limit a p sigma) (a*p^e))
    stop := fun a p sigma ↦ decide (exactProbability rows limit a p sigma ≤ threshold)
    smoothLimit := smoothLimit
    exponentFuel := 32 }

private theorem fastRoundedParams_eq (rows : ℕ → MomentRow) (limit start smoothLimit threshold : ℕ) :
    fastRoundedParams rows limit start smoothLimit threshold =
      roundedClassParams rows limit start smoothLimit threshold := by
  have h : fastUniformRate (roughWheels.map (Wheel.line start)) = bestUniformRate start := by
    funext a p
    exact fastUniformRate_eq_all start a p
  unfold fastRoundedParams roundedClassParams
  dsimp only
  rw [h]

private def eagerPowerBound (rich child remainder : ℕ → ℕ) (a p sigma smoothLimit : ℕ) :
    ℕ → ℕ → ℕ
  | 0, e => remainder e
  | fuel+1, e =>
    let d := a*p^e
    if 2*d ≤ sigma * geometric p (e+1) then rich d
    else withNat (child e) fun next ↦
      if smoothLimit < d*p then next + remainder (e+1)
      else next + eagerPowerBound rich child remainder a p sigma smoothLimit fuel (e+1)

private theorem eagerPowerBound_eq (rich child remainder : ℕ → ℕ) (a p sigma smoothLimit fuel e : ℕ) :
    eagerPowerBound rich child remainder a p sigma smoothLimit fuel e =
      primePowerBound rich child remainder a p sigma smoothLimit fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [eagerPowerBound, primePowerBound]
    simp only [withNat_spec, ih]

private def eagerCoverClasses (params : ClassBounds) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], p, a, sigma => params.deficient a p sigma
  | q::rest, p, a, sigma =>
    if 2*a ≤ sigma then params.rich a p
    else if params.stop a p sigma then params.deficient a p sigma
    else eagerPowerBound (fun d ↦ params.rich d p)
      (fun e ↦ withNat (a*p^e) fun factor ↦
        withNat (sigma*geometric p (e+1)) fun sig ↦ eagerCoverClasses params rest q factor sig)
      (params.remainder a p sigma) a p sigma params.smoothLimit params.exponentFuel 0

private theorem eagerCoverClasses_eq (params : ClassBounds) (rest : List ℕ) (p a sigma : ℕ) :
    eagerCoverClasses params rest p a sigma = coverClasses params rest p a sigma := by
  induction rest generalizing p a sigma with
  | nil => rfl
  | cons q rest ih =>
    rw [eagerCoverClasses, coverClasses]
    simp only [eagerPowerBound_eq, withNat_spec, ih]

end



section

open Finset

/-- The uniform estimate at an integer endpoint. Taking the floor is sound for a count. -/
private def Wheel.roughUpper (wheel : Wheel) (y : ℕ) : ℕ :=
  (wheel.residues*y*wheel.discrepancyDen + wheel.discrepancy*wheel.modulus) /
    (wheel.modulus*wheel.discrepancyDen)

private theorem Wheel.roughUpper_valid {wheel : Wheel} (hw : wheel.valid) (y : ℕ) :
    roughCount wheel.modulus y ≤ wheel.roughUpper y := by
  have hwq : (0 : ℚ) < wheel.modulus := by exact_mod_cast hw.1
  have hdq : (0 : ℚ) < wheel.discrepancyDen := by exact_mod_cast hw.2.1
  have hpos : 0 < wheel.modulus*wheel.discrepancyDen := Nat.mul_pos hw.1 hw.2.1
  unfold Wheel.roughUpper
  apply (Nat.le_div_iff_mul_le hpos).2
  have hb := Wheel.count_le hw y
  unfold Wheel.density Wheel.error at hb
  have heq :
      (wheel.residues : ℚ) / wheel.modulus * y + (wheel.discrepancy : ℚ) / wheel.discrepancyDen =
        ((wheel.residues : ℚ)*y*wheel.discrepancyDen + wheel.discrepancy*wheel.modulus) /
          ((wheel.modulus : ℚ)*wheel.discrepancyDen) := by
    field_simp
  rw [heq] at hb
  exact_mod_cast (le_div_iff₀ (mul_pos hwq hdq)).1 hb

/-- Two possible floor quotients admit a sharper bound by splitting at their transition. -/
private def bandWheelRate (rankUpper : Wheel → ℕ → ℕ) (wheel : Wheel) (start stop a : ℕ) : ℕ :=
  let first := start/a
  let last := stop/a
  let mono := ceilingQuotient (momentScale * rankUpper wheel last) start
  let simple := min mono (uniformWheelRate wheel start a)
  if last = first + 1 then
    min simple (max (ceilingQuotient (momentScale * rankUpper wheel first) start)
      (ceilingQuotient (momentScale * rankUpper wheel last) (a*last)))
  else simple

private theorem roughCount_mono (wheel : ℕ) : Monotone (roughCount wheel) := by
  intro x y hxy
  apply card_le_card
  intro m hm
  obtain ⟨hb, hc⟩ := mem_filter.1 hm
  have hi := mem_Icc.1 hb
  exact mem_filter.2 ⟨mem_Icc.2 ⟨hi.1, hi.2.trans hxy⟩, hc⟩

private theorem mul_count_le_rate {c m d x : ℕ} (hm : c ≤ m) (hd : 0 < d) (hx : d ≤ x) :
    momentScale*c ≤ x*ceilingQuotient (momentScale*m) d := calc
  _ ≤ momentScale*m := Nat.mul_le_mul_left _ hm
  _ ≤ ceilingQuotient (momentScale*m) d * d := le_ceilingQuotient_mul _ _ hd
  _ ≤ ceilingQuotient (momentScale*m) d * x := Nat.mul_le_mul_left _ hx
  _ = _ := Nat.mul_comm _ _

private theorem bandWheelRate_valid (rankUpper : Wheel → ℕ → ℕ) (wheel : Wheel)
    (hw : wheel.valid) (hrank : ∀ y, roughCount wheel.modulus y ≤ rankUpper wheel y)
    {a p x start stop : ℕ} (hp : wheel.lastPrime < p) (ha : 0 < a) (hstart : 0 < start)
    (hx : start ≤ x) (hstop : x ≤ stop) :
    momentScale*classCount a p x ≤ x*bandWheelRate rankUpper wheel start stop a := by
  let first := start/a
  let last := stop/a
  have hfirst : first ≤ x/a := Nat.div_le_div_right hx
  have hlast : x/a ≤ last := Nat.div_le_div_right hstop
  have hc := classCount_le_wheel wheel hw hp (a := a) (x := x)
  have he : momentScale*classCount a p x ≤
      x*ceilingQuotient (momentScale*rankUpper wheel last) start :=
    mul_count_le_rate ((hc.trans (roughCount_mono wheel.modulus hlast)).trans (hrank last)) hstart hx
  have hu := uniformWheelRate_valid wheel hw hp ha hstart hx
  have hsimple : momentScale*classCount a p x ≤ x*
      min (ceilingQuotient (momentScale*rankUpper wheel last) start)
        (uniformWheelRate wheel start a) := by
    rw [mul_min]
    exact le_min he hu
  unfold bandWheelRate
  change _ ≤ x * (if last = first+1 then min _ _ else _)
  split
  · rename_i hcases
    change last = first+1 at hcases
    rw [mul_min]
    refine le_min hsimple ?_
    rcases (show x/a = first ∨ x/a = last by omega) with hf | hl
    · have hrough : roughCount wheel.modulus (x/a) ≤ rankUpper wheel first :=
        by simpa only [hf] using hrank first
      have hbound := mul_count_le_rate (hc.trans hrough) hstart hx
      exact hbound.trans (Nat.mul_le_mul_left x (le_max_left _ _))
    · have hpos : 0 < a*last := Nat.mul_pos ha (by rw [hcases]; exact Nat.succ_pos _)
      have hax : a*last ≤ x := by rw [← hl, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      have hrough : roughCount wheel.modulus (x/a) ≤ rankUpper wheel last :=
        by simpa only [hl] using hrank last
      have hbound := mul_count_le_rate (hc.trans hrough) hpos hax
      exact hbound.trans (Nat.mul_le_mul_left x (le_max_right _ _))
  · exact hsimple

/-- The count is zero until the known probability bound admits one cofactor. -/
private def bandRiskRate (prob a stop : ℕ) : ℕ :=
  if (stop/a)*prob < momentScale then 0 else ceilingQuotient prob a

private theorem bandRiskRate_valid {a c prob x stop : ℕ} (ha : 0 < a) (hx : x ≤ stop)
    (hc : (c : ℚ) ≤ ((x/a : ℕ) : ℚ) * (prob : ℚ) / momentScale) :
    momentScale*c ≤ x*bandRiskRate prob a stop := by
  unfold bandRiskRate
  split
  · rename_i hsmall
    have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
    have hnat : c*momentScale ≤ (x/a)*prob := by exact_mod_cast (le_div_iff₀ hscale).1 hc
    have hlt : c*momentScale < momentScale := hnat.trans_lt
      ((Nat.mul_le_mul_right prob (Nat.div_le_div_right hx)).trans_lt hsmall)
    have hc₀ : c = 0 := by
      by_contra hn
      have hge : 1*momentScale ≤ c*momentScale :=
        Nat.mul_le_mul_right momentScale (Nat.pos_of_ne_zero hn)
      exact (not_le_of_gt hlt) (by simpa using hge)
    simp [hc₀]
  · exact integralClassBound ha hc

end


section

open Finset

private theorem bestBandRate_valid (rankUpper : Wheel → ℕ → ℕ)
    (hrank : ∀ w ∈ roughWheels, ∀ y, roughCount w.modulus y ≤ rankUpper w y)
    (a p x start stop : ℕ) (hstart : 0 < start) (hx : start ≤ x) (hstop : x ≤ stop) :
    let ws := roughWheels.filter (fun w ↦ decide (w.lastPrime < p))
    momentScale*classCount a p x ≤ x*ws.foldl
      (fun current w ↦ min current (bandWheelRate rankUpper w start stop a))
      (ceilingQuotient momentScale a) := by
  dsimp only
  by_cases ha : a = 0
  · subst a
    simp [classCount, abundantSlice]
  · let ws := roughWheels.filter (fun w ↦ decide (w.lastPrime < p))
    let rate := fun w ↦ bandWheelRate rankUpper w start stop a
    have heq (xs : List Wheel) (b : ℕ) :
        xs.foldl (fun c w ↦ min c (x * rate w)) (x*b) =
          x * xs.foldl (fun c w ↦ min c (rate w)) b := by
      induction xs generalizing b with
      | nil => rfl
      | cons w xs ih =>
        simpa only [List.foldl_cons, ← mul_min] using ih (min b (rate w))
    have hb := le_foldl_min (fun w ↦ x * rate w) ws
      (x * ceilingQuotient momentScale a) (momentScale * classCount a p x)
      (classCount_triv _ _ _ (Nat.pos_of_ne_zero ha)) (fun w h ↦ by
        obtain ⟨hw, hp⟩ := List.mem_filter.1 h
        exact bandWheelRate_valid rankUpper w (roughWheels_valid w hw) (hrank w hw)
          (of_decide_eq_true hp) (Nat.pos_of_ne_zero ha) hstart hx hstop)
    rw [heq] at hb
    exact hb

private theorem classCount_triv_rational (a p x : ℕ) :
    (classCount a p x : ℚ) ≤ ((x/a : ℕ) : ℚ) * (momentScale : ℚ) / momentScale := by
  rw [mul_div_assoc, div_self (by norm_num [momentScale]), mul_one]
  exact_mod_cast (show classCount a p x ≤ x/a by
    simpa [classCount, abundantSlice] using
      (card_filter_le (s := Icc 1 (x/a)) (fun m ↦ roughAtLeast p m ∧ abundant (a*m))))

private theorem exactProbability_card (rows : ℕ → MomentRow) (limit a p sigma x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hs : smoothBelow p a) (hσ : divisorSum a = sigma) :
    (classCount a p x : ℚ) ≤
      ((x/a : ℕ) : ℚ) * (exactProbability rows limit a p sigma : ℚ) / momentScale := by
  unfold exactProbability
  split
  · rename_i h
    obtain ⟨hp0, hpl, hd⟩ := h
    rw [classCount, abundanceSlice_eq_exact_of_smooth ha hs, hrows p hp0 hpl]
    exact exactCofactors_risk a p (x/a) limit sigma ha hlimit hp0 hpl hσ hd
  · exact classCount_triv_rational a p x

private theorem saturatedProbability_card (rows : ℕ → MomentRow) (limit a p sigma e x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hp : p.Prime) (hs : smoothBelow p a)
    (hσ : divisorSum a = sigma) :
    (classCount (a*p^e) p x : ℚ) ≤
      ((x/(a*p^e) : ℕ) : ℚ) * (saturatedProbability rows limit a p sigma : ℚ) / momentScale := by
  unfold saturatedProbability
  split
  · rename_i h
    obtain ⟨hpl, hd⟩ := h
    have hrew : limit+1-(p+1) = limit-p := by omega
    rw [classCount, hrows (p+1) (by omega) (by omega), hrew]
    exact saturatedCofactors_risk a p e (x/(a*p^e)) limit sigma ha hp hlimit hpl hs hσ hd
  · exact classCount_triv_rational _ _ _

private def bestBandRate (rankUpper : Wheel → ℕ → ℕ) (start stop a p : ℕ) : ℕ :=
  (roughWheels.filter (fun w ↦ decide (w.lastPrime < p))).foldl
    (fun current w ↦ min current (bandWheelRate rankUpper w start stop a))
    (ceilingQuotient momentScale a)

private def roundedBandParams (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit start stop smoothLimit threshold : ℕ) : ClassBounds where
  rich a p := bestBandRate rankUpper start stop a p
  deficient a p sigma := min (bestBandRate rankUpper start stop a p)
    (bandRiskRate (exactProbability rows limit a p sigma) a stop)
  remainder a p sigma e := min (bestBandRate rankUpper start stop (a*p^e) p)
    (bandRiskRate (saturatedProbability rows limit a p sigma) (a*p^e) stop)
  stop a p sigma := decide (exactProbability rows limit a p sigma ≤ threshold)
  smoothLimit := smoothLimit
  exponentFuel := 32

private theorem roundedBandParams_valid (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit start stop smoothLimit threshold x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hrank : ∀ w ∈ roughWheels, ∀ y, roughCount w.modulus y ≤ rankUpper w y)
    (hlimit : 0 < limit) (hstart : 0 < start) (hx : start ≤ x) (hstop : x ≤ stop)
    (schedule : List ℕ) (hschedule : PrimeChain 2 schedule) :
    momentScale*count x ≤ x*coverClasses (roundedBandParams rows rankUpper limit start stop smoothLimit threshold)
      schedule 2 1 1 := by
  have hr (a p : ℕ) : momentScale*classCount a p x ≤ x*bestBandRate rankUpper start stop a p :=
    bestBandRate_valid rankUpper hrank a p x start stop hstart hx hstop
  have he (a p sigma : ℕ) (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma) :
      momentScale*classCount a p x ≤
        x*(roundedBandParams rows rankUpper limit start stop smoothLimit threshold).deficient a p sigma := by
    show _ ≤ x * min _ _
    rw [mul_min]
    exact le_min (hr a p) (bandRiskRate_valid ha hstop
      (exactProbability_card rows limit a p sigma x hrows hlimit ha hsm hσ))
  have ht (a p sigma e : ℕ) (ha : 0 < a) (hp : p.Prime) (hsm : smoothBelow p a)
      (hσ : divisorSum a = sigma) : momentScale*classCount (a*p^e) p x ≤
        x*(roundedBandParams rows rankUpper limit start stop smoothLimit threshold).remainder a p sigma e := by
    show _ ≤ x * min _ _
    rw [mul_min]
    exact le_min (hr (a*p^e) p) (bandRiskRate_valid (Nat.mul_pos ha (pow_pos hp.pos _)) hstop
      (saturatedProbability_card rows limit a p sigma e x hrows hlimit ha hp hsm hσ))
  have hroot : classCount 1 2 x = count x := by simpa [classCount] using root_count x
  rw [← hroot]
  exact coverClasses_valid _ x hr he ht hschedule 1 1 (by decide)
    (by simp [smoothBelow]) (by decide +kernel)

private theorem rho_le_of_total_bound {x rate : ℕ} (hx : 0 < x)
    (hcount : momentScale*count x ≤ x*rate) (hrate : 7254*rate ≤ 1810*momentScale) :
    OMA.S_oeis_a342100.rho x ≤ OMA.S_oeis_a342100.rho 7254 := by
  have hrho := bounded_registered_records.2.1
  rw [hrho]
  change (count x : ℚ) / x ≤ (1810 : ℚ) / 7254
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hscale : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have hcountq : (momentScale : ℚ) * (count x : ℚ) ≤ (x : ℚ) * rate := by exact_mod_cast hcount
  have hrateq : (7254 : ℚ) * rate ≤ (1810 : ℚ) * momentScale := by exact_mod_cast hrate
  apply (div_le_div_iff₀ hxq (by positivity)).2
  apply (mul_le_mul_iff_of_pos_left hscale).1
  calc
    _ = (7254 : ℚ)*((momentScale : ℚ)*(count x : ℚ)) := by ring
    _ ≤ (7254 : ℚ)*((x : ℚ)*rate) := mul_le_mul_of_nonneg_left hcountq (by positivity)
    _ = (x : ℚ)*((7254 : ℚ)*rate) := by ring
    _ ≤ (x : ℚ)*((1810 : ℚ)*momentScale) := mul_le_mul_of_nonneg_left hrateq (by positivity)
    _ = _ := by ring

end


section

/-- Prefix counts in a wheel, including the zero endpoint. -/
private def roughPrefix (modulus : ℕ) : ℕ → Array ℕ
  | 0 => #[0]
  | n+1 =>
    let previous := roughPrefix modulus n
    previous.push ((previous[n]?).getD 0 + if modulus.Coprime (n+1) then 1 else 0)

private theorem roughPrefix_size (modulus bound : ℕ) : (roughPrefix modulus bound).size = bound+1 := by
  induction bound with
  | zero => rfl
  | succ bound ih => simp only [roughPrefix, Array.size_push, ih]

private theorem roughPrefix_correct (modulus bound n : ℕ) (hn : n ≤ bound) :
    (roughPrefix modulus bound)[n]? = some (roughCount modulus n) := by
  induction bound generalizing n with
  | zero =>
    have heq : n = 0 := by omega
    subst n
    simp [roughPrefix, roughCount]
  | succ bound ih =>
    rw [roughPrefix, Array.getElem?_push, roughPrefix_size]
    by_cases heq : n = bound+1
    · subst n
      rw [if_pos rfl, ih bound le_rfl, roughCount_succ]
      rfl
    · rw [if_neg heq]
      exact ih n (by omega)

private def exactRankOrErrorBound (wheel : Wheel) (cutoff : ℕ) (row : Array ℕ) (n : ℕ) :=
  if n ≤ cutoff then (row[n]?).getD 0 else wheel.roughUpper n

private theorem exactRankOrErrorBound_valid (wheel : Wheel) (hw : wheel.valid) (cutoff n : ℕ) :
    roughCount wheel.modulus n ≤ exactRankOrErrorBound wheel cutoff (roughPrefix wheel.modulus cutoff) n := by
  unfold exactRankOrErrorBound
  split
  · rename_i h
    rw [roughPrefix_correct _ _ _ h]
    exact le_rfl
  · exact Wheel.roughUpper_valid hw _

private def seekRank (modulus n cutoff fallback : ℕ) : List (ℕ × Array ℕ) → ℕ
  | [] => fallback
  | (key,row)::rest =>
    if modulus = key then
      if n ≤ cutoff then (row[n]?).getD 0 else fallback
    else seekRank modulus n cutoff fallback rest

private theorem seekRank_valid (wheel : Wheel) (hw : wheel.valid) (cutoff n : ℕ)
    (rows : List (ℕ × Array ℕ)) (h : ∀ kv ∈ rows, kv.2 = roughPrefix kv.1 cutoff) :
    roughCount wheel.modulus n ≤ seekRank wheel.modulus n cutoff (wheel.roughUpper n) rows := by
  induction rows with
  | nil => exact Wheel.roughUpper_valid hw _
  | cons kv rest ih =>
    rcases kv with ⟨key,row⟩
    unfold seekRank
    split
    · rename_i heq
      have he : row = roughPrefix key cutoff := h (key,row) List.mem_cons_self
      have hbound := exactRankOrErrorBound_valid wheel hw cutoff n
      unfold exactRankOrErrorBound at hbound
      rw [he, ← heq]
      exact hbound
    · exact ih (fun kv hk ↦ h kv (List.mem_cons_of_mem _ hk))

private def computedRank (cutoff : ℕ) : Wheel → ℕ → ℕ :=
  let rows := roughWheels.map (fun w ↦ (w.modulus, roughPrefix w.modulus cutoff))
  fun w n ↦ seekRank w.modulus n cutoff (w.roughUpper n) rows

private theorem computedRank_valid (cutoff : ℕ) :
    ∀ w ∈ roughWheels, ∀ n, roughCount w.modulus n ≤ computedRank cutoff w n := by
  intro w hw n
  apply seekRank_valid w (roughWheels_valid w hw) cutoff n
  intro kv hk
  rcases List.mem_map.1 hk with ⟨v, _, rfl⟩
  rfl

end


section

/-- The arithmetic data at an endpoint of the prime-factor partition. -/
private inductive ClassLeaf where
  | rich (factor prime : ℕ)
  | deficient (factor prime sigma : ℕ)
  | remainder (factor prime sigma exponent : ℕ)

private inductive ClassPartition where
  | leaf (data : ClassLeaf)
  | split (left right : ClassPartition)

private def ClassLeaf.cost (params : ClassBounds) : ClassLeaf → ℕ
  | .rich a p => params.rich a p
  | .deficient a p sigma => params.deficient a p sigma
  | .remainder a p sigma e => params.remainder a p sigma e

private def ClassPartition.cost (params : ClassBounds) : ClassPartition → ℕ
  | .leaf data => data.cost params
  | .split left right => left.cost params + right.cost params

private def powerPartition (child : ℕ → ClassPartition) (a p sigma smoothLimit : ℕ) :
    ℕ → ℕ → ClassPartition
  | 0, e => .leaf (.remainder a p sigma e)
  | fuel+1, e =>
    let d := a*p^e
    if 2*d ≤ sigma * geometric p (e+1) then .leaf (.rich d p)
    else if smoothLimit < d*p then .split (child e) (.leaf (.remainder a p sigma (e+1)))
    else .split (child e) (powerPartition child a p sigma smoothLimit fuel (e+1))

private theorem powerPartition_cost (params : ClassBounds) (child : ℕ → ClassPartition)
    (a p sigma smoothLimit fuel e : ℕ) :
    (powerPartition child a p sigma smoothLimit fuel e).cost params =
      primePowerBound (fun d ↦ params.rich d p) (fun d ↦ (child d).cost params)
        (params.remainder a p sigma) a p sigma smoothLimit fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [powerPartition, primePowerBound]
    split
    · rfl
    · split
      · rfl
      · simp only [ClassPartition.cost, ih]

private def partitionClasses (stop : ℕ → ℕ → ℕ → Bool) (smoothLimit exponentFuel : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ClassPartition
  | [], p, a, sigma => .leaf (.deficient a p sigma)
  | q::rest, p, a, sigma =>
    if 2*a ≤ sigma then .leaf (.rich a p)
    else if stop a p sigma then .leaf (.deficient a p sigma)
    else powerPartition
      (fun e ↦ partitionClasses stop smoothLimit exponentFuel rest q (a*p^e)
        (sigma*geometric p (e+1))) a p sigma smoothLimit exponentFuel 0

private theorem partitionClasses_cost (params : ClassBounds) (rest : List ℕ) (p a sigma : ℕ) :
    (partitionClasses params.stop params.smoothLimit params.exponentFuel rest p a sigma).cost params =
      coverClasses params rest p a sigma := by
  induction rest generalizing p a sigma with
  | nil => rfl
  | cons q rest ih =>
    rw [partitionClasses, coverClasses]
    split
    · rfl
    split
    · rfl
    · rw [powerPartition_cost]
      simp only [ih]

private def ClassPartition.prependLeaves : ClassPartition → List ClassLeaf → List ClassLeaf
  | .leaf data, rest => data :: rest
  | .split left right, rest => left.prependLeaves (right.prependLeaves rest)

private theorem ClassPartition.prependLeaves_cost (params : ClassBounds) (tree : ClassPartition)
    (rest : List ClassLeaf) :
    ((tree.prependLeaves rest).map (ClassLeaf.cost params)).sum =
      tree.cost params + (rest.map (ClassLeaf.cost params)).sum := by
  induction tree generalizing rest with
  | leaf => simp [ClassPartition.prependLeaves, ClassPartition.cost]
  | split left right ihL ihR =>
    simp only [ClassPartition.prependLeaves, ClassPartition.cost, ihL, ihR, Nat.add_assoc]

private theorem partition_leaves_cost (params : ClassBounds) (rest : List ℕ) (p a sigma : ℕ) :
    (((partitionClasses params.stop params.smoothLimit params.exponentFuel rest p a sigma).prependLeaves []).map (ClassLeaf.cost params)).sum = coverClasses params rest p a sigma := by
  rw [ClassPartition.prependLeaves_cost, partitionClasses_cost]
  rfl

end


section

private def roughPrefixAppend (modulus : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, out => out
  | steps+1, current, out =>
    let next := (out[current]?).getD 0 + if modulus.Coprime (current+1) then 1 else 0
    roughPrefixAppend modulus steps (current+1) (out.push next)

private theorem roughPrefixAppend_eq (modulus steps current : ℕ) :
    roughPrefixAppend modulus steps current (roughPrefix modulus current) =
      roughPrefix modulus (current+steps) := by
  induction steps generalizing current with
  | zero => rfl
  | succ steps ih =>
    rw [roughPrefixAppend]
    change roughPrefixAppend modulus steps (current+1) (roughPrefix modulus (current+1)) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

private def fastComputedRank (cutoff : ℕ) : Wheel → ℕ → ℕ :=
  let rows := roughWheels.map (fun w ↦ (w.modulus, roughPrefixAppend w.modulus cutoff 0 #[0]))
  fun w n ↦ seekRank w.modulus n cutoff (w.roughUpper n) rows

private theorem fastComputedRank_valid (cutoff : ℕ) :
    ∀ w ∈ roughWheels, ∀ n, roughCount w.modulus n ≤ fastComputedRank cutoff w n := by
  intro w hw n
  apply seekRank_valid w (roughWheels_valid w hw) cutoff n
  intro kv hk
  rcases List.mem_map.1 hk with ⟨v, _, rfl⟩
  simpa only [roughPrefix, Nat.zero_add] using roughPrefixAppend_eq v.modulus cutoff 0

private def lastPermittedWheel (p : ℕ) : Option Wheel :=
  roughWheels.reverse.find? (fun w ↦ decide (w.lastPrime < p))

private theorem lastPermittedWheel_spec {p : ℕ} {wheel : Wheel}
    (h : lastPermittedWheel p = some wheel) : wheel ∈ roughWheels ∧ wheel.lastPrime < p := by
  have hw := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨List.mem_reverse.1 hw, of_decide_eq_true hp⟩

private inductive PreparedClass where
  | rich (factor : ℕ) (wheel : Wheel)
  | trivial (rate : ℕ)
  | risk (factor probability rate : ℕ)

private def prepareClass (rows : ℕ → MomentRow) (limit bandStart : ℕ) : ClassLeaf → PreparedClass
  | .rich a p =>
    match lastPermittedWheel p with
    | none => .trivial (ceilingQuotient momentScale a)
    | some wheel => .rich a wheel
  | .deficient a p sigma =>
    let prob := exactProbability rows limit a p sigma
    .risk a prob (min (bestUniformRate bandStart a p) (ceilingQuotient prob a))
  | .remainder a p sigma e =>
    let factor := a*p^e
    let prob := saturatedProbability rows limit a p sigma
    .risk factor prob (min (bestUniformRate bandStart factor p) (ceilingQuotient prob factor))

private def PreparedClass.score (rankUpper : Wheel → ℕ → ℕ) (start stop : ℕ) :
    PreparedClass → ℕ
  | .rich a wheel => bandWheelRate rankUpper wheel start stop a
  | .trivial rate => rate
  | .risk a prob rate => if (stop/a)*prob < momentScale then 0 else rate

private def preparedBandParams (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit bandStart start stop smoothLimit threshold : ℕ) : ClassBounds where
  rich a p := (prepareClass rows limit bandStart (.rich a p)).score rankUpper start stop
  deficient a p sigma := (prepareClass rows limit bandStart (.deficient a p sigma)).score rankUpper start stop
  remainder a p sigma e := (prepareClass rows limit bandStart (.remainder a p sigma e)).score rankUpper start stop
  stop a p sigma := decide (exactProbability rows limit a p sigma ≤ threshold)
  smoothLimit := smoothLimit
  exponentFuel := 32

private theorem preparedRisk_valid {a p x bandStart stop prob : ℕ} (ha : 0 < a)
    (hb : 0 < bandStart) (hbx : bandStart ≤ x) (hxs : x ≤ stop)
    (hc : (classCount a p x : ℚ) ≤ ((x/a : ℕ) : ℚ) * (prob : ℚ) / momentScale) :
    momentScale*classCount a p x ≤ x*(if (stop/a)*prob < momentScale then 0
      else min (bestUniformRate bandStart a p) (ceilingQuotient prob a)) := by
  split
  · rename_i hsmall
    simpa only [bandRiskRate, if_pos hsmall] using bandRiskRate_valid ha hxs hc
  · rw [mul_min]
    exact le_min (bestUniformRate_valid a p x bandStart hb hbx) (integralClassBound ha hc)

private theorem preparedBandParams_valid (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit bandStart start stop smoothLimit threshold x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hrank : ∀ w ∈ roughWheels, ∀ y, roughCount w.modulus y ≤ rankUpper w y)
    (hlimit : 0 < limit) (hb : 0 < bandStart) (hbs : bandStart ≤ start)
    (hx : start ≤ x) (hstop : x ≤ stop) (schedule : List ℕ) (hschedule : PrimeChain 2 schedule) :
    momentScale*count x ≤ x*coverClasses (preparedBandParams rows rankUpper limit bandStart
      start stop smoothLimit threshold) schedule 2 1 1 := by
  have hr (a p : ℕ) : momentScale*classCount a p x ≤
        x*(preparedBandParams rows rankUpper limit bandStart start stop smoothLimit threshold).rich a p := by
    by_cases ha : a = 0
    · subst a
      simp [classCount, abundantSlice]
    · change _ ≤ x * (prepareClass rows limit bandStart (.rich a p)).score rankUpper start stop
      rw [prepareClass]
      split
      · exact classCount_triv _ _ _ (Nat.pos_of_ne_zero ha)
      · rename_i wheel heq
        obtain ⟨hw, hp⟩ := lastPermittedWheel_spec heq
        exact bandWheelRate_valid rankUpper wheel (roughWheels_valid wheel hw) (hrank wheel hw)
          hp (Nat.pos_of_ne_zero ha) (hb.trans_le hbs) hx hstop
  have he (a p sigma : ℕ) (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma) :
      momentScale*classCount a p x ≤
        x*(preparedBandParams rows rankUpper limit bandStart start stop smoothLimit threshold).deficient a p sigma :=
    preparedRisk_valid ha hb (hbs.trans hx) hstop (exactProbability_card rows limit a p sigma x hrows hlimit ha hsm hσ)
  have ht (a p sigma e : ℕ) (ha : 0 < a) (hp : p.Prime) (hsm : smoothBelow p a)
      (hσ : divisorSum a = sigma) : momentScale*classCount (a*p^e) p x ≤
        x*(preparedBandParams rows rankUpper limit bandStart start stop smoothLimit threshold).remainder a p sigma e :=
    preparedRisk_valid (Nat.mul_pos ha (pow_pos hp.pos _)) hb (hbs.trans hx) hstop
      (saturatedProbability_card rows limit a p sigma e x hrows hlimit ha hp hsm hσ)
  have hroot : classCount 1 2 x = count x := by simpa [classCount] using root_count x
  rw [← hroot]
  exact coverClasses_valid _ x hr he ht hschedule 1 1 (by decide)
    (by simp [smoothBelow]) (by decide +kernel)

private theorem preparedCost_eq (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit bandStart start stop smoothLimit threshold : ℕ) (leaf : ClassLeaf) :
    (prepareClass rows limit bandStart leaf).score rankUpper start stop =
      leaf.cost (preparedBandParams rows rankUpper limit bandStart start stop smoothLimit threshold) := by
  cases leaf <;> rfl

end


section

/-- A rank oracle after an additional prime. Quotients with no positive integers need no query. -/
private def excludePrimeRank (rank : ℕ → ℕ) (prime y : ℕ) : ℕ :=
  if y = 0 then 0 else rank y - if y < prime then 0 else rank (y/prime)

private theorem excludePrimeRank_eq (modulus prime : ℕ) (hp : prime.Prime)
    (hc : modulus.Coprime prime) (rank : ℕ → ℕ) (hrank : ∀ y, rank y = roughCount modulus y)
    (y : ℕ) : excludePrimeRank rank prime y = roughCount (modulus*prime) y := by
  unfold excludePrimeRank
  split
  · rename_i h
    subst y
    simp [roughCount]
  · have hdiv : (if y < prime then 0 else rank (y/prime)) = roughCount modulus (y/prime) := by
      split
      · rename_i h
        rw [Nat.div_eq_of_lt h]
        simp [roughCount]
      · exact hrank _
    rw [hrank, hdiv]
    have he := roughCount_prime_mul modulus prime y hp hc
    omega

private def exactPeriodicRank (wheel : Wheel) (counts : Array ℕ) (y : ℕ) : ℕ :=
  (counts[y % wheel.modulus]?).getD 0 + (y / wheel.modulus) * wheel.residues

private theorem exactPeriodicRank_eq (wheel : Wheel) (hw : wheel.valid)
    (hres : wheel.modulus.totient = wheel.residues) (y : ℕ) :
    exactPeriodicRank wheel (roughPrefixAppend wheel.modulus (wheel.modulus-1) 0 #[0]) y =
      roughCount wheel.modulus y := by
  have hre : y % wheel.modulus ≤ wheel.modulus-1 := by
    have := Nat.mod_lt y hw.1
    omega
  have hp := roughPrefixAppend_eq wheel.modulus (wheel.modulus-1) 0
  simp only [Nat.zero_add, roughPrefix] at hp
  rw [exactPeriodicRank, hp, roughPrefix_correct _ _ _ hre]
  simp only [Option.getD_some, ← hres, ← roughCount_period_multiple]
  rw [Nat.mul_comm (y / wheel.modulus), Nat.mod_add_div]

private structure WheelRank where
  wheel : Wheel
  value : ℕ → ℕ

private def WheelRank.sound (w : WheelRank) : Prop := ∀ n, w.value n = roughCount w.wheel.modulus n

private def WheelRank.fromPeriod (wheel : Wheel) : WheelRank :=
  let counts := roughPrefixAppend wheel.modulus (wheel.modulus-1) 0 #[0]
  ⟨wheel, exactPeriodicRank wheel counts⟩

private def WheelRank.appendPrime (w : WheelRank) (p : ℕ) : WheelRank :=
  ⟨w.wheel.append p, excludePrimeRank w.value p⟩

private theorem coprime_wheel_prime (wheel : Wheel) (hw : wheel.valid) (p : ℕ) (hp : p.Prime)
    (hlast : wheel.lastPrime < p) : wheel.modulus.Coprime p := by
  apply (Nat.disjoint_primeFactors hw.1.ne' hp.ne_zero).1
  rw [hp.primeFactors, Finset.disjoint_left]
  intro q hq hq'
  have he := Finset.mem_singleton.1 hq'
  have hle := hw.2.2.1 q hq
  omega

private theorem WheelRank.sound_append {w : WheelRank} {p : ℕ} (hw : w.wheel.valid)
    (h : w.sound) (hp : p.Prime) (hlast : w.wheel.lastPrime < p) : (w.appendPrime p).sound := by
  intro n
  exact excludePrimeRank_eq w.wheel.modulus p hp (coprime_wheel_prime w.wheel hw p hp hlast) w.value h n

private def rankLargerWheels (w : WheelRank) : List ℕ → List WheelRank
  | [] => []
  | p::rest => let next := w.appendPrime p; next :: rankLargerWheels next rest

private theorem rankLargerWheels_sound (w : WheelRank) (hw : w.wheel.valid) (hs : w.sound)
    (ps : List ℕ) (hp : (w.wheel.lastPrime::ps).Pairwise (· < ·)) (hprime : ∀ p ∈ ps, Nat.Prime p) :
    ∀ x ∈ rankLargerWheels w ps, x.sound := by
  induction ps generalizing w with
  | nil => simp [rankLargerWheels]
  | cons p ps ih =>
    have hp' := hprime p List.mem_cons_self
    have hlt := (List.pairwise_cons.mp hp).1 _ List.mem_cons_self
    have hn := WheelRank.sound_append hw hs hp' hlt
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hn
    · exact ih _ (Wheel.append_valid hw hp' hlt) hn (List.pairwise_cons.mp hp).2
        (fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)) x hx

private def exactWheelRanks : List WheelRank :=
  [WheelRank.fromPeriod wheelTwo, WheelRank.fromPeriod wheelThree, WheelRank.fromPeriod wheelFive,
    WheelRank.fromPeriod wheelSeven, WheelRank.fromPeriod wheelEleven, WheelRank.fromPeriod wheelThirteen] ++
    rankLargerWheels (WheelRank.fromPeriod wheelThirteen) [17,19,23,29,31,37,41,43,47,53]

private theorem exactWheelRanks_sound (w : WheelRank) (hw : w ∈ exactWheelRanks) : w.sound := by
  have h (wheel : Wheel) (hw : wheel.valid) (hr : wheel.modulus.totient = wheel.residues) :
      (WheelRank.fromPeriod wheel).sound := exactPeriodicRank_eq wheel hw hr
  rcases List.mem_append.1 hw with hb | ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h wheelTwo wheelTwo_valid (by decide +kernel)
    · exact h wheelThree wheelThree_valid (by decide +kernel)
    · exact h wheelFive wheelFive_valid (by decide +kernel)
    · exact h wheelSeven wheelSeven_valid (by decide +kernel)
    · exact h wheelEleven wheelEleven_valid totient2310
    · exact h wheelThirteen wheelThirteen_valid totient30030
  · exact rankLargerWheels_sound _ wheelThirteen_valid
      (h wheelThirteen wheelThirteen_valid totient30030) _ (by decide) (by decide) w ht

private def compactRankUpper (cutoff : ℕ) : Wheel → ℕ → ℕ :=
  let ranks := exactWheelRanks
  fun w n ↦ if n ≤ cutoff then
    ((ranks.find? fun r ↦ decide (r.wheel.modulus = w.modulus)).map (fun r ↦ r.value n)).getD (w.roughUpper n)
  else w.roughUpper n

private theorem compactRankUpper_valid (cutoff : ℕ) :
    ∀ w ∈ roughWheels, ∀ n, roughCount w.modulus n ≤ compactRankUpper cutoff w n := by
  intro w hw n
  have hrough := Wheel.roughUpper_valid (roughWheels_valid w hw) n
  unfold compactRankUpper
  split
  · cases h : exactWheelRanks.find? (fun r ↦ decide (r.wheel.modulus = w.modulus)) with
    | none => exact hrough
    | some row =>
      have hm := List.mem_of_find?_eq_some h
      have htest := List.find?_some (p := fun r : WheelRank ↦ decide (r.wheel.modulus = w.modulus)) h
      have he : row.wheel.modulus = w.modulus := of_decide_eq_true htest
      have hr := exactWheelRanks_sound row hm n
      rw [he] at hr
      exact hr.symm.le
  · exact hrough

end


section

private def recursiveWheelRanks : List WheelRank :=
  let first := WheelRank.fromPeriod wheelTwo
  first :: rankLargerWheels first [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]

private theorem recursiveWheelRanks_sound (w : WheelRank) (hw : w ∈ recursiveWheelRanks) : w.sound := by
  have ht : wheelTwo.modulus.totient = wheelTwo.residues := by decide +kernel
  have first : (WheelRank.fromPeriod wheelTwo).sound := exactPeriodicRank_eq _ wheelTwo_valid ht
  rcases List.mem_cons.1 hw with rfl | h
  · exact first
  · exact rankLargerWheels_sound _ wheelTwo_valid first _ (by decide) (by decide) w h

private def recursiveRankUpper (cutoff : ℕ) (wheel : Wheel) (n : ℕ) : ℕ :=
  if n ≤ cutoff then
    ((recursiveWheelRanks.find? (fun row ↦ decide (row.wheel.modulus = wheel.modulus))).map
      (fun row ↦ row.value n)).getD (wheel.roughUpper n)
  else wheel.roughUpper n

private theorem recursiveRankUpper_valid (cutoff : ℕ) :
    ∀ w ∈ roughWheels, ∀ n : ℕ, roughCount w.modulus n ≤ recursiveRankUpper cutoff w n := by
  intro w hw n
  have hrough := Wheel.roughUpper_valid (roughWheels_valid w hw) n
  unfold recursiveRankUpper
  split
  · cases h : recursiveWheelRanks.find? (fun row ↦ decide (row.wheel.modulus = w.modulus)) with
    | none => exact hrough
    | some row =>
      have hm := List.mem_of_find?_eq_some h
      have he := List.find?_some (p := fun r : WheelRank ↦ decide (r.wheel.modulus = w.modulus)) h
      have hr := recursiveWheelRanks_sound row hm n
      rw [of_decide_eq_true he] at hr
      exact hr.symm.le
  · exact hrough

end


section

open Finset

private theorem geometric_le_binomial (q e : ℕ) : geometric q (e+1) ≤ (q+1)^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [geometric, pow_succ']
    have hp : 1 ≤ (q+1)^e := pow_pos (Nat.succ_pos q) _
    calc
      1 + q*geometric q (e+1) ≤ 1 + q*(q+1)^e := Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ ≤ (q+1)*(q+1)^e := by rw [Nat.add_mul, Nat.one_mul]; omega

private theorem geometric_ratio_le_factor_limit (ps : Finset ℕ) (e : ℕ → ℕ) {p m k : ℕ}
    (hp : 0 < p) (hr : ∀ q ∈ ps, p ≤ q) (hsize : m < p^(k+1))
    (hprod : ∏ q ∈ ps, q^(e q) = m) :
    (∏ q ∈ ps, ∑ i ∈ range (e q + 1), (q : ℚ)^i) / m ≤ (((p : ℚ)+1)/p)^k := by
  have hexp : p^(∑ q ∈ ps, e q) ≤ m := by
    rw [← Finset.prod_pow_eq_pow_sum, ← hprod]
    exact Finset.prod_le_prod' (fun q hq ↦ Nat.pow_le_pow_left (hr q hq) _)
  have hcount : (∑ q ∈ ps, e q) ≤ k := by
    by_contra! h
    have hl := Nat.pow_le_pow_right hp h
    exact (not_lt_of_ge (hl.trans hexp)) hsize
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hdiv : 1 ≤ ((p : ℚ)+1)/p := (le_div_iff₀ hpQ).2 (by linarith)
  have hden : (m : ℚ) = ∏ q ∈ ps, (q : ℚ)^(e q) := by
    exact_mod_cast hprod.symm
  rw [hden, ← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ q ∈ ps, (((p : ℚ)+1)/p)^(e q) := by
      apply Finset.prod_le_prod
      · intro q _
        exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg (Nat.cast_nonneg _) _)
      · intro q hq
        have hq0 : 0 < q := hp.trans_le (hr q hq)
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hq0
        have hqp : (p : ℚ) ≤ q := by exact_mod_cast hr q hq
        have hqt : ((q : ℚ)+1)/q ≤ ((p : ℚ)+1)/p := by
          rw [div_le_div_iff₀ hqQ hpQ]
          nlinarith
        have hsum : (∑ i ∈ range (e q + 1), (q : ℚ)^i) ≤ ((q : ℚ)+1)^(e q) := by
          exact_mod_cast (show ∑ i ∈ range (e q+1), q^i ≤ (q+1)^(e q) by
            rw [← geometric_eq_sum]
            exact geometric_le_binomial _ _)
        calc
          _ ≤ ((q : ℚ)+1)^(e q)/(q : ℚ)^(e q) := div_le_div_of_nonneg_right hsum (by positivity)
          _ = (((q : ℚ)+1)/q)^(e q) := (div_pow ..).symm
          _ ≤ (((p : ℚ)+1)/p)^(e q) := pow_le_pow_left₀ (div_nonneg (by linarith : 0 ≤ (q : ℚ)+1) hqQ.le) hqt _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hdiv hcount

private theorem abundancy_le_factor_limit {p m k : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hr : roughAtLeast p m) (hsize : m < p^(k+1)) :
    abundancy m ≤ (((p : ℚ)+1)/p)^k := by
  have hnum : (↑(∑ d ∈ m.divisors, d) : ℚ) =
      ∏ q ∈ m.primeFactors, ∑ i ∈ range (m.factorization q + 1), (q : ℚ)^i := by
    exact_mod_cast Nat.sum_divisors hm.ne'
  unfold abundancy
  rw [hnum]
  exact geometric_ratio_le_factor_limit m.primeFactors m.factorization hp hr hsize
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm

private theorem classCount_zero_of_factor_limit {a p sigma x cap k : ℕ}
    (ha : 0 < a) (hp : 0 < p) (hs : smoothBelow p a) (hσ : divisorSum a = sigma)
    (hx : x ≤ cap) (hsize : cap/a < p^(k+1)) (hlarge : sigma*(p+1)^k ≤ 2*a*p^k) :
    classCount a p x = 0 := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbound : (sigma : ℚ)/a * (((p : ℚ)+1)/p)^k ≤ 2 := by
    rw [div_pow, div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos haQ (pow_pos hpQ _))).2
    exact_mod_cast (show sigma*(p+1)^k ≤ 2*(a*p^k) by simpa only [Nat.mul_assoc] using hlarge)
  have hnot (m : ℕ) : m ∉ abundantSlice a p (x/a) := by
    intro h
    obtain ⟨hb, hr, hab⟩ := mem_filter.1 h
    have hm : 0 < m := (mem_Icc.1 hb).1
    have hcut : m < p^(k+1) := ((mem_Icc.1 hb).2.trans (Nat.div_le_div_right hx)).trans_lt hsize
    have hcop := smooth_rough_coprime ha hm hs hr
    have ht := (abundant_iff_abundancy (Nat.mul_pos ha hm)).1 hab
    rw [abundancy_mul hcop, abundancy_eq_of_sigma ha hσ] at ht
    have hc := abundancy_le_factor_limit hp hm hr hcut
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hc (div_nonneg (Nat.cast_nonneg _) haQ.le)).trans hbound)) ht
  unfold classCount
  rw [Finset.eq_empty_iff_forall_notMem.2 hnot, Finset.card_empty]

end


section

private def factorLimitEmpty (cap a p sigma : ℕ) : Bool :=
  decide (0 < p) && ([1, 2, 3, 4] : List ℕ).any (fun k ↦
    decide (cap/a < p^(k+1) ∧ sigma*(p+1)^k ≤ 2*a*p^k))

private theorem classCount_zero_of_factor_marked {cap a p sigma x : ℕ}
    (ha : 0 < a) (hs : smoothBelow p a) (hσ : divisorSum a = sigma) (hx : x ≤ cap)
    (h : factorLimitEmpty cap a p sigma = true) : classCount a p x = 0 := by
  simp only [factorLimitEmpty, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hp, k, _, hsized, hlarge⟩ := h
  exact classCount_zero_of_factor_limit ha hp hs hσ hx hsized hlarge

end


section

open Finset

private def emptyDeficientClass (cap a p sigma : ℕ) : Prop :=
  cap<a ∨ (cap/a<p ∧ sigma ≤ 2*a)

private instance (cap a p sigma : ℕ) : Decidable (emptyDeficientClass cap a p sigma) := by
  unfold emptyDeficientClass
  infer_instance

private theorem classCount_zero_of_lt {x a p : ℕ} (h : x < a) : classCount a p x = 0 := by
  have hz : x/a = 0 := Nat.div_eq_of_lt h
  simp [classCount, abundantSlice, hz]

private theorem classCount_zero_of_emptyDeficient {cap a p sigma x : ℕ} (hx : x ≤ cap)
    (hσ : divisorSum a = sigma) (he : emptyDeficientClass cap a p sigma) : classCount a p x = 0 := by
  rcases he with hlt | ⟨hl, hs⟩
  · exact classCount_zero_of_lt (hx.trans_lt hlt)
  · have hnot (m : ℕ) : m ∉ abundantSlice a p (x/a) := by
      intro hm
      obtain ⟨hb, hr, hab⟩ := mem_filter.1 hm
      obtain ⟨hp0, hmx⟩ := mem_Icc.1 hb
      have hm1 : m = 1 := by
        by_contra hn
        obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hn
        have hmem : q ∈ m.primeFactors := (Nat.mem_primeFactors_of_ne_zero (show m ≠ 0 by omega)).2 ⟨hq,hqm⟩
        exact (not_lt_of_ge (hr q hmem)) ((Nat.le_of_dvd hp0 hqm).trans_lt
          (hmx.trans_lt ((Nat.div_le_div_right hx).trans_lt hl)))
      have hbad : abundant a := by simpa only [hm1, mul_one] using hab
      have ha : 0 < a := by
        by_contra! ha
        have hz : a = 0 := by omega
        simp [hz, abundant] at hbad
      have ht := (abundantBit_spec a ha).2 hbad
      simp only [abundantBit, decide_eq_true_eq, hσ] at ht
      exact (not_lt_of_ge hs) ht
    simp only [classCount]
    rw [Finset.eq_empty_iff_forall_notMem.2 hnot, Finset.card_empty]

private def prunedPrepareClass (rows : ℕ → MomentRow) (limit bandStart cap : ℕ)
    (leaf : ClassLeaf) : PreparedClass :=
  match leaf with
  | .rich a p => if cap<a then .trivial 0 else prepareClass rows limit bandStart (.rich a p)
  | .deficient a p sigma =>
    if emptyDeficientClass cap a p sigma ∨ factorLimitEmpty cap a p sigma = true then .trivial 0
    else if exactProbability rows limit a p sigma = momentScale then prepareClass rows limit bandStart (.rich a p)
    else prepareClass rows limit bandStart (.deficient a p sigma)
  | .remainder a p sigma e =>
    if cap<a*p^e then .trivial 0
    else if saturatedProbability rows limit a p sigma = momentScale then prepareClass rows limit bandStart (.rich (a*p^e) p)
    else prepareClass rows limit bandStart (.remainder a p sigma e)

private def prunedBandParams (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit bandStart cap start stop smoothLimit threshold : ℕ) : ClassBounds where
  rich a p := (prunedPrepareClass rows limit bandStart cap (.rich a p)).score rankUpper start stop
  deficient a p sigma := (prunedPrepareClass rows limit bandStart cap (.deficient a p sigma)).score rankUpper start stop
  remainder a p sigma e := (prunedPrepareClass rows limit bandStart cap (.remainder a p sigma e)).score rankUpper start stop
  stop a p sigma :=
    let probability := exactProbability rows limit a p sigma
    decide (emptyDeficientClass cap a p sigma ∨ factorLimitEmpty cap a p sigma = true ∨
      probability ≤ threshold ∨ (cap/a)*probability < momentScale)
  smoothLimit := smoothLimit
  exponentFuel := 32

private theorem prunedBandParams_valid (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit bandStart cap start stop smoothLimit threshold x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hrank : ∀ w ∈ roughWheels, ∀ y, roughCount w.modulus y ≤ rankUpper w y)
    (hlimit : 0 < limit) (hb : 0 < bandStart) (hbs : bandStart ≤ start)
    (hx : start ≤ x) (hstop : x ≤ stop) (hcap : stop ≤ cap)
    (schedule : List ℕ) (hschedule : PrimeChain 2 schedule) :
    momentScale*count x ≤ x*coverClasses (prunedBandParams rows rankUpper limit bandStart cap
      start stop smoothLimit threshold) schedule 2 1 1 := by
  have hrRaw (a p : ℕ) : momentScale*classCount a p x ≤
        x*(prepareClass rows limit bandStart (.rich a p)).score rankUpper start stop := by
    by_cases ha : a = 0
    · subst a
      simp [classCount, abundantSlice]
    · rw [prepareClass]
      split
      · exact classCount_triv _ _ _ (Nat.pos_of_ne_zero ha)
      · rename_i wheel heq
        obtain ⟨hw, hp⟩ := lastPermittedWheel_spec heq
        exact bandWheelRate_valid rankUpper wheel (roughWheels_valid wheel hw) (hrank wheel hw)
          hp (Nat.pos_of_ne_zero ha) (hb.trans_le hbs) hx hstop
  have hr (a p : ℕ) : momentScale*classCount a p x ≤
        x*(prunedBandParams rows rankUpper limit bandStart cap start stop smoothLimit threshold).rich a p := by
    change _ ≤ x * (prunedPrepareClass rows limit bandStart cap (.rich a p)).score rankUpper start stop
    rw [prunedPrepareClass]
    split
    · rename_i h
      simp [classCount_zero_of_lt ((hstop.trans hcap).trans_lt h)]
    · exact hrRaw a p
  have he (a p sigma : ℕ) (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma) :
      momentScale*classCount a p x ≤
        x*(prunedBandParams rows rankUpper limit bandStart cap start stop smoothLimit threshold).deficient a p sigma := by
    change _ ≤ x * (prunedPrepareClass rows limit bandStart cap (.deficient a p sigma)).score rankUpper start stop
    rw [prunedPrepareClass]
    split
    · rename_i h
      rcases h with he | hf
      · simp [classCount_zero_of_emptyDeficient (hstop.trans hcap) hσ he]
      · simp [classCount_zero_of_factor_marked ha hsm hσ (hstop.trans hcap) hf]
    · split
      · exact hrRaw a p
      · exact preparedRisk_valid ha hb (hbs.trans hx) hstop
          (exactProbability_card rows limit a p sigma x hrows hlimit ha hsm hσ)
  have ht (a p sigma e : ℕ) (ha : 0 < a) (hp : p.Prime) (hsm : smoothBelow p a)
      (hσ : divisorSum a = sigma) : momentScale*classCount (a*p^e) p x ≤
        x*(prunedBandParams rows rankUpper limit bandStart cap start stop smoothLimit threshold).remainder a p sigma e := by
    change _ ≤ x * (prunedPrepareClass rows limit bandStart cap (.remainder a p sigma e)).score rankUpper start stop
    rw [prunedPrepareClass]
    split
    · rename_i h
      simp [classCount_zero_of_lt ((hstop.trans hcap).trans_lt h)]
    · split
      · exact hrRaw (a*p^e) p
      · exact preparedRisk_valid (Nat.mul_pos ha (pow_pos hp.pos _)) hb (hbs.trans hx) hstop
          (saturatedProbability_card rows limit a p sigma e x hrows hlimit ha hp hsm hσ)
  have hroot : classCount 1 2 x = count x := by simpa [classCount] using root_count x
  rw [← hroot]
  exact coverClasses_valid _ x hr he ht hschedule 1 1 (by decide)
    (by simp [smoothBelow]) (by decide +kernel)

private theorem prunedPreparedCost_eq (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (limit bandStart cap start stop smoothLimit threshold : ℕ) (leaf : ClassLeaf) :
    (prunedPrepareClass rows limit bandStart cap leaf).score rankUpper start stop =
      leaf.cost (prunedBandParams rows rankUpper limit bandStart cap start stop smoothLimit threshold) := by
  cases leaf <;> rfl

end


private def schedule3203 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
  587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
  991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
  1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
  1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
  1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429,
  1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
  1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871,
  1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
  1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089,
  2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221,
  2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339,
  2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
  2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579,
  2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
  2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
  2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909,
  2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041,
  3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
  3191, 3203 ]

private theorem joinFilteredRange (test : ℕ → Bool) (schedule : List ℕ)
    (start length remaining offset count : ℕ)
    (first : (schedule.drop offset).take count = (List.range' start length).filter test)
    (rest : schedule.drop (offset+count) = (List.range' (start+length) remaining).filter test) :
    schedule.drop offset = (List.range' start (length+remaining)).filter test := by
  rw [← List.take_append_drop count (schedule.drop offset), first, List.drop_drop, rest,
    ← List.filter_append, List.range'_append_1]


set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block3 :
    (schedule3203.drop 0).take 17 =
      (List.range' 3 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block67 :
    (schedule3203.drop 17).take 13 =
      (List.range' 67 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block131 :
    (schedule3203.drop 30).take 13 =
      (List.range' 131 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block195 :
    (schedule3203.drop 43).take 11 =
      (List.range' 195 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block259 :
    (schedule3203.drop 54).take 11 =
      (List.range' 259 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block323 :
    (schedule3203.drop 65).take 10 =
      (List.range' 323 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block387 :
    (schedule3203.drop 75).take 11 =
      (List.range' 387 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block451 :
    (schedule3203.drop 86).take 10 =
      (List.range' 451 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block515 :
    (schedule3203.drop 96).take 9 =
      (List.range' 515 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block579 :
    (schedule3203.drop 105).take 10 =
      (List.range' 579 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block643 :
    (schedule3203.drop 115).take 10 =
      (List.range' 643 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block707 :
    (schedule3203.drop 125).take 10 =
      (List.range' 707 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block771 :
    (schedule3203.drop 135).take 9 =
      (List.range' 771 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block835 :
    (schedule3203.drop 144).take 9 =
      (List.range' 835 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block899 :
    (schedule3203.drop 153).take 8 =
      (List.range' 899 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block963 :
    (schedule3203.drop 161).take 10 =
      (List.range' 963 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1027 :
    (schedule3203.drop 171).take 9 =
      (List.range' 1027 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1091 :
    (schedule3203.drop 180).take 10 =
      (List.range' 1091 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1155 :
    (schedule3203.drop 190).take 8 =
      (List.range' 1155 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1219 :
    (schedule3203.drop 198).take 8 =
      (List.range' 1219 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1283 :
    (schedule3203.drop 206).take 10 =
      (List.range' 1283 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1347 :
    (schedule3203.drop 216).take 6 =
      (List.range' 1347 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1411 :
    (schedule3203.drop 222).take 10 =
      (List.range' 1411 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1475 :
    (schedule3203.drop 232).take 9 =
      (List.range' 1475 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1539 :
    (schedule3203.drop 241).take 10 =
      (List.range' 1539 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1603 :
    (schedule3203.drop 251).take 9 =
      (List.range' 1603 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1667 :
    (schedule3203.drop 260).take 8 =
      (List.range' 1667 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1731 :
    (schedule3203.drop 268).take 9 =
      (List.range' 1731 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1795 :
    (schedule3203.drop 277).take 5 =
      (List.range' 1795 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1859 :
    (schedule3203.drop 282).take 10 =
      (List.range' 1859 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1923 :
    (schedule3203.drop 292).take 6 =
      (List.range' 1923 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block1987 :
    (schedule3203.drop 298).take 10 =
      (List.range' 1987 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2051 :
    (schedule3203.drop 308).take 10 =
      (List.range' 2051 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2115 :
    (schedule3203.drop 318).take 7 =
      (List.range' 2115 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2179 :
    (schedule3203.drop 325).take 7 =
      (List.range' 2179 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2243 :
    (schedule3203.drop 332).take 9 =
      (List.range' 2243 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2307 :
    (schedule3203.drop 341).take 8 =
      (List.range' 2307 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2371 :
    (schedule3203.drop 349).take 10 =
      (List.range' 2371 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2435 :
    (schedule3203.drop 359).take 7 =
      (List.range' 2435 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2499 :
    (schedule3203.drop 366).take 8 =
      (List.range' 2499 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2563 :
    (schedule3203.drop 374).take 6 =
      (List.range' 2563 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2627 :
    (schedule3203.drop 380).take 10 =
      (List.range' 2627 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2691 :
    (schedule3203.drop 390).take 11 =
      (List.range' 2691 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2755 :
    (schedule3203.drop 401).take 7 =
      (List.range' 2755 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2819 :
    (schedule3203.drop 408).take 8 =
      (List.range' 2819 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2883 :
    (schedule3203.drop 416).take 7 =
      (List.range' 2883 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block2947 :
    (schedule3203.drop 423).take 7 =
      (List.range' 2947 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block3011 :
    (schedule3203.drop 430).take 8 =
      (List.range' 3011 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block3075 :
    (schedule3203.drop 438).take 7 =
      (List.range' 3075 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203Block3139 :
    (schedule3203.drop 445).take 6 =
      (List.range' 3139 64).filter (testPrimeUpTo 57) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem schedule3203From3203 :
    schedule3203.drop 451 =
      (List.range' 3203 1).filter (testPrimeUpTo 57) := by decide +kernel

private theorem schedule3203From3139 :
    schedule3203.drop 445 = (List.range' 3139 65).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 3139 64 1 445 6
    schedule3203Block3139 schedule3203From3203

private theorem schedule3203From3075 :
    schedule3203.drop 438 = (List.range' 3075 129).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 3075 64 65 438 7
    schedule3203Block3075 schedule3203From3139

private theorem schedule3203From3011 :
    schedule3203.drop 430 = (List.range' 3011 193).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 3011 64 129 430 8
    schedule3203Block3011 schedule3203From3075

private theorem schedule3203From2947 :
    schedule3203.drop 423 = (List.range' 2947 257).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2947 64 193 423 7
    schedule3203Block2947 schedule3203From3011

private theorem schedule3203From2883 :
    schedule3203.drop 416 = (List.range' 2883 321).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2883 64 257 416 7
    schedule3203Block2883 schedule3203From2947

private theorem schedule3203From2819 :
    schedule3203.drop 408 = (List.range' 2819 385).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2819 64 321 408 8
    schedule3203Block2819 schedule3203From2883

private theorem schedule3203From2755 :
    schedule3203.drop 401 = (List.range' 2755 449).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2755 64 385 401 7
    schedule3203Block2755 schedule3203From2819

private theorem schedule3203From2691 :
    schedule3203.drop 390 = (List.range' 2691 513).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2691 64 449 390 11
    schedule3203Block2691 schedule3203From2755

private theorem schedule3203From2627 :
    schedule3203.drop 380 = (List.range' 2627 577).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2627 64 513 380 10
    schedule3203Block2627 schedule3203From2691

private theorem schedule3203From2563 :
    schedule3203.drop 374 = (List.range' 2563 641).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2563 64 577 374 6
    schedule3203Block2563 schedule3203From2627

private theorem schedule3203From2499 :
    schedule3203.drop 366 = (List.range' 2499 705).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2499 64 641 366 8
    schedule3203Block2499 schedule3203From2563

private theorem schedule3203From2435 :
    schedule3203.drop 359 = (List.range' 2435 769).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2435 64 705 359 7
    schedule3203Block2435 schedule3203From2499

private theorem schedule3203From2371 :
    schedule3203.drop 349 = (List.range' 2371 833).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2371 64 769 349 10
    schedule3203Block2371 schedule3203From2435

private theorem schedule3203From2307 :
    schedule3203.drop 341 = (List.range' 2307 897).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2307 64 833 341 8
    schedule3203Block2307 schedule3203From2371

private theorem schedule3203From2243 :
    schedule3203.drop 332 = (List.range' 2243 961).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2243 64 897 332 9
    schedule3203Block2243 schedule3203From2307

private theorem schedule3203From2179 :
    schedule3203.drop 325 = (List.range' 2179 1025).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2179 64 961 325 7
    schedule3203Block2179 schedule3203From2243

private theorem schedule3203From2115 :
    schedule3203.drop 318 = (List.range' 2115 1089).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2115 64 1025 318 7
    schedule3203Block2115 schedule3203From2179

private theorem schedule3203From2051 :
    schedule3203.drop 308 = (List.range' 2051 1153).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 2051 64 1089 308 10
    schedule3203Block2051 schedule3203From2115

private theorem schedule3203From1987 :
    schedule3203.drop 298 = (List.range' 1987 1217).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1987 64 1153 298 10
    schedule3203Block1987 schedule3203From2051

private theorem schedule3203From1923 :
    schedule3203.drop 292 = (List.range' 1923 1281).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1923 64 1217 292 6
    schedule3203Block1923 schedule3203From1987

private theorem schedule3203From1859 :
    schedule3203.drop 282 = (List.range' 1859 1345).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1859 64 1281 282 10
    schedule3203Block1859 schedule3203From1923

private theorem schedule3203From1795 :
    schedule3203.drop 277 = (List.range' 1795 1409).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1795 64 1345 277 5
    schedule3203Block1795 schedule3203From1859

private theorem schedule3203From1731 :
    schedule3203.drop 268 = (List.range' 1731 1473).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1731 64 1409 268 9
    schedule3203Block1731 schedule3203From1795

private theorem schedule3203From1667 :
    schedule3203.drop 260 = (List.range' 1667 1537).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1667 64 1473 260 8
    schedule3203Block1667 schedule3203From1731

private theorem schedule3203From1603 :
    schedule3203.drop 251 = (List.range' 1603 1601).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1603 64 1537 251 9
    schedule3203Block1603 schedule3203From1667

private theorem schedule3203From1539 :
    schedule3203.drop 241 = (List.range' 1539 1665).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1539 64 1601 241 10
    schedule3203Block1539 schedule3203From1603

private theorem schedule3203From1475 :
    schedule3203.drop 232 = (List.range' 1475 1729).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1475 64 1665 232 9
    schedule3203Block1475 schedule3203From1539

private theorem schedule3203From1411 :
    schedule3203.drop 222 = (List.range' 1411 1793).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1411 64 1729 222 10
    schedule3203Block1411 schedule3203From1475

private theorem schedule3203From1347 :
    schedule3203.drop 216 = (List.range' 1347 1857).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1347 64 1793 216 6
    schedule3203Block1347 schedule3203From1411

private theorem schedule3203From1283 :
    schedule3203.drop 206 = (List.range' 1283 1921).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1283 64 1857 206 10
    schedule3203Block1283 schedule3203From1347

private theorem schedule3203From1219 :
    schedule3203.drop 198 = (List.range' 1219 1985).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1219 64 1921 198 8
    schedule3203Block1219 schedule3203From1283

private theorem schedule3203From1155 :
    schedule3203.drop 190 = (List.range' 1155 2049).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1155 64 1985 190 8
    schedule3203Block1155 schedule3203From1219

private theorem schedule3203From1091 :
    schedule3203.drop 180 = (List.range' 1091 2113).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1091 64 2049 180 10
    schedule3203Block1091 schedule3203From1155

private theorem schedule3203From1027 :
    schedule3203.drop 171 = (List.range' 1027 2177).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 1027 64 2113 171 9
    schedule3203Block1027 schedule3203From1091

private theorem schedule3203From963 :
    schedule3203.drop 161 = (List.range' 963 2241).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 963 64 2177 161 10
    schedule3203Block963 schedule3203From1027

private theorem schedule3203From899 :
    schedule3203.drop 153 = (List.range' 899 2305).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 899 64 2241 153 8
    schedule3203Block899 schedule3203From963

private theorem schedule3203From835 :
    schedule3203.drop 144 = (List.range' 835 2369).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 835 64 2305 144 9
    schedule3203Block835 schedule3203From899

private theorem schedule3203From771 :
    schedule3203.drop 135 = (List.range' 771 2433).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 771 64 2369 135 9
    schedule3203Block771 schedule3203From835

private theorem schedule3203From707 :
    schedule3203.drop 125 = (List.range' 707 2497).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 707 64 2433 125 10
    schedule3203Block707 schedule3203From771

private theorem schedule3203From643 :
    schedule3203.drop 115 = (List.range' 643 2561).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 643 64 2497 115 10
    schedule3203Block643 schedule3203From707

private theorem schedule3203From579 :
    schedule3203.drop 105 = (List.range' 579 2625).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 579 64 2561 105 10
    schedule3203Block579 schedule3203From643

private theorem schedule3203From515 :
    schedule3203.drop 96 = (List.range' 515 2689).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 515 64 2625 96 9
    schedule3203Block515 schedule3203From579

private theorem schedule3203From451 :
    schedule3203.drop 86 = (List.range' 451 2753).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 451 64 2689 86 10
    schedule3203Block451 schedule3203From515

private theorem schedule3203From387 :
    schedule3203.drop 75 = (List.range' 387 2817).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 387 64 2753 75 11
    schedule3203Block387 schedule3203From451

private theorem schedule3203From323 :
    schedule3203.drop 65 = (List.range' 323 2881).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 323 64 2817 65 10
    schedule3203Block323 schedule3203From387

private theorem schedule3203From259 :
    schedule3203.drop 54 = (List.range' 259 2945).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 259 64 2881 54 11
    schedule3203Block259 schedule3203From323

private theorem schedule3203From195 :
    schedule3203.drop 43 = (List.range' 195 3009).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 195 64 2945 43 11
    schedule3203Block195 schedule3203From259

private theorem schedule3203From131 :
    schedule3203.drop 30 = (List.range' 131 3073).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 131 64 3009 30 13
    schedule3203Block131 schedule3203From195

private theorem schedule3203From67 :
    schedule3203.drop 17 = (List.range' 67 3137).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 67 64 3073 17 13
    schedule3203Block67 schedule3203From131

private theorem schedule3203From3 :
    schedule3203.drop 0 = (List.range' 3 3201).filter (testPrimeUpTo 57) :=
  joinFilteredRange _ _ 3 64 3137 0 17
    schedule3203Block3 schedule3203From67

private theorem schedule3203_ok : schedule3203 = primeSchedule (testPrimeUpTo 57) 3203 :=
  schedule3203From3

private theorem schedule3203_chain : PrimeChain 2 schedule3203 := by
  rw [schedule3203_ok]
  exact primeSchedule_chain (testPrimeUpTo 57) 3203 (by decide) (fun q hq ↦ testPrimeUpTo_correct (by omega))


section

private def certifyIntervals (rate : ℕ → ℕ → ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | left, [] => decide (left = cap)
  | left, stop::rest =>
    decide (left < stop ∧ stop ≤ cap ∧ 7254*rate (left+1) stop ≤ 1810*momentScale) &&
      certifyIntervals rate cap stop rest

private theorem certifyIntervals_cons {rate : ℕ → ℕ → ℕ} {cap left stop : ℕ} {rest : List ℕ}
    (hleft : left < stop) (hcap : stop ≤ cap)
    (hscore : 7254*rate (left+1) stop ≤ 1810*momentScale)
    (hrest : certifyIntervals rate cap stop rest = true) :
    certifyIntervals rate cap left (stop::rest) = true := by
  simp [certifyIntervals, hleft, hcap, hscore, hrest]

private theorem certifyIntervals_valid (rate : ℕ → ℕ → ℕ) (cap left : ℕ) (ends : List ℕ)
    (hrate : ∀ l r x : ℕ, left < l → l ≤ x → x ≤ r → r ≤ cap → momentScale*count x ≤ x*rate l r)
    (hc : certifyIntervals rate cap left ends = true) (x : ℕ) (hx : left < x) (hcap : x ≤ cap) :
    OMA.S_oeis_a342100.rho x ≤ OMA.S_oeis_a342100.rho 7254 := by
  induction ends generalizing left with
  | nil =>
    have he : left = cap := of_decide_eq_true hc
    omega
  | cons stop rest ih =>
    simp only [certifyIntervals, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hls, hsc, hb⟩, hrest⟩ := hc
    by_cases hxs : x ≤ stop
    · exact rho_le_of_total_bound (by omega) (hrate (left+1) stop x (by omega) hx hxs hsc) hb
    · exact ih stop (fun l r y h₁ h₂ h₃ h₄ ↦ hrate l r y (Nat.lt_trans hls h₁) h₂ h₃ h₄)
        hrest (by omega)

private structure BandPlan where
  cap : ℕ
  intervals : List ℕ

private def certifyBands (rate : ℕ → ℕ → ℕ → ℕ → ℕ) (target : ℕ) : ℕ → List BandPlan → Bool
  | left, [] => decide (left = target)
  | left, band::rest =>
    decide (left < band.cap) && certifyIntervals (rate left band.cap) band.cap left band.intervals &&
      certifyBands rate target band.cap rest

private theorem certifyBands_cons {rate : ℕ → ℕ → ℕ → ℕ → ℕ} {target left : ℕ}
    {band : BandPlan} {rest : List BandPlan} (hleft : left < band.cap)
    (hband : certifyIntervals (rate left band.cap) band.cap left band.intervals = true)
    (hrest : certifyBands rate target band.cap rest = true) :
    certifyBands rate target left (band::rest) = true := by
  simp [certifyBands, hleft, hband, hrest]

private theorem certifyBands_valid (rate : ℕ → ℕ → ℕ → ℕ → ℕ) (base target : ℕ)
    (bands : List BandPlan)
    (hrate : ∀ left cap l r x : ℕ, base ≤ left → left < l → l ≤ x → x ≤ r → r ≤ cap →
      momentScale*count x ≤ x*rate left cap l r)
    (hc : certifyBands rate target base bands = true) (x : ℕ) (hx : base < x) (htop : x ≤ target) :
    OMA.S_oeis_a342100.rho x ≤ OMA.S_oeis_a342100.rho 7254 := by
  induction bands generalizing base with
  | nil =>
    have he : base = target := of_decide_eq_true hc
    omega
  | cons band rest ih =>
    simp only [certifyBands, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hbc, hb⟩, hrest⟩ := hc
    by_cases hxcap : x ≤ band.cap
    · exact certifyIntervals_valid (rate base band.cap) band.cap base band.intervals
        (fun l r y ↦ hrate base band.cap l r y (Nat.le_refl _)) hb x hx hxcap
    · exact ih band.cap (fun left cap l r y hl ↦ hrate left cap l r y (Nat.le_trans (Nat.le_of_lt hbc) hl))
        hrest (by omega)

private def eagerPrunedBandScore (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (schedule : List ℕ) (limit smoothLimit threshold left cap start stop : ℕ) : ℕ :=
  eagerCoverClasses
    (prunedBandParams rows rankUpper limit (left+1) cap start stop smoothLimit threshold)
    schedule 2 1 1

private theorem eagerPrunedBandScore_valid (rows : ℕ → MomentRow) (rankUpper : Wheel → ℕ → ℕ)
    (schedule : List ℕ) (limit smoothLimit threshold left cap start stop x : ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hrank : ∀ w ∈ roughWheels, ∀ n : ℕ, roughCount w.modulus n ≤ rankUpper w n)
    (hlimit : 0 < limit) (hschedule : PrimeChain 2 schedule)
    (hl : left < start) (hx : start ≤ x) (hs : x ≤ stop) (hc : stop ≤ cap) :
    momentScale*count x ≤ x*eagerPrunedBandScore rows rankUpper schedule limit smoothLimit threshold left cap start stop := by
  simpa only [eagerPrunedBandScore, eagerCoverClasses_eq] using
    prunedBandParams_valid rows rankUpper limit (left+1) cap start stop smoothLimit threshold x
      hrows hrank hlimit (by omega) hl hx hs hc schedule hschedule

end

section

private inductive BandJob where
  | leaf (data : ClassLeaf)
  | subtree (p a sigma : ℕ)

deriving instance DecidableEq for ClassLeaf
deriving instance DecidableEq for BandJob

private def BandJob.value (params : ClassBounds) (rest : List ℕ) : BandJob → ℕ
  | .leaf data => data.cost params
  | .subtree p a sigma => eagerCoverClasses params rest p a sigma

private def bandPowerJobs (child : ℕ → List BandJob) (a p sigma smoothLimit : ℕ) : ℕ → ℕ → List BandJob
  | 0, e => [.leaf (.remainder a p sigma e)]
  | fuel+1, e =>
    let d := a*p^e
    if 2*d ≤ sigma*geometric p (e+1) then [.leaf (.rich d p)]
    else if smoothLimit < d*p then child e ++ [.leaf (.remainder a p sigma (e+1))]
    else child e ++ bandPowerJobs child a p sigma smoothLimit fuel (e+1)

private theorem bandPowerJobs_sum (params : ClassBounds) (rest : List ℕ)
    (child : ℕ → List BandJob) (a p sigma smoothLimit fuel e : ℕ) :
    ((bandPowerJobs child a p sigma smoothLimit fuel e).map (BandJob.value params rest)).sum =
      eagerPowerBound (fun d ↦ params.rich d p)
        (fun i ↦ ((child i).map (BandJob.value params rest)).sum)
        (params.remainder a p sigma) a p sigma smoothLimit fuel e := by
  induction fuel generalizing e with
  | zero => simp [bandPowerJobs, BandJob.value, ClassLeaf.cost, eagerPowerBound]
  | succ fuel ih =>
    rw [bandPowerJobs, eagerPowerBound]
    simp only [withNat_spec]
    split
    · simp [BandJob.value, ClassLeaf.cost]
    · split
      · simp [BandJob.value, ClassLeaf.cost]
      · simp only [List.map_append, List.sum_append, ih]

private def bandJobs (stop : ℕ → ℕ → ℕ → Bool) (smoothLimit exponentFuel : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → List BandJob
  | 0, _, p, a, sigma => [.subtree p a sigma]
  | _+1, [], p, a, sigma => [.leaf (.deficient a p sigma)]
  | depth+1, q::rest, p, a, sigma =>
    if 2*a ≤ sigma then [.leaf (.rich a p)]
    else if stop a p sigma then [.leaf (.deficient a p sigma)]
    else bandPowerJobs
      (fun e ↦ withNat (a*p^e) fun factor ↦ withNat (sigma*geometric p (e+1)) fun sig ↦
        bandJobs stop smoothLimit exponentFuel depth rest q factor sig)
      a p sigma smoothLimit exponentFuel 0

private theorem bandJobs_sum (params : ClassBounds) (depth : ℕ) (rest : List ℕ) (p a sigma : ℕ) :
    ((bandJobs params.stop params.smoothLimit params.exponentFuel depth rest p a sigma).map
      (BandJob.value params (rest.drop depth))).sum = eagerCoverClasses params rest p a sigma := by
  induction depth generalizing rest p a sigma with
  | zero => simp [bandJobs, BandJob.value]
  | succ depth ih =>
    cases rest with
    | nil => simp [bandJobs, BandJob.value, ClassLeaf.cost, eagerCoverClasses]
    | cons q rest =>
      rw [bandJobs, eagerCoverClasses]
      split
      · simp [BandJob.value, ClassLeaf.cost]
      split
      · simp [BandJob.value, ClassLeaf.cost]
      · rw [bandPowerJobs_sum]
        simp only [withNat_spec, List.drop_succ_cons, ih]

end

def nibbleOnes (n : ℕ) : ℕ := n % 2 + n / 2 % 2 + n / 4 % 2 + n / 8 % 2

def sixteenOnes (n : ℕ) : ℕ :=
  nibbleOnes n + nibbleOnes (n >>> 4) + nibbleOnes (n >>> 8) + nibbleOnes (n >>> 12)

/-- Each 32-bit block stores the prefix count and the next 16 coprimality bits. -/
def packedWheelCount (table n : ℕ) : ℕ :=
  let word := table >>> (32 * (n / 16))
  let initial := word % 65536
  let memberships := (word >>> 16) % (2 ^ (n % 16))
  initial + sixteenOnes memberships

def certifyWheelRanks (wheel : ℕ) (rank : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | steps + 1 =>
    let n := start + steps + 1
    decide (rank n = rank (n - 1) + if wheel.Coprime n then 1 else 0) &&
      certifyWheelRanks wheel rank start steps

theorem certifyWheelRanks_valid (wheel : ℕ) (rank : ℕ → ℕ) (start steps : ℕ)
    (checked : certifyWheelRanks wheel rank start steps = true) :
    ∀ n, start < n → n ≤ start + steps →
      rank n = rank (n - 1) + if wheel.Coprime n then 1 else 0 := by
  induction steps with
  | zero =>
    intro n hlo hhi
    omega
  | succ steps ih =>
    simp only [certifyWheelRanks, Bool.and_eq_true, decide_eq_true_eq] at checked
    intro n hlo hhi
    by_cases h : n = start + steps + 1
    · subst n
      exact checked.1
    · exact ih checked.2 n hlo (by omega)

def wheel53Modulus : ℕ := 32589158477190044730

def packedWheel53 : ℕ := 0x450411360100113510401133040011325104112e0011112c4000112b0040112a144011274110112410051121040011200404111e1105111a0000111a0114111700001117044111140400111340041111000011114510110d1040110b140111084004110611051102044110ff001410fd004510fa005010f8450010f5400110f3001110f1040010f0514010ec001010eb040010ea504010e7100010e6400010e5500010e3005010e1440410de110410db101010d9450410d5410110d2140110cf010410cd004010cc141010c9041010c7400110c5000110c4400410c2410410bf045110bb001410b9014010b7004010b6010010b5004110b3101010b1050010af014010ad100110ab450010a8000410a7004010a6400410a4410110a1040010a00410109e1141109a0000109a401410974001109504501092040010911140108e0001108d0110108b10451087100010864000108501041083001110814404107e1004107c1040107a011010784141107414101071010010701044106d0411106a441010674044106400001064011010625101105e0041105c44041059100510560000105604041054014010521050104f0500104d4100104b14101048401010460041104404401042401010401105103c0000103c4000103b1045103700501035051410314140102e1001102c0104102a0000102a101010280410102610441023144010200104101e4101101b04101019401010170104101510501012440010104101100d0401100b0000100b5140100704011005041010031001100114000fff00140ffd10010ffb00400ffa44000ff800040ff710500ff400000ff441010ff104100fef00040fee41040feb10100fe901000fe850050fe410010fe200040fe140040fdf04110fdc04140fd901410fd600000fd605100fd300410fd110410fce05040fcb00440fc904010fc740000fc650000fc414000fc241140fbe40000fbd00400fbc44100fb901410fb610000fb500140fb301410fb004410fad04000fac11000faa04000fa904100fa710040fa500010fa441140fa011000f9e04500f9b04000f9a00050f9810500f9540040f9301410f9010000f8f04000f8e41440f8a10110f8740000f8600050f8404400f8200000f8250000f8004010f7e04040f7c10050f7910100f7740140f7401400f7214400f6f00040f6e01040f6c04110f6941000f6740450f6300400f6201100f6000040f5f04000f5e40140f5b11410f5700400f5605100f5340010f5114410f4d05040f4a00000f4a10000f4904100f4700440f4500010f4441040f4151050f3c00110f3a00140f3801410f3500100f3440100f3241000f3014100f2d04000f2c50440f2804000f2705100f2410010f2210410f1f01100f1d40040f1b00510f1840000f1711040f1400400f1341000f1140000f1014510f0b01040f0900440f0714000f0544100f0240440eff14000efd40140efa11040ef700110ef500040ef410400ef210400ef044000eee40410eeb10110ee805040ee511040ee210000ee105000edf50000edd00010edc40140ed901010ed704500ed400100ed300040ed200100ed104140ece41400ecb04500ec800040ec700400ec610000ec505000ec350450ebe00410ebc01100eba01040eb800000eb844040eb510010eb310000eb241040eaf41410eab04500ea800000ea851000ea510110ea244100e9f00010e9e04400e9c00040e9b41010e9804410e9540040e9310440e9000500e8e45100e8a00000e8a04110e8705000e8541040e8210100e8041000e7e40050e7b04000e7a00000e7a50040e7700010e7640140e7301400e7100100e7004000e6f41410e6b00010e6a05000e6810440e6500110e6344100e6010400e5e04410e5b40000e5a01050e5704100e5500040e5400050e5210400e5045100e4c01410e4910100e4704000e4651400e4204010e4001000e3f00400e3e00400e3d00140e3b40050e3800110e3604140e3300040e3200500e3041040e2d40010e2b14100e2801040e2641440e2200000e2241000e2010400e1e14010e1b40140e1851010e1400410e1204100e1010010e0e10400e0c45000e0900400e0800010e0705040e0411400e0114100dfe45000dfb50000df900410df701040df540000df400500df240000df111050ded10100deb04000dea00010de900110de705040de440400de204010de001100dde40410ddb10400dd941040dd600040dd500100dd404040dd201010dd010500dcd01140dca40000dc914500dc505000dc310040dc104010dbf44000dbd10410dba04410db701100db511000db304410db044040dad10040dab10100da941140da501000da410110da100040da050000d9e14010d9b00100d9a40440d9714000d9541000d9350010d9000110d8e04000d8d11410d8900000d8904100d8741410d8304010d8105040d7e40040d7c10100d7a00100d7900400d7810010d7641040d7311040d7004410d6d00100d6c01050d6900500d6745100d6301400d6104110d5e00040d5d00400d5c00010d5b01100d5950410d5510400d5340100d5140050d4e00110d4c40000d4b10400d4910500d4644040d4301000d4214500d3e00040d3d01000d3c10100d3a44100d3710050d3400000d3440140d3140050d2e04410d2b04000d2a00410d2810400d2601000d2540010d2300410d2100040d2011400d1d14110d1900000d1950050d1504410d1201100d1040050d0d04500d0a04000d0901050d0610000d0504040d0341400d0000500cfe01000cfd51000cfa14000cf844000cf610400cf410410cf100100cf001040cee04100cec40040cea11000ce810400ce641140ce201010ce010000cdf05000cdd00440cdb00100cda44100cd750440cd300010cd201100cd010000ccf04400ccd00140ccb10400cc900400cc804140cc500400cc404110cc101000cc050040cbd00010cbc41000cba00010cb914400cb640100cb441000cb204100cb000140cae01040cac00400cab05140ca701410ca414410ca004040c9e10400c9c10110c9944000c9710440c9400410c9241000c9011040c8d00100c8c00100c8b01400c8910500c8604100c8440410c8110110c7e00040c7d01440c7a04100c7801000c7710000c7610410c7301040c7150010c6e00400c6d44100c6a01400c6810500c6544040c6200010c6114400c5e01040c5c41040c5910000c5845100c5410050c5114000c4f00100c4e11010c4b00010c4a00040c4901400c4700400c4641000c4440410c4100510c3e05040c3b10000c3a04100c3845000c3540010c3314000c3140100c2f00050c2d00000c2d04000c2c11050c2810100c2640100c2440400c2204500c1f05000c1d50000c1b04000c1a41000c1840450c1410010c1240140c0f11040c0c04410c0944000c0711050c0300400c0241000c0041000bfe04100bfc00000bfc51400bf814110bf400000bf400010bf304410bf000040bef41010bec00010beb40140be810410be510100be345040bdf00400bde10410bdb04040bd950000bd714100bd401100bd200050bd014400bcd00100bcc50040bc904000bc844140bc410450bc000100bbf00100bbe41010bbb00000bbb05000bb910440bb610010bb441100bb110440bae04400bac00040bab40040ba904510ba540140ba200400ba100100ba040100b9e01410b9b10010b9904000b9851040b9400110b9204000b9150000b8f14010b8c41040b8940040b8700500b8544040b8210440b7f10400b7d01040b7b01000b7a00410b7801000b7700400b7604100b7405100b7140440b6e04010b6c40100b6a51010b6604500b6304000b6210400b6010400b5e05100b5b40010b5900100b5804040b5601000b5510110b5240000b5140010b4f14010b4c40140b4941010b4604500b4300000b4311050b3f10100b3d44140b3941010b3604000b3501000b3401000b3304010b3141100b2e50450b2900000b2901040b2710040b2504510b2140000b2011040b1d10500b1a00040b1940400b1704100b1505000b1301440b1014010b0d44100b0a10440b0700010b0600040b0510010b0300400b0204140aff00000aff10400afd45140af801000af710500af404040af240040af004010aee01000aed00450aea00400ae941000ae701010ae500110ae304040ae101440ade00100add01140ada00410ad814410ad404000ad350440acf10100acd41000acb00440ac904010ac740040ac500040ac400410ac240000ac101440abe10500abb40100ab901010ab714010ab400040ab351040aaf00100aae05100aab40000aaa14400aa741100aa410010aa200510a9f04100a9d10440a9a00000a9a41040a9740000a9610100a9401000a9301440a9014000a8e05000a8c40410a8910010a8700140a8540010a8304110a8004140a7d11000a7b00400a7a40040a7840000a7710500a7404040a7211400a6f04100a6d05000a6b50050a6700400a6641000a6401050a6104400a5f04100a5d10450a5910100a5704100a5501010a5300510a5000040a4f41400a4c04010a4a40100a4810050a4500410a4301040a4110000a4000100a3f40000a3e01040a3c10000a3b41040a3800410a3610500a3305000a3140440a2e10110a2b04100a2950410a2500410a2301140a2051000a1d04000a1c44140a1810400a1600000a1605100a1301400a1110500a0e05000a0c01040a0a04010a0801100a0640040a0414400a0140000a00510009fd041109fa001409f8000109f7001009f6041009f4414109f0100009ef040409ed504009ea001109e8410009e6000409e5140109e2400409e0000009e0045109dc400409da000109d9005009d7050009d5014009d3040009d2000409d1110409ce041109cb011009c9104009c7044109c4410009c2500409bf004109bd401009bb000409ba100009b9010009b8000109b7044009b5000009b5410009b3140009b1451009ad504009aa100109a8000409a7110409a4045109a00404099e1041099b1000099a040409984001099610100994010409920144098f1001098d4100098b100109891440098601100984410509800440097e4010097c0100097b101009794014097641410972000109710500096f5000096d1401096a45000967004009661000096500140963110409600050095e0404095c11050958005009564004095401010952104009500400094f5004094c1400094a400009495040094600410944001409421101093f0001093e4400093c0005093a00100939051009360000093604510932010009315100092e1411092a00100929400409271000092641100923010509200411091d4400091b014509170040091605000914014109111441090d0004090c4040090a1010090841100905000409041440090100000901410008ff004008fe400408fc014508f8005008f6410008f4414008f1001108ef000408ee114408ea041008e8001008e7004008e6104108e3011408e0100508dd004108db041408d8010408d6000008d6410408d3410008d1005108ce010408cc404408c9000008c9041008c7504108c3040008c2401408bf100008be044008bc041008ba010008b9100008b8451408b3000108b2101108af050008ad114008aa040008a9440008a7000408a6144108a2010408a04005089d0050089b0000089b104108981000089744140893400108910411088e0500088c0000088c1001088a05000888504408841000088340000882100008810041087f0404087d1101087a00500878410008760041087414400871040008701004086e1401086b401008695041086504400863011408605100085d0401085b0004085a10410857005008550014085300400852004108500404084e4104084b10010849411008464005084310000842010008414105083d0410083b440008391041083600100835051408314100082f0400082e0004082d504408291001082745000824100408220441081f0000081f5001081c0441081940100817004008161040081401100812010108100410080e0404080c4004080a00100809051008064041080310010801401407fe400507fb004107f9440407f6014007f4105007f1440407ee410107eb140107e8010007e7410407e4001007e3050007e1500507dd040107db000407da100507d7041107d4001007d3110007d1004007d0411007cd000007cd005007cb010007ca104407c7141107c3040007c2000107c1044007bf411407bb410407b8040007b7441007b4110407b1100007b0440407ad404107aa041107a7040407a5110007a3140007a1040007a01005079d1040079b41140797100007960001079540040793000507911050078e4110078b4040078904400787010007864000078510110782401007804044077d0441077a001407781001077600400775441007720045076f1000076e4410076b014007690000076905040766000007661410076340100761000107601000075f4110075c51010758000007584410075501450751004007500104074e0041074c1001074a05000748500407450011074344000741004007401401073d0104073b500007390451073500140733004507301050072d0000072d4040072b10100729000407285044072400010723050007215041071d1441071940140716000107150001071404040712100407101050070d0100070c4101070900010708010407060140070404100702441006ff104106fc040106fa400006f9110406f6005106f3001006f2004006f1000006f1051406ed400106eb100106e9050006e7000406e6140106e3010006e2500506de100006dd410406da410406d7045006d4440006d2004106d0001006cf441006cc010006cb044006c9010406c7114006c4000106c3450006c0004406be104006bc410006ba100406b8045006b5440406b2110006b0104006ae001406ac010006ab145006a7010006a6504006a3100106a10410069f0044069d0001069c01140699410106960000069640040694104106911010068f0414068c0100068b10410688010006870104068514100682401006804041067d0440067b410006790105067600110674001006731105066f0040066e0514066a40000669044006670104066550000663100106610510065e1040065c1401065940040657000406560411065340000652000506501010064e4400064c40410649141106450400064401400642000106410510063e0001063d0440063b010406391005063600410634001406321144062e0010062d4500062a410006280441062500000625414406211010061f4100061d1045061914000617000006175004061400500612001406100101060e1000060d4504060900410607005106040000060411440600041005fe000005fe500105fb004005fa400005f9410505f5040005f4441005f1014405ee100005ed401405ea004105e8044005e6050005e4014005e2000105e1011005df404405dc004005db411005d8110405d5044005d3040005d2100005d1101005cf011405cc014005ca140005c8040005c7510005c4001005c3440005c1500505bd004105bb000405ba500105b7040105b5041405b2100105b0101005ae050005ac014005aa104005a8050405a5110405a21410059f4010059d4040059b0040059a40100598100405960001059500040594110505900050058e0004058d4040058b044105880400058740440584001105824110057f1004057d1041057a41000578100505750041057300140571004005701000056f4510056b0001056a14000568000405674040056504010563001005621041055f1401055c0100055b50010558000105574404055410440551000005514004054f4101054c04110549010405474044054414100541001005404044053d1400053b40140538110005360051053300000533014105300040052f4010052d4000052c10500529050405260004052510000524440005225005051e1400051c41100519010405170410051544100512014005100010050f4410050c414005090011050701000506500005041001050204000501504504fc100104fa000404f9010004f8040004f7440404f4100504f1004004f0010404ee004104ec045004e9000004e9514004e5141104e1041004df400504dc040004db001004da510004d7044104d4401004d2100504cf104004cd410004cb014004c9041004c7050404c4400404c2141004bf411004bc400104ba104004b8001004b7400504b4000004b4040404b2014504ae001004ad011404aa414004a7100004a6050404a3004004a21011049f4400049d1000049c10410499000404985001049500500493401404900044048e0040048d4500048a010104880411048504000484410404810411047e0110047c1040047a004104780114047540050472005004700010046f1004046d0010046c4500046941010466101004640000046440040462101004604400045e5044045a0000045a00140458410104550411045200000452010004511040044f0114044c4001044a104004480104044611400443140104400100043f4004043d0441043a000404390100043804100436401004341145042f0010042e0414042b0040042a00410428050004260140042404000423041004215001041e1041041b4004041910000418045104140400041310010411001004104104040d0001040c1000040b0000040b510404071401040444100401004403ff044103fc011003fa400103f8044003f6001003f5004403f3105003f0411403ec014003ea141103e6010403e4500403e1041103de411003db000503d9040003d8010003d7010403d5000103d4040003d3110003d1005003cf001403cd010103cb144103c7000403c6000003c6001003c5441003c2100403c0144003bd010403bb010503b8004003b7400003b6014103b3001003b2400003b1014003af100103ad000403ac404403a9041003a7011003a5404103a20441039f4014039c0000039c0010039b4414039711440393005003914100038f0101038d1440038a0004038901400387140003854500038200010381100003804010037e5005037a00410378041403751100037310000372040003714040036f0011036d0504036a114403660001036541000363000503610401035f0110035d0005035b0000035b44100358000003581010035604100354414103500041034e0104034c5140034814000346441003435041033f0041033d0010033c11040339045003360000033610050333004003324014032f0101032d0010032c0500032a510403260410032444100321100003200440031e0004031d1000031c0441031900040318004403161000031541100312014003101411030c0504030940040307101003054100030340440300004002ff001002fe510002fb041002f9401002f7110402f4001002f3051402ef414002ec004002eb010002ea004002e9101102e6051002e3000002e3044102e0400402de500002dc045002d9400002d8010502d5105002d2051002cf404102cc041002ca000002ca004402c8001102c6040002c5104102c2100102c0410002be100402bc001102ba440002b8010002b7101002b5440402b2400102b0040002af000002af410402ac140002aa411002a7004402a5040102a3400002a25005029e0441029b0400029a114002971040029541140291004002901041028d0500028b10400289100002880000028840050285100102834114027f4000027e0050027c4000027b11050277000002774004027500410273005102700504026d5000026b1000026a04100268404002660041026400140262000002620451025e0400025d1105025900000259411402554100025300500251010002501040024e0010024d0410024b10050248044002460004024501010243040102414014023e1005023b0050023905040236010002351001023300000233510002300411022d4000022c4004022a144002274100022501050222000002220414021f1045021b0010021a0000021a4001021804400216050402135044020f0001020e0110020c0040020b1440020801000207500002050411020200040201014101fe000001fe041001fc414001f9101101f6040001f5114001f2040001f1041001ef404101ec104001ea410001e8500401e5005001e3041401e0114001dd104001db040401d9010001d8145101d3010001d2010001d1001001d0400001cf500001cd140101ca400401c8400501c5044101c2041401bf000001bf004001be051401ba000001ba101101b7010401b5004401b3100101b1440001af000101ae000101ad401001ab000101aa044001a8041001a6010101a4100001a3440401a00140019e0000019e0504019b1100019904000198401001961041019300400192400001911104018e0411018b0004018a00050188105001850100018440010182101001800500017e4144017a0411017744100174404501700040016f0100016e1101016b0001016a400401680000016810500165440401620100016100400160000001601104015d0400015c411001590041015704000156411001535104014f0010014e4414014a10000149005001470110014541010142140001400404013e5000013c1010013a44000138000401370001013601000135510501300001012f4004012d0145012900100128401001260040012514010122040401205104011c0410011a0000011a500001181400011601040114100101120051010f4410010c0040010b0040010a4004010801000107144101030000010341040100101000fe050000fc100500f9100000f8001400f6410000f4001000f3041400f0114100ec100000eb440400e8404100e5104000e3040400e1004000e0041100dd450000da400400d8144000d5411400d1400100cf004000ce001000cd104100ca000000ca000000ca414000c7045100c3050400c0500000be040100bc001000bb504100b7100100b5010400b3100400b1040100af400000ae010400ac101000aa411400a6400000a5105000a2050000a04140009d14110099001000984041009504400093010400911101008e0040008d4400008b004500881000008745100083004000821450007e0500007c1004007a001100780110007640440073104000714010006f1004006d0411006a001400681045006400400063051000604141005c0401005a050400571004005510000054050000521044004f0440004d4004004b5101004704410044401400410101003f1010003d4410003a4041003714010034040000331144002f0010002e0510002b5041002704010025411400214004001f0051001c401400191044001610500013050400104001000e14510009010400074144000314000001000000010000000100010000

def packedRecursiveRankUpper (cutoff : ℕ) (wheel : Wheel) (n : ℕ) : ℕ :=
  if wheel.modulus = wheel53Modulus ∧ n ≤ 32768 ∧ n ≤ cutoff then packedWheelCount packedWheel53 n
  else recursiveRankUpper cutoff wheel n

theorem packedWheel53Zero : packedWheelCount packedWheel53 0 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From0 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 0 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From256 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 256 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From512 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 512 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From768 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 768 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From1024 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 1024 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From1280 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 1280 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From1536 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 1536 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From1792 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 1792 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From2048 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 2048 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From2304 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 2304 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From2560 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 2560 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From2816 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 2816 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From3072 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 3072 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From3328 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 3328 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From3584 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 3584 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From3840 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 3840 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From4096 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 4096 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From4352 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 4352 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From4608 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 4608 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From4864 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 4864 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From5120 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 5120 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From5376 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 5376 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From5632 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 5632 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From5888 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 5888 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From6144 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 6144 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From6400 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 6400 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From6656 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 6656 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From6912 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 6912 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From7168 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 7168 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From7424 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 7424 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From7680 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 7680 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From7936 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 7936 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From8192 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 8192 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From8448 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 8448 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From8704 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 8704 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From8960 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 8960 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From9216 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 9216 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From9472 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 9472 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From9728 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 9728 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From9984 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 9984 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From10240 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 10240 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From10496 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 10496 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From10752 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 10752 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From11008 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 11008 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From11264 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 11264 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From11520 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 11520 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From11776 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 11776 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From12032 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 12032 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From12288 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 12288 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From12544 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 12544 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From12800 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 12800 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From13056 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 13056 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From13312 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 13312 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From13568 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 13568 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From13824 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 13824 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From14080 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 14080 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From14336 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 14336 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From14592 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 14592 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From14848 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 14848 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From15104 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 15104 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From15360 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 15360 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From15616 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 15616 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From15872 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 15872 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From16128 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 16128 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From16384 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 16384 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From16640 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 16640 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From16896 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 16896 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From17152 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 17152 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From17408 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 17408 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From17664 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 17664 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From17920 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 17920 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From18176 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 18176 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From18432 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 18432 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From18688 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 18688 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From18944 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 18944 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From19200 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 19200 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From19456 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 19456 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From19712 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 19712 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From19968 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 19968 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From20224 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 20224 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From20480 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 20480 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From20736 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 20736 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From20992 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 20992 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From21248 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 21248 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From21504 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 21504 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From21760 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 21760 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From22016 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 22016 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From22272 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 22272 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From22528 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 22528 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From22784 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 22784 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From23040 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 23040 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From23296 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 23296 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From23552 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 23552 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From23808 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 23808 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From24064 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 24064 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From24320 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 24320 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From24576 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 24576 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From24832 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 24832 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From25088 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 25088 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From25344 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 25344 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From25600 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 25600 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From25856 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 25856 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From26112 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 26112 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From26368 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 26368 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From26624 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 26624 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From26880 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 26880 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From27136 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 27136 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From27392 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 27392 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From27648 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 27648 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From27904 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 27904 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From28160 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 28160 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From28416 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 28416 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From28672 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 28672 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From28928 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 28928 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From29184 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 29184 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From29440 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 29440 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From29696 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 29696 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From29952 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 29952 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From30208 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 30208 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From30464 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 30464 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From30720 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 30720 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From30976 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 30976 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From31232 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 31232 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From31488 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 31488 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From31744 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 31744 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From32000 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 32000 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From32256 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 32256 256 = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem packedWheel53From32512 : certifyWheelRanks wheel53Modulus (packedWheelCount packedWheel53) 32512 256 = true :=
  by decide +kernel

def PackedWheel53Step (n : ℕ) : Prop :=
  packedWheelCount packedWheel53 n = packedWheelCount packedWheel53 (n - 1) +
    if wheel53Modulus.Coprime n then 1 else 0

private theorem joinPackedWheel53Checks (start middle stop : ℕ)
    (lower : ∀ n, start < n → n ≤ middle → PackedWheel53Step n)
    (upper : ∀ n, middle < n → n ≤ stop → PackedWheel53Step n) :
    ∀ n, start < n → n ≤ stop → PackedWheel53Step n := by
  intro n hlo hhi
  by_cases hn : n ≤ middle
  · exact lower n hlo hn
  · exact upper n (by omega) hhi

theorem packedWheel53Steps : ∀ n, 0 < n → n ≤ 32768 → PackedWheel53Step n := by
  have h256 := certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 0 256 packedWheel53From0
  have h512 := joinPackedWheel53Checks 0 256 512 h256 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 256 256 packedWheel53From256)
  have h768 := joinPackedWheel53Checks 0 512 768 h512 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 512 256 packedWheel53From512)
  have h1024 := joinPackedWheel53Checks 0 768 1024 h768 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 768 256 packedWheel53From768)
  have h1280 := joinPackedWheel53Checks 0 1024 1280 h1024 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 1024 256 packedWheel53From1024)
  have h1536 := joinPackedWheel53Checks 0 1280 1536 h1280 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 1280 256 packedWheel53From1280)
  have h1792 := joinPackedWheel53Checks 0 1536 1792 h1536 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 1536 256 packedWheel53From1536)
  have h2048 := joinPackedWheel53Checks 0 1792 2048 h1792 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 1792 256 packedWheel53From1792)
  have h2304 := joinPackedWheel53Checks 0 2048 2304 h2048 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 2048 256 packedWheel53From2048)
  have h2560 := joinPackedWheel53Checks 0 2304 2560 h2304 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 2304 256 packedWheel53From2304)
  have h2816 := joinPackedWheel53Checks 0 2560 2816 h2560 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 2560 256 packedWheel53From2560)
  have h3072 := joinPackedWheel53Checks 0 2816 3072 h2816 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 2816 256 packedWheel53From2816)
  have h3328 := joinPackedWheel53Checks 0 3072 3328 h3072 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 3072 256 packedWheel53From3072)
  have h3584 := joinPackedWheel53Checks 0 3328 3584 h3328 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 3328 256 packedWheel53From3328)
  have h3840 := joinPackedWheel53Checks 0 3584 3840 h3584 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 3584 256 packedWheel53From3584)
  have h4096 := joinPackedWheel53Checks 0 3840 4096 h3840 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 3840 256 packedWheel53From3840)
  have h4352 := joinPackedWheel53Checks 0 4096 4352 h4096 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 4096 256 packedWheel53From4096)
  have h4608 := joinPackedWheel53Checks 0 4352 4608 h4352 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 4352 256 packedWheel53From4352)
  have h4864 := joinPackedWheel53Checks 0 4608 4864 h4608 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 4608 256 packedWheel53From4608)
  have h5120 := joinPackedWheel53Checks 0 4864 5120 h4864 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 4864 256 packedWheel53From4864)
  have h5376 := joinPackedWheel53Checks 0 5120 5376 h5120 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 5120 256 packedWheel53From5120)
  have h5632 := joinPackedWheel53Checks 0 5376 5632 h5376 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 5376 256 packedWheel53From5376)
  have h5888 := joinPackedWheel53Checks 0 5632 5888 h5632 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 5632 256 packedWheel53From5632)
  have h6144 := joinPackedWheel53Checks 0 5888 6144 h5888 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 5888 256 packedWheel53From5888)
  have h6400 := joinPackedWheel53Checks 0 6144 6400 h6144 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 6144 256 packedWheel53From6144)
  have h6656 := joinPackedWheel53Checks 0 6400 6656 h6400 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 6400 256 packedWheel53From6400)
  have h6912 := joinPackedWheel53Checks 0 6656 6912 h6656 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 6656 256 packedWheel53From6656)
  have h7168 := joinPackedWheel53Checks 0 6912 7168 h6912 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 6912 256 packedWheel53From6912)
  have h7424 := joinPackedWheel53Checks 0 7168 7424 h7168 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 7168 256 packedWheel53From7168)
  have h7680 := joinPackedWheel53Checks 0 7424 7680 h7424 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 7424 256 packedWheel53From7424)
  have h7936 := joinPackedWheel53Checks 0 7680 7936 h7680 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 7680 256 packedWheel53From7680)
  have h8192 := joinPackedWheel53Checks 0 7936 8192 h7936 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 7936 256 packedWheel53From7936)
  have h8448 := joinPackedWheel53Checks 0 8192 8448 h8192 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 8192 256 packedWheel53From8192)
  have h8704 := joinPackedWheel53Checks 0 8448 8704 h8448 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 8448 256 packedWheel53From8448)
  have h8960 := joinPackedWheel53Checks 0 8704 8960 h8704 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 8704 256 packedWheel53From8704)
  have h9216 := joinPackedWheel53Checks 0 8960 9216 h8960 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 8960 256 packedWheel53From8960)
  have h9472 := joinPackedWheel53Checks 0 9216 9472 h9216 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 9216 256 packedWheel53From9216)
  have h9728 := joinPackedWheel53Checks 0 9472 9728 h9472 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 9472 256 packedWheel53From9472)
  have h9984 := joinPackedWheel53Checks 0 9728 9984 h9728 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 9728 256 packedWheel53From9728)
  have h10240 := joinPackedWheel53Checks 0 9984 10240 h9984 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 9984 256 packedWheel53From9984)
  have h10496 := joinPackedWheel53Checks 0 10240 10496 h10240 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 10240 256 packedWheel53From10240)
  have h10752 := joinPackedWheel53Checks 0 10496 10752 h10496 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 10496 256 packedWheel53From10496)
  have h11008 := joinPackedWheel53Checks 0 10752 11008 h10752 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 10752 256 packedWheel53From10752)
  have h11264 := joinPackedWheel53Checks 0 11008 11264 h11008 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 11008 256 packedWheel53From11008)
  have h11520 := joinPackedWheel53Checks 0 11264 11520 h11264 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 11264 256 packedWheel53From11264)
  have h11776 := joinPackedWheel53Checks 0 11520 11776 h11520 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 11520 256 packedWheel53From11520)
  have h12032 := joinPackedWheel53Checks 0 11776 12032 h11776 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 11776 256 packedWheel53From11776)
  have h12288 := joinPackedWheel53Checks 0 12032 12288 h12032 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 12032 256 packedWheel53From12032)
  have h12544 := joinPackedWheel53Checks 0 12288 12544 h12288 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 12288 256 packedWheel53From12288)
  have h12800 := joinPackedWheel53Checks 0 12544 12800 h12544 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 12544 256 packedWheel53From12544)
  have h13056 := joinPackedWheel53Checks 0 12800 13056 h12800 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 12800 256 packedWheel53From12800)
  have h13312 := joinPackedWheel53Checks 0 13056 13312 h13056 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 13056 256 packedWheel53From13056)
  have h13568 := joinPackedWheel53Checks 0 13312 13568 h13312 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 13312 256 packedWheel53From13312)
  have h13824 := joinPackedWheel53Checks 0 13568 13824 h13568 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 13568 256 packedWheel53From13568)
  have h14080 := joinPackedWheel53Checks 0 13824 14080 h13824 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 13824 256 packedWheel53From13824)
  have h14336 := joinPackedWheel53Checks 0 14080 14336 h14080 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 14080 256 packedWheel53From14080)
  have h14592 := joinPackedWheel53Checks 0 14336 14592 h14336 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 14336 256 packedWheel53From14336)
  have h14848 := joinPackedWheel53Checks 0 14592 14848 h14592 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 14592 256 packedWheel53From14592)
  have h15104 := joinPackedWheel53Checks 0 14848 15104 h14848 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 14848 256 packedWheel53From14848)
  have h15360 := joinPackedWheel53Checks 0 15104 15360 h15104 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 15104 256 packedWheel53From15104)
  have h15616 := joinPackedWheel53Checks 0 15360 15616 h15360 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 15360 256 packedWheel53From15360)
  have h15872 := joinPackedWheel53Checks 0 15616 15872 h15616 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 15616 256 packedWheel53From15616)
  have h16128 := joinPackedWheel53Checks 0 15872 16128 h15872 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 15872 256 packedWheel53From15872)
  have h16384 := joinPackedWheel53Checks 0 16128 16384 h16128 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 16128 256 packedWheel53From16128)
  have h16640 := joinPackedWheel53Checks 0 16384 16640 h16384 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 16384 256 packedWheel53From16384)
  have h16896 := joinPackedWheel53Checks 0 16640 16896 h16640 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 16640 256 packedWheel53From16640)
  have h17152 := joinPackedWheel53Checks 0 16896 17152 h16896 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 16896 256 packedWheel53From16896)
  have h17408 := joinPackedWheel53Checks 0 17152 17408 h17152 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 17152 256 packedWheel53From17152)
  have h17664 := joinPackedWheel53Checks 0 17408 17664 h17408 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 17408 256 packedWheel53From17408)
  have h17920 := joinPackedWheel53Checks 0 17664 17920 h17664 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 17664 256 packedWheel53From17664)
  have h18176 := joinPackedWheel53Checks 0 17920 18176 h17920 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 17920 256 packedWheel53From17920)
  have h18432 := joinPackedWheel53Checks 0 18176 18432 h18176 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 18176 256 packedWheel53From18176)
  have h18688 := joinPackedWheel53Checks 0 18432 18688 h18432 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 18432 256 packedWheel53From18432)
  have h18944 := joinPackedWheel53Checks 0 18688 18944 h18688 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 18688 256 packedWheel53From18688)
  have h19200 := joinPackedWheel53Checks 0 18944 19200 h18944 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 18944 256 packedWheel53From18944)
  have h19456 := joinPackedWheel53Checks 0 19200 19456 h19200 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 19200 256 packedWheel53From19200)
  have h19712 := joinPackedWheel53Checks 0 19456 19712 h19456 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 19456 256 packedWheel53From19456)
  have h19968 := joinPackedWheel53Checks 0 19712 19968 h19712 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 19712 256 packedWheel53From19712)
  have h20224 := joinPackedWheel53Checks 0 19968 20224 h19968 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 19968 256 packedWheel53From19968)
  have h20480 := joinPackedWheel53Checks 0 20224 20480 h20224 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 20224 256 packedWheel53From20224)
  have h20736 := joinPackedWheel53Checks 0 20480 20736 h20480 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 20480 256 packedWheel53From20480)
  have h20992 := joinPackedWheel53Checks 0 20736 20992 h20736 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 20736 256 packedWheel53From20736)
  have h21248 := joinPackedWheel53Checks 0 20992 21248 h20992 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 20992 256 packedWheel53From20992)
  have h21504 := joinPackedWheel53Checks 0 21248 21504 h21248 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 21248 256 packedWheel53From21248)
  have h21760 := joinPackedWheel53Checks 0 21504 21760 h21504 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 21504 256 packedWheel53From21504)
  have h22016 := joinPackedWheel53Checks 0 21760 22016 h21760 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 21760 256 packedWheel53From21760)
  have h22272 := joinPackedWheel53Checks 0 22016 22272 h22016 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 22016 256 packedWheel53From22016)
  have h22528 := joinPackedWheel53Checks 0 22272 22528 h22272 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 22272 256 packedWheel53From22272)
  have h22784 := joinPackedWheel53Checks 0 22528 22784 h22528 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 22528 256 packedWheel53From22528)
  have h23040 := joinPackedWheel53Checks 0 22784 23040 h22784 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 22784 256 packedWheel53From22784)
  have h23296 := joinPackedWheel53Checks 0 23040 23296 h23040 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 23040 256 packedWheel53From23040)
  have h23552 := joinPackedWheel53Checks 0 23296 23552 h23296 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 23296 256 packedWheel53From23296)
  have h23808 := joinPackedWheel53Checks 0 23552 23808 h23552 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 23552 256 packedWheel53From23552)
  have h24064 := joinPackedWheel53Checks 0 23808 24064 h23808 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 23808 256 packedWheel53From23808)
  have h24320 := joinPackedWheel53Checks 0 24064 24320 h24064 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 24064 256 packedWheel53From24064)
  have h24576 := joinPackedWheel53Checks 0 24320 24576 h24320 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 24320 256 packedWheel53From24320)
  have h24832 := joinPackedWheel53Checks 0 24576 24832 h24576 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 24576 256 packedWheel53From24576)
  have h25088 := joinPackedWheel53Checks 0 24832 25088 h24832 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 24832 256 packedWheel53From24832)
  have h25344 := joinPackedWheel53Checks 0 25088 25344 h25088 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 25088 256 packedWheel53From25088)
  have h25600 := joinPackedWheel53Checks 0 25344 25600 h25344 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 25344 256 packedWheel53From25344)
  have h25856 := joinPackedWheel53Checks 0 25600 25856 h25600 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 25600 256 packedWheel53From25600)
  have h26112 := joinPackedWheel53Checks 0 25856 26112 h25856 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 25856 256 packedWheel53From25856)
  have h26368 := joinPackedWheel53Checks 0 26112 26368 h26112 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 26112 256 packedWheel53From26112)
  have h26624 := joinPackedWheel53Checks 0 26368 26624 h26368 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 26368 256 packedWheel53From26368)
  have h26880 := joinPackedWheel53Checks 0 26624 26880 h26624 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 26624 256 packedWheel53From26624)
  have h27136 := joinPackedWheel53Checks 0 26880 27136 h26880 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 26880 256 packedWheel53From26880)
  have h27392 := joinPackedWheel53Checks 0 27136 27392 h27136 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 27136 256 packedWheel53From27136)
  have h27648 := joinPackedWheel53Checks 0 27392 27648 h27392 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 27392 256 packedWheel53From27392)
  have h27904 := joinPackedWheel53Checks 0 27648 27904 h27648 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 27648 256 packedWheel53From27648)
  have h28160 := joinPackedWheel53Checks 0 27904 28160 h27904 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 27904 256 packedWheel53From27904)
  have h28416 := joinPackedWheel53Checks 0 28160 28416 h28160 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 28160 256 packedWheel53From28160)
  have h28672 := joinPackedWheel53Checks 0 28416 28672 h28416 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 28416 256 packedWheel53From28416)
  have h28928 := joinPackedWheel53Checks 0 28672 28928 h28672 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 28672 256 packedWheel53From28672)
  have h29184 := joinPackedWheel53Checks 0 28928 29184 h28928 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 28928 256 packedWheel53From28928)
  have h29440 := joinPackedWheel53Checks 0 29184 29440 h29184 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 29184 256 packedWheel53From29184)
  have h29696 := joinPackedWheel53Checks 0 29440 29696 h29440 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 29440 256 packedWheel53From29440)
  have h29952 := joinPackedWheel53Checks 0 29696 29952 h29696 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 29696 256 packedWheel53From29696)
  have h30208 := joinPackedWheel53Checks 0 29952 30208 h29952 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 29952 256 packedWheel53From29952)
  have h30464 := joinPackedWheel53Checks 0 30208 30464 h30208 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 30208 256 packedWheel53From30208)
  have h30720 := joinPackedWheel53Checks 0 30464 30720 h30464 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 30464 256 packedWheel53From30464)
  have h30976 := joinPackedWheel53Checks 0 30720 30976 h30720 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 30720 256 packedWheel53From30720)
  have h31232 := joinPackedWheel53Checks 0 30976 31232 h30976 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 30976 256 packedWheel53From30976)
  have h31488 := joinPackedWheel53Checks 0 31232 31488 h31232 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 31232 256 packedWheel53From31232)
  have h31744 := joinPackedWheel53Checks 0 31488 31744 h31488 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 31488 256 packedWheel53From31488)
  have h32000 := joinPackedWheel53Checks 0 31744 32000 h31744 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 31744 256 packedWheel53From31744)
  have h32256 := joinPackedWheel53Checks 0 32000 32256 h32000 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 32000 256 packedWheel53From32000)
  have h32512 := joinPackedWheel53Checks 0 32256 32512 h32256 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 32256 256 packedWheel53From32256)
  have h32768 := joinPackedWheel53Checks 0 32512 32768 h32512 (certifyWheelRanks_valid wheel53Modulus (packedWheelCount packedWheel53) 32512 256 packedWheel53From32512)
  exact h32768

theorem packedWheel53_exact (rank : ℕ → ℕ) (zero : rank 0 = 0)
    (succ : ∀ n, rank (n + 1) = rank n + if wheel53Modulus.Coprime (n + 1) then 1 else 0) :
    ∀ n ≤ 32768, packedWheelCount packedWheel53 n = rank n := by
  intro n
  induction n with
  | zero => intro _; rw [packedWheel53Zero, zero]
  | succ n ih =>
    intro hn
    have step := packedWheel53Steps (n + 1) (by omega) hn
    unfold PackedWheel53Step at step
    rw [step, Nat.add_sub_cancel, ih (by omega), succ]

theorem packedRecursiveRankUpper_eq (cutoff : ℕ) :
    packedRecursiveRankUpper cutoff = recursiveRankUpper cutoff := by
  funext wheel n
  unfold packedRecursiveRankUpper
  split
  · rename_i h
    obtain ⟨modulus, htable, hcutoff⟩ := h
    rw [packedWheel53_exact (roughCount wheel53Modulus) (by simp [roughCount])
      (roughCount_succ wheel53Modulus) n htable]
    unfold recursiveRankUpper
    rw [if_pos hcutoff, modulus]
    have present : (recursiveWheelRanks.find? (fun row ↦ decide (row.wheel.modulus = wheel53Modulus))).isSome = true :=
      by decide +kernel
    generalize found : recursiveWheelRanks.find? (fun row ↦ decide (row.wheel.modulus = wheel53Modulus)) = choice at present ⊢
    cases choice with
    | none => simp at present
    | some row =>
      have hrow := List.mem_of_find?_eq_some found
      have same : row.wheel.modulus = wheel53Modulus :=
        of_decide_eq_true (List.find?_some (p := fun candidate : WheelRank ↦
          decide (candidate.wheel.modulus = wheel53Modulus)) found)
      simpa only [Option.map_some, Option.getD_some, same] using (recursiveWheelRanks_sound row hrow n).symm
  · rfl

def earlyFiniteParams (left cap start stop : ℕ) : ClassBounds :=
  prunedBandParams momentRows80000 (packedRecursiveRankUpper 8192) 80000
    (left + 1) cap start stop 1000000 (momentScale / 20000)

structure EarlyCertifiedScore where
  bandLeft : ℕ
  bandCap : ℕ
  start : ℕ
  stop : ℕ
  score : ℕ
  calculated : eagerCoverClasses (earlyFiniteParams bandLeft bandCap start stop)
    (schedule3203.drop 0) 2 1 1 = score

private def EarlyCertifiedScore.matches (entry : EarlyCertifiedScore)
    (left cap start stop : ℕ) : Prop :=
  entry.bandLeft = left ∧ entry.bandCap = cap ∧ entry.start = start ∧ entry.stop = stop

private instance (entry : EarlyCertifiedScore) (left cap start stop : ℕ) :
    Decidable (entry.matches left cap start stop) := by
  unfold EarlyCertifiedScore.matches
  infer_instance

def earlyTableRate (entries : List EarlyCertifiedScore) (left cap start stop : ℕ) : ℕ :=
  match entries.find? (fun entry ↦ decide (entry.matches left cap start stop)) with
  | some entry => entry.score
  | none => eagerCoverClasses (earlyFiniteParams left cap start stop) (schedule3203.drop 0) 2 1 1

theorem earlyTableRate_eq (entries : List EarlyCertifiedScore) (left cap start stop : ℕ) :
    earlyTableRate entries left cap start stop =
      eagerCoverClasses (earlyFiniteParams left cap start stop) (schedule3203.drop 0) 2 1 1 := by
  unfold earlyTableRate
  split
  · rename_i entry h
    have matchEntry := of_decide_eq_true
      (List.find?_some (p := fun entry : EarlyCertifiedScore ↦ decide (entry.matches left cap start stop)) h)
    obtain ⟨hl, hc, hstart, hstop⟩ := matchEntry
    rw [← hl, ← hc, ← hstart, ← hstop]
    exact entry.calculated.symm
  · rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect12671 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 12501 12671) (schedule3203.drop 0)
      2 1 1 = 249511944045779775 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect12847 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 12672 12847) (schedule3203.drop 0)
      2 1 1 = 249478379910329359 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect13055 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 12848 13055) (schedule3203.drop 0)
      2 1 1 = 249508931251995707 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect13215 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 13056 13215) (schedule3203.drop 0)
      2 1 1 = 249492169583401767 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect13383 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 13216 13383) (schedule3203.drop 0)
      2 1 1 = 249473713034521502 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect13615 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 13384 13615) (schedule3203.drop 0)
      2 1 1 = 249480761916857853 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect13831 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 13616 13831) (schedule3203.drop 0)
      2 1 1 = 249464263860727778 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect14079 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 13832 14079) (schedule3203.drop 0)
      2 1 1 = 249459168760175556 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect14343 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 14080 14343) (schedule3203.drop 0)
      2 1 1 = 249458500426173882 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect14629 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 14344 14629) (schedule3203.drop 0)
      2 1 1 = 249490289766222781 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect14975 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 14630 14975) (schedule3203.drop 0)
      2 1 1 = 249480004221231195 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect15359 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 14976 15359) (schedule3203.drop 0)
      2 1 1 = 249494240834707909 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect15751 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 15360 15751) (schedule3203.drop 0)
      2 1 1 = 249477197630123351 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect16149 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 15752 16149) (schedule3203.drop 0)
      2 1 1 = 249515112333099764 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect16591 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 16150 16591) (schedule3203.drop 0)
      2 1 1 = 249463688875619399 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect17071 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 16592 17071) (schedule3203.drop 0)
      2 1 1 = 249483979921391406 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect17599 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 17072 17599) (schedule3203.drop 0)
      2 1 1 = 249508136497100538 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect18303 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 17600 18303) (schedule3203.drop 0)
      2 1 1 = 249494314620707119 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect19007 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 18304 19007) (schedule3203.drop 0)
      2 1 1 = 249509861992815938 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect19855 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 19008 19855) (schedule3203.drop 0)
      2 1 1 = 249512034050295529 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect20671 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 19856 20671) (schedule3203.drop 0)
      2 1 1 = 249488698676886644 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect21711 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 20672 21711) (schedule3203.drop 0)
      2 1 1 = 249514257884708855 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect22748 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 21712 22748) (schedule3203.drop 0)
      2 1 1 = 249484167506870943 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect24014 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 22749 24014) (schedule3203.drop 0)
      2 1 1 = 249479225840948832 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect25000 :
    eagerCoverClasses (earlyFiniteParams 12500 25000 24015 25000) (schedule3203.drop 0)
      2 1 1 = 249263561004913954 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect26367 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 25001 26367) (schedule3203.drop 0)
      2 1 1 = 249502206469878689 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect27868 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 26368 27868) (schedule3203.drop 0)
      2 1 1 = 249496138778232305 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect29439 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 27869 29439) (schedule3203.drop 0)
      2 1 1 = 249515487222516323 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect30990 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 29440 30990) (schedule3203.drop 0)
      2 1 1 = 249508936089328671 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect32749 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 30991 32749) (schedule3203.drop 0)
      2 1 1 = 249512300880169174 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect34681 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 32750 34681) (schedule3203.drop 0)
      2 1 1 = 249509739971610501 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect36730 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 34682 36730) (schedule3203.drop 0)
      2 1 1 = 249507465772986907 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect38945 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 36731 38945) (schedule3203.drop 0)
      2 1 1 = 249492457785626148 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect41211 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 38946 41211) (schedule3203.drop 0)
      2 1 1 = 249513991083584887 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect43742 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 41212 43742) (schedule3203.drop 0)
      2 1 1 = 249515144787921734 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect46382 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 43743 46382) (schedule3203.drop 0)
      2 1 1 = 249509822525263876 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect49179 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 46383 49179) (schedule3203.drop 0)
      2 1 1 = 249511137582849964 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect50000 :
    eagerCoverClasses (earlyFiniteParams 25000 50000 49180 50000) (schedule3203.drop 0)
      2 1 1 = 248606496295795296 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect52734 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 50001 52734) (schedule3203.drop 0)
      2 1 1 = 249503243021692586 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect55735 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 52735 55735) (schedule3203.drop 0)
      2 1 1 = 249500236919750528 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect58879 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 55736 58879) (schedule3203.drop 0)
      2 1 1 = 249512437981112738 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect62061 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 58880 62061) (schedule3203.drop 0)
      2 1 1 = 249511184842274841 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect65867 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 62062 65867) (schedule3203.drop 0)
      2 1 1 = 249506468520849116 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect69833 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 65868 69833) (schedule3203.drop 0)
      2 1 1 = 249509963025477746 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect74045 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 69834 74045) (schedule3203.drop 0)
      2 1 1 = 249507297864065975 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect79317 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 74046 79317) (schedule3203.drop 0)
      2 1 1 = 249512020585090140 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect84508 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 79318 84508) (schedule3203.drop 0)
      2 1 1 = 249504744361589450 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect90362 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 84509 90362) (schedule3203.drop 0)
      2 1 1 = 249509697565567311 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect97080 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 90363 97080) (schedule3203.drop 0)
      2 1 1 = 249506495917982021 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect100000 :
    eagerCoverClasses (earlyFiniteParams 50000 100000 97081 100000) (schedule3203.drop 0)
      2 1 1 = 248757202439388687 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect108372 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 100001 108372) (schedule3203.drop 0)
      2 1 1 = 249514085784660549 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect118326 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 108373 118326) (schedule3203.drop 0)
      2 1 1 = 249514331469667443 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect130689 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 118327 130689) (schedule3203.drop 0)
      2 1 1 = 249512288119126372 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect146663 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 130690 146663) (schedule3203.drop 0)
      2 1 1 = 249511341481304068 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect167914 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 146664 167914) (schedule3203.drop 0)
      2 1 1 = 249512804979515145 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect194986 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 167915 194986) (schedule3203.drop 0)
      2 1 1 = 249514838018133590 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect200000 :
    eagerCoverClasses (earlyFiniteParams 100000 200000 194987 200000) (schedule3203.drop 0)
      2 1 1 = 247967106880636479 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect233495 :
    eagerCoverClasses (earlyFiniteParams 200000 400000 200001 233495) (schedule3203.drop 0)
      2 1 1 = 249517118337015243 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect274633 :
    eagerCoverClasses (earlyFiniteParams 200000 400000 233496 274633) (schedule3203.drop 0)
      2 1 1 = 249516987612163229 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect323726 :
    eagerCoverClasses (earlyFiniteParams 200000 400000 274634 323726) (schedule3203.drop 0)
      2 1 1 = 249515142894806832 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect381526 :
    eagerCoverClasses (earlyFiniteParams 200000 400000 323727 381526) (schedule3203.drop 0)
      2 1 1 = 249513659245967585 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect400000 :
    eagerCoverClasses (earlyFiniteParams 200000 400000 381527 400000) (schedule3203.drop 0)
      2 1 1 = 248317856123349644 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect468750 :
    eagerCoverClasses (earlyFiniteParams 400000 800000 400001 468750) (schedule3203.drop 0)
      2 1 1 = 249513417637399628 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect548813 :
    eagerCoverClasses (earlyFiniteParams 400000 800000 468751 548813) (schedule3203.drop 0)
      2 1 1 = 249514152574474898 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect645460 :
    eagerCoverClasses (earlyFiniteParams 400000 800000 548814 645460) (schedule3203.drop 0)
      2 1 1 = 249514305706757044 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect764382 :
    eagerCoverClasses (earlyFiniteParams 400000 800000 645461 764382) (schedule3203.drop 0)
      2 1 1 = 249516019625929040 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect800000 :
    eagerCoverClasses (earlyFiniteParams 400000 800000 764383 800000) (schedule3203.drop 0)
      2 1 1 = 248364201543599101 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect950000 :
    eagerCoverClasses (earlyFiniteParams 800000 1600000 800001 950000) (schedule3203.drop 0)
      2 1 1 = 249517419278383032 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect1133446 :
    eagerCoverClasses (earlyFiniteParams 800000 1600000 950001 1133446) (schedule3203.drop 0)
      2 1 1 = 249511847321787447 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect1361710 :
    eagerCoverClasses (earlyFiniteParams 800000 1600000 1133447 1361710) (schedule3203.drop 0)
      2 1 1 = 249516430781856253 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect1600000 :
    eagerCoverClasses (earlyFiniteParams 800000 1600000 1361711 1600000) (schedule3203.drop 0)
      2 1 1 = 249309022201458838 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect1942968 :
    eagerCoverClasses (earlyFiniteParams 1600000 3200000 1600001 1942968) (schedule3203.drop 0)
      2 1 1 = 249517137559496460 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect2375072 :
    eagerCoverClasses (earlyFiniteParams 1600000 3200000 1942969 2375072) (schedule3203.drop 0)
      2 1 1 = 249513948574807751 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect2919653 :
    eagerCoverClasses (earlyFiniteParams 1600000 3200000 2375073 2919653) (schedule3203.drop 0)
      2 1 1 = 249515474622787185 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect3200000 :
    eagerCoverClasses (earlyFiniteParams 1600000 3200000 2919654 3200000) (schedule3203.drop 0)
      2 1 1 = 248689625605968615 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect3928125 :
    eagerCoverClasses (earlyFiniteParams 3200000 6400000 3200001 3928125) (schedule3203.drop 0)
      2 1 1 = 249514822524634555 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect4816455 :
    eagerCoverClasses (earlyFiniteParams 3200000 6400000 3928126 4816455) (schedule3203.drop 0)
      2 1 1 = 249516020769364670 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect5914420 :
    eagerCoverClasses (earlyFiniteParams 3200000 6400000 4816456 5914420) (schedule3203.drop 0)
      2 1 1 = 249514843744572051 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect6400000 :
    eagerCoverClasses (earlyFiniteParams 3200000 6400000 5914421 6400000) (schedule3203.drop 0)
      2 1 1 = 248662494438884953 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem EarlyDirect7753515 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 6400001 7753515) (schedule3203.drop 0)
      2 1 1 = 249516123134299425 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00000 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 1 1 = 31431455765597 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00001 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 3 4 = 503869023047562 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00002 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 9 13 = 949406861102177 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00003 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 27 40 = 516095849494290 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00004 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 81 121 = 189653850539130 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00005 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 243 364 = 63494733917425 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00006 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 729 1093 = 21054577629645 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00007 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 2187 3280 = 8748108960130 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00008 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 6561 9841 = 3240553166812 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00009 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 19683 29524 = 1134031806845 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00010 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 59049 88573 = 458941566760 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00011 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 177147 265720 = 308407452907 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00012 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 2) 5 531441 797161 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00013 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 1 1 = 2289065076543686 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 1 (schedule3203.drop 1) 3 1 1
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 1 (schedule3203.drop 1) 3 1 1 = [
      .subtree 5 1 1,
      .subtree 5 3 4,
      .subtree 5 9 13,
      .subtree 5 27 40,
      .subtree 5 81 121,
      .subtree 5 243 364,
      .subtree 5 729 1093,
      .subtree 5 2187 3280,
      .subtree 5 6561 9841,
      .subtree 5 19683 29524,
      .subtree 5 59049 88573,
      .subtree 5 177147 265720,
      .subtree 5 531441 797161,
      .leaf (.remainder 1 3 1 13)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00000, Early9412052FullPart00001, Early9412052FullPart00002, Early9412052FullPart00003, Early9412052FullPart00004, Early9412052FullPart00005, Early9412052FullPart00006, Early9412052FullPart00007, Early9412052FullPart00008, Early9412052FullPart00009, Early9412052FullPart00010, Early9412052FullPart00011, Early9412052FullPart00012] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00014 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 2 3 = 292913365337080 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00015 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 10 18 = 5117955959452852 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00016 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 50 93 = 1683176437365630 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00017 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 250 468 = 328174670348915 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00018 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 1250 2343 = 66908703282796 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00019 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 6250 11718 = 17337277440903 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00020 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 31250 58593 = 2868860960004 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00021 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 156250 292968 = 515894982355 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00022 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 3) 7 781250 1464843 = 245337381953 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00023 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 2 3 = 90843683826742342 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 2 (schedule3203.drop 1) 3 2 3
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 2 (schedule3203.drop 1) 3 2 3 = [
      .subtree 7 2 3,
      .subtree 7 10 18,
      .subtree 7 50 93,
      .subtree 7 250 468,
      .subtree 7 1250 2343,
      .subtree 7 6250 11718,
      .subtree 7 31250 58593,
      .subtree 7 156250 292968,
      .subtree 7 781250 1464843,
      .leaf (.remainder 2 5 3 9),
      .leaf (.rich 6 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00014, Early9412052FullPart00015, Early9412052FullPart00016, Early9412052FullPart00017, Early9412052FullPart00018, Early9412052FullPart00019, Early9412052FullPart00020, Early9412052FullPart00021, Early9412052FullPart00022] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00024 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 6) 17 4 7 = 73004795980950 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00025 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 6) 17 52 98 = 278787735562239 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00026 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 6) 17 676 1281 = 29511368279102 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00027 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 6) 17 8788 16660 = 3744994295970 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00028 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 6) 17 114244 216587 = 128973745589 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00029 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 5) 13 4 7 = 385390294032033 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 1 (schedule3203.drop 5) 13 4 7
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 1 (schedule3203.drop 5) 13 4 7 = [
      .subtree 17 4 7,
      .subtree 17 52 98,
      .subtree 17 676 1281,
      .subtree 17 8788 16660,
      .subtree 17 114244 216587,
      .leaf (.remainder 4 13 7 5)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00024, Early9412052FullPart00025, Early9412052FullPart00026, Early9412052FullPart00027, Early9412052FullPart00028] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00030 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 5) 13 44 84 = 996264321089074 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00031 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 5) 13 484 931 = 104833768280872 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00032 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 5) 13 5324 10248 = 12252508448528 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00033 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 5) 13 58564 112735 = 515894982356 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00034 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 5) 13 644204 1240092 = 119407946743 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00035 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 4 7 = 69356789896788201 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 4 (schedule3203.drop 1) 3 4 7
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 4 (schedule3203.drop 1) 3 4 7 = [
      .subtree 13 4 7,
      .subtree 13 44 84,
      .subtree 13 484 931,
      .subtree 13 5324 10248,
      .subtree 13 58564 112735,
      .subtree 13 644204 1240092,
      .leaf (.remainder 4 11 7 6),
      .leaf (.rich 28 7),
      .leaf (.rich 20 5),
      .leaf (.rich 12 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00029, Early9412052FullPart00030, Early9412052FullPart00031, Early9412052FullPart00032, Early9412052FullPart00033, Early9412052FullPart00034] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00036 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 8) 23 8 15 = 239964788783840 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00037 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 8) 23 152 300 = 429742965782055 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00038 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 8) 23 2888 5715 = 15089928233857 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00039 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 8) 23 54872 108600 = 2063579929424 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00040 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 7) 19 8 15 = 686990236474765 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 1 (schedule3203.drop 7) 19 8 15
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 1 (schedule3203.drop 7) 19 8 15 = [
      .subtree 23 8 15,
      .subtree 23 152 300,
      .subtree 23 2888 5715,
      .subtree 23 54872 108600,
      .leaf (.remainder 8 19 15 4)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00036, Early9412052FullPart00037, Early9412052FullPart00038, Early9412052FullPart00039] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00041 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 7) 19 136 270 = 711633869099290 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00042 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 7) 19 2312 4605 = 29142720689479 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00043 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 7) 19 39304 78300 = 5702366354785 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00044 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 7) 19 668168 1331115 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00045 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 8 15 = 39958236311400081 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 6 (schedule3203.drop 1) 3 8 15
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 6 (schedule3203.drop 1) 3 8 15 = [
      .subtree 19 8 15,
      .subtree 19 136 270,
      .subtree 19 2312 4605,
      .subtree 19 39304 78300,
      .subtree 19 668168 1331115,
      .leaf (.remainder 8 17 15 5),
      .leaf (.rich 104 13),
      .leaf (.rich 88 11),
      .leaf (.rich 56 7),
      .leaf (.rich 40 5),
      .leaf (.rich 24 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00040, Early9412052FullPart00041, Early9412052FullPart00042, Early9412052FullPart00043, Early9412052FullPart00044] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00046 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 16 31 = 22020532631240822 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00047 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 32 63 = 11707282208802757 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00048 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 32) 137 64 127 = 136300611472528 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00049 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 32) 137 8384 16764 = 19623404272134 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00050 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 25) 101 64 127 = 311595326669928 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 7 (schedule3203.drop 25) 101 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 7 (schedule3203.drop 25) 101 64 127 = [
      .subtree 137 64 127,
      .subtree 137 8384 16764,
      .leaf (.remainder 64 131 127 2),
      .leaf (.rich 8128 127),
      .leaf (.rich 7232 113),
      .leaf (.rich 6976 109),
      .leaf (.rich 6848 107),
      .leaf (.rich 6592 103),
      .leaf (.rich 6464 101)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00048, Early9412052FullPart00049] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00051 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 13) 43 64 127 = 814979855701666 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 12 (schedule3203.drop 13) 43 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 12 (schedule3203.drop 13) 43 64 127 = [
      .subtree 101 64 127,
      .leaf (.rich 6208 97),
      .leaf (.rich 5696 89),
      .leaf (.rich 5312 83),
      .leaf (.rich 5056 79),
      .leaf (.rich 4672 73),
      .leaf (.rich 4544 71),
      .leaf (.rich 4288 67),
      .leaf (.rich 3904 61),
      .leaf (.rich 3776 59),
      .leaf (.rich 3392 53),
      .leaf (.rich 3008 47),
      .leaf (.rich 2752 43)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00050] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00052 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 64 127 = 6398848003117357 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 12 (schedule3203.drop 1) 3 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 12 (schedule3203.drop 1) 3 64 127 = [
      .subtree 43 64 127,
      .leaf (.rich 2624 41),
      .leaf (.rich 2368 37),
      .leaf (.rich 1984 31),
      .leaf (.rich 1856 29),
      .leaf (.rich 1472 23),
      .leaf (.rich 1216 19),
      .leaf (.rich 1088 17),
      .leaf (.rich 832 13),
      .leaf (.rich 704 11),
      .leaf (.rich 448 7),
      .leaf (.rich 320 5),
      .leaf (.rich 192 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00051] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00053 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 128 255 = 3339819748449723 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00054 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 256 511 = 1734459153586344 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00055 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 512 1023 = 844964659657463 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00056 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 1024 2047 = 430154070885812 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00057 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 2048 4095 = 325563598100849 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00058 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 4096 8191 = 131990172492647 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00059 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 8192 16383 = 66197381061241 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00060 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 16384 32767 = 33345394488849 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00061 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 32768 65535 = 16811097352206 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00062 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 65536 131071 = 8481561793626 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00063 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 131072 262143 = 4211667473649 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00064 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 262144 524287 = 2066436368129 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00065 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 1) 3 524288 1048575 = 1009561687320 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early9412052FullPart00066 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 0) 2 1 1 = 249514466132349511 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 7753516 9412052) 1 (schedule3203.drop 0) 2 1 1
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 7753516 9412052)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 7753516 9412052))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 7753516 9412052)) 1 (schedule3203.drop 0) 2 1 1 = [
      .subtree 3 1 1,
      .subtree 3 2 3,
      .subtree 3 4 7,
      .subtree 3 8 15,
      .subtree 3 16 31,
      .subtree 3 32 63,
      .subtree 3 64 127,
      .subtree 3 128 255,
      .subtree 3 256 511,
      .subtree 3 512 1023,
      .subtree 3 1024 2047,
      .subtree 3 2048 4095,
      .subtree 3 4096 8191,
      .subtree 3 8192 16383,
      .subtree 3 16384 32767,
      .subtree 3 32768 65535,
      .subtree 3 65536 131071,
      .subtree 3 131072 262143,
      .subtree 3 262144 524287,
      .subtree 3 524288 1048575,
      .leaf (.remainder 1 2 1 20)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early9412052FullPart00013, Early9412052FullPart00023, Early9412052FullPart00035, Early9412052FullPart00045, Early9412052FullPart00046, Early9412052FullPart00047, Early9412052FullPart00052, Early9412052FullPart00053, Early9412052FullPart00054, Early9412052FullPart00055, Early9412052FullPart00056, Early9412052FullPart00057, Early9412052FullPart00058, Early9412052FullPart00059, Early9412052FullPart00060, Early9412052FullPart00061, Early9412052FullPart00062, Early9412052FullPart00063, Early9412052FullPart00064, Early9412052FullPart00065] <;> decide +kernel

theorem EarlyDirect9412052 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 7753516 9412052) (schedule3203.drop 0) 2 1 1 = 249514466132349511 := Early9412052FullPart00066

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00000 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 1 1 = 31431455765597 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00001 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 3 4 = 14350012367358 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00002 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 15 24 = 284924201683936 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00003 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 75 124 = 133874421573477 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00004 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 375 624 = 33775137750376 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00005 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 1875 3124 = 6900591814697 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00006 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 9375 15624 = 1168714200829 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00007 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 46875 78124 = 531233727650 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00008 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 234375 390624 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00009 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 3 4 = 475719159070439 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 2) 5 3 4
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 2) 5 3 4 = [
      .subtree 7 3 4,
      .subtree 7 15 24,
      .subtree 7 75 124,
      .subtree 7 375 624,
      .subtree 7 1875 3124,
      .subtree 7 9375 15624,
      .subtree 7 46875 78124,
      .subtree 7 234375 390624,
      .leaf (.remainder 3 5 4 8)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00001, Early10000000FullPart00002, Early10000000FullPart00003, Early10000000FullPart00004, Early10000000FullPart00005, Early10000000FullPart00006, Early10000000FullPart00007, Early10000000FullPart00008] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00010 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 9 13 = 11962487972429 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00011 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 45 78 = 614319379957156 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00012 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 225 403 = 229693233505387 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00013 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 1125 2028 = 43329454987967 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00014 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 5625 10153 = 9298135249976 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00015 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 28125 50778 = 2782139496880 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00016 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 140625 253903 = 212493491059 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00017 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 703125 1269528 = 106246745530 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00018 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 9 13 = 911856144147920 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 2) 5 9 13
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 2) 5 9 13 = [
      .subtree 7 9 13,
      .subtree 7 45 78,
      .subtree 7 225 403,
      .subtree 7 1125 2028,
      .subtree 7 5625 10153,
      .subtree 7 28125 50778,
      .subtree 7 140625 253903,
      .subtree 7 703125 1269528,
      .leaf (.remainder 9 5 13 8)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00010, Early10000000FullPart00011, Early10000000FullPart00012, Early10000000FullPart00013, Early10000000FullPart00014, Early10000000FullPart00015, Early10000000FullPart00016, Early10000000FullPart00017] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00019 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 27 40 = 504696012562180 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00020 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 81 121 = 184250278456611 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00021 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 243 364 = 61436987222784 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00022 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 729 1093 = 20273266196591 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00023 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 2187 3280 = 8039861916234 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00024 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 6561 9841 = 3035286663848 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00025 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 19683 29524 = 983374571567 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00026 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 59049 88573 = 436214566701 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00027 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 177147 265720 = 285680452848 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00028 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 2) 5 531441 797161 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00029 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 1 1 = 2202612403687726 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 1) 3 1 1
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 1) 3 1 1 = [
      .subtree 5 1 1,
      .subtree 5 3 4,
      .subtree 5 9 13,
      .subtree 5 27 40,
      .subtree 5 81 121,
      .subtree 5 243 364,
      .subtree 5 729 1093,
      .subtree 5 2187 3280,
      .subtree 5 6561 9841,
      .subtree 5 19683 29524,
      .subtree 5 59049 88573,
      .subtree 5 177147 265720,
      .subtree 5 531441 797161,
      .leaf (.remainder 1 3 1 13)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00000, Early10000000FullPart00009, Early10000000FullPart00018, Early10000000FullPart00019, Early10000000FullPart00020, Early10000000FullPart00021, Early10000000FullPart00022, Early10000000FullPart00023, Early10000000FullPart00024, Early10000000FullPart00025, Early10000000FullPart00026, Early10000000FullPart00027, Early10000000FullPart00028] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00030 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 2 3 = 1596078775896 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00031 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 14 24 = 210240066587905 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00032 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 98 171 = 53592114479586 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00033 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 686 1200 = 11361618823806 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00034 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 4802 8403 = 632471726644 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00035 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 33614 58824 = 469261673549 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00036 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 4) 11 235298 411771 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00037 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 2 3 = 277891612067386 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 3) 7 2 3
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 3) 7 2 3 = [
      .subtree 11 2 3,
      .subtree 11 14 24,
      .subtree 11 98 171,
      .subtree 11 686 1200,
      .subtree 11 4802 8403,
      .subtree 11 33614 58824,
      .subtree 11 235298 411771,
      .leaf (.remainder 2 7 3 7)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00030, Early10000000FullPart00031, Early10000000FullPart00032, Early10000000FullPart00033, Early10000000FullPart00034, Early10000000FullPart00035, Early10000000FullPart00036] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00038 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 10 18 = 456759949929560 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00039 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 110 216 = 705289589193055 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00040 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 1210 2394 = 77258772803097 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00041 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 13310 26352 = 4993597039893 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00042 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 146410 289890 = 1483149998661 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00043 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 10 18 = 5055514278862767 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 2 (schedule3203.drop 3) 7 10 18
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 2 (schedule3203.drop 3) 7 10 18 = [
      .subtree 13 10 18,
      .subtree 13 110 216,
      .subtree 13 1210 2394,
      .subtree 13 13310 26352,
      .subtree 13 146410 289890,
      .leaf (.remainder 10 11 18 5),
      .leaf (.rich 70 7)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00038, Early10000000FullPart00039, Early10000000FullPart00040, Early10000000FullPart00041, Early10000000FullPart00042] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00044 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 50 93 = 1663058411260842 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00045 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 250 468 = 325131488020191 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00046 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 1250 2343 = 65713538706008 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00047 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 6250 11718 = 16607961525782 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00048 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 31250 58593 = 2656168638236 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00049 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 156250 292968 = 424986982119 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00050 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 3) 7 781250 1464843 = 212493491060 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00051 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 2 3 = 90740786896244215 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 2 (schedule3203.drop 1) 3 2 3
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 2 (schedule3203.drop 1) 3 2 3 = [
      .subtree 7 2 3,
      .subtree 7 10 18,
      .subtree 7 50 93,
      .subtree 7 250 468,
      .subtree 7 1250 2343,
      .subtree 7 6250 11718,
      .subtree 7 31250 58593,
      .subtree 7 156250 292968,
      .subtree 7 781250 1464843,
      .leaf (.remainder 2 5 3 9),
      .leaf (.rich 6 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00037, Early10000000FullPart00043, Early10000000FullPart00044, Early10000000FullPart00045, Early10000000FullPart00046, Early10000000FullPart00047, Early10000000FullPart00048, Early10000000FullPart00049, Early10000000FullPart00050] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00052 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 6) 17 4 7 = 62837019913998 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00053 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 6) 17 52 98 = 251259896866173 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00054 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 6) 17 676 1281 = 27267176900750 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00055 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 6) 17 8788 16660 = 3463601721434 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00056 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 6) 17 114244 216587 = 106246745530 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00057 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 4 7 = 345146368316068 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 5) 13 4 7
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 5) 13 4 7 = [
      .subtree 17 4 7,
      .subtree 17 52 98,
      .subtree 17 676 1281,
      .subtree 17 8788 16660,
      .subtree 17 114244 216587,
      .leaf (.remainder 4 13 7 5)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00052, Early10000000FullPart00053, Early10000000FullPart00054, Early10000000FullPart00055, Early10000000FullPart00056] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00058 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 44 84 = 981129785398185 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00059 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 484 931 = 101763500477872 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00060 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 5324 10248 = 11417251267751 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00061 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 58564 112735 = 520815223385 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00062 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 5) 13 644204 1240092 = 106246745530 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00063 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 4 7 = 69297449942737262 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 4 (schedule3203.drop 1) 3 4 7
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 4 (schedule3203.drop 1) 3 4 7 = [
      .subtree 13 4 7,
      .subtree 13 44 84,
      .subtree 13 484 931,
      .subtree 13 5324 10248,
      .subtree 13 58564 112735,
      .subtree 13 644204 1240092,
      .leaf (.remainder 4 11 7 6),
      .leaf (.rich 28 7),
      .leaf (.rich 20 5),
      .leaf (.rich 12 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00057, Early10000000FullPart00058, Early10000000FullPart00059, Early10000000FullPart00060, Early10000000FullPart00061, Early10000000FullPart00062] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00064 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 8) 23 8 15 = 208664185124077 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00065 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 8) 23 152 300 = 382990054889143 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00066 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 8) 23 2888 5715 = 13387089936711 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00067 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 8) 23 54872 108600 = 1699947928480 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00068 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 7) 19 8 15 = 606847524623941 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 7) 19 8 15
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 7) 19 8 15 = [
      .subtree 23 8 15,
      .subtree 23 152 300,
      .subtree 23 2888 5715,
      .subtree 23 54872 108600,
      .leaf (.remainder 8 19 15 4)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00064, Early10000000FullPart00065, Early10000000FullPart00066, Early10000000FullPart00067] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00069 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 7) 19 136 270 = 647985833450447 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00070 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 7) 19 2312 4605 = 26242946145785 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00071 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 7) 19 39304 78300 = 4988040281458 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00072 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 7) 19 668168 1331115 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00073 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 8 15 = 39810692061177836 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 6 (schedule3203.drop 1) 3 8 15
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 6 (schedule3203.drop 1) 3 8 15 = [
      .subtree 19 8 15,
      .subtree 19 136 270,
      .subtree 19 2312 4605,
      .subtree 19 39304 78300,
      .subtree 19 668168 1331115,
      .leaf (.remainder 8 17 15 5),
      .leaf (.rich 104 13),
      .leaf (.rich 88 11),
      .leaf (.rich 56 7),
      .leaf (.rich 40 5),
      .leaf (.rich 24 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00068, Early10000000FullPart00069, Early10000000FullPart00070, Early10000000FullPart00071, Early10000000FullPart00072] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00074 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 16 31 = 21988875743276410 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00075 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 32 63 = 11612250304508369 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00076 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 34) 149 64 127 = 82458753475039 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00077 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 34) 149 8896 17780 = 16325905653966 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00078 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 33) 139 64 127 = 98890905874535 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 33) 139 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 33) 139 64 127 = [
      .subtree 149 64 127,
      .subtree 149 8896 17780,
      .leaf (.remainder 64 139 127 2)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00076, Early10000000FullPart00077] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00079 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 33) 139 8768 17526 = 16546971622160 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00080 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 32) 137 64 127 = 115544124242225 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 32) 137 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 32) 137 64 127 = [
      .subtree 139 64 127,
      .subtree 139 8768 17526,
      .leaf (.remainder 64 137 127 2)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00078, Early10000000FullPart00079] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00081 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 32) 137 8384 16764 = 17293071438453 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00082 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 25) 101 64 127 = 268301796230635 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 7 (schedule3203.drop 25) 101 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 7 (schedule3203.drop 25) 101 64 127 = [
      .subtree 137 64 127,
      .subtree 137 8384 16764,
      .leaf (.remainder 64 131 127 2),
      .leaf (.rich 8128 127),
      .leaf (.rich 7232 113),
      .leaf (.rich 6976 109),
      .leaf (.rich 6848 107),
      .leaf (.rich 6592 103),
      .leaf (.rich 6464 101)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00080, Early10000000FullPart00081] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00083 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 13) 43 64 127 = 706357128048260 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 12 (schedule3203.drop 13) 43 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 12 (schedule3203.drop 13) 43 64 127 = [
      .subtree 101 64 127,
      .leaf (.rich 6208 97),
      .leaf (.rich 5696 89),
      .leaf (.rich 5312 83),
      .leaf (.rich 5056 79),
      .leaf (.rich 4672 73),
      .leaf (.rich 4544 71),
      .leaf (.rich 4288 67),
      .leaf (.rich 3904 61),
      .leaf (.rich 3776 59),
      .leaf (.rich 3392 53),
      .leaf (.rich 3008 47),
      .leaf (.rich 2752 43)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00082] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00084 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 64 127 = 6267499348504377 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 12 (schedule3203.drop 1) 3 64 127
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 12 (schedule3203.drop 1) 3 64 127 = [
      .subtree 43 64 127,
      .leaf (.rich 2624 41),
      .leaf (.rich 2368 37),
      .leaf (.rich 1984 31),
      .leaf (.rich 1856 29),
      .leaf (.rich 1472 23),
      .leaf (.rich 1216 19),
      .leaf (.rich 1088 17),
      .leaf (.rich 832 13),
      .leaf (.rich 704 11),
      .leaf (.rich 448 7),
      .leaf (.rich 320 5),
      .leaf (.rich 192 3)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00083] <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00085 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 128 255 = 3255138050665108 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00086 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 256 511 = 1685543614868341 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00087 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 512 1023 = 824083108216633 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00088 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 1024 2047 = 415756156974008 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00089 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 2048 4095 = 313029478436511 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00090 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 4096 8191 = 125521983382543 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00091 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 8192 16383 = 62797852092327 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00092 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 16384 32767 = 31431061432355 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00093 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 32768 65535 = 15706942793760 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00094 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 65536 131071 = 7899558232094 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00095 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 131072 262143 = 3872876529013 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00096 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 262144 524287 = 1909294600104 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00097 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 1) 3 524288 1048575 = 950360734388 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem Early10000000FullPart00098 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 0) 2 1 1 = 248664760713409787 := by
  have h := bandJobs_sum (earlyFiniteParams 6400000 10000000 9412053 10000000) 1 (schedule3203.drop 0) 2 1 1
  have jobs : bandJobs (ClassBounds.stop (earlyFiniteParams 6400000 10000000 9412053 10000000)) (ClassBounds.smoothLimit (earlyFiniteParams 6400000 10000000 9412053 10000000))
      (ClassBounds.exponentFuel (earlyFiniteParams 6400000 10000000 9412053 10000000)) 1 (schedule3203.drop 0) 2 1 1 = [
      .subtree 3 1 1,
      .subtree 3 2 3,
      .subtree 3 4 7,
      .subtree 3 8 15,
      .subtree 3 16 31,
      .subtree 3 32 63,
      .subtree 3 64 127,
      .subtree 3 128 255,
      .subtree 3 256 511,
      .subtree 3 512 1023,
      .subtree 3 1024 2047,
      .subtree 3 2048 4095,
      .subtree 3 4096 8191,
      .subtree 3 8192 16383,
      .subtree 3 16384 32767,
      .subtree 3 32768 65535,
      .subtree 3 65536 131071,
      .subtree 3 131072 262143,
      .subtree 3 262144 524287,
      .subtree 3 524288 1048575,
      .leaf (.remainder 1 2 1 20)] := by decide +kernel
  rw [← h, jobs]
  simp only [List.drop_drop, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BandJob.value, Early10000000FullPart00029, Early10000000FullPart00051, Early10000000FullPart00063, Early10000000FullPart00073, Early10000000FullPart00074, Early10000000FullPart00075, Early10000000FullPart00084, Early10000000FullPart00085, Early10000000FullPart00086, Early10000000FullPart00087, Early10000000FullPart00088, Early10000000FullPart00089, Early10000000FullPart00090, Early10000000FullPart00091, Early10000000FullPart00092, Early10000000FullPart00093, Early10000000FullPart00094, Early10000000FullPart00095, Early10000000FullPart00096, Early10000000FullPart00097] <;> decide +kernel

theorem EarlyDirect10000000 :
    eagerCoverClasses (earlyFiniteParams 6400000 10000000 9412053 10000000) (schedule3203.drop 0) 2 1 1 = 248664760713409787 := Early10000000FullPart00098

def EarlyCertifiedTo10000000Scores : List EarlyCertifiedScore := [
  ⟨12500, 25000, 12501, 12671, 249511944045779775, EarlyDirect12671⟩,
  ⟨12500, 25000, 12672, 12847, 249478379910329359, EarlyDirect12847⟩,
  ⟨12500, 25000, 12848, 13055, 249508931251995707, EarlyDirect13055⟩,
  ⟨12500, 25000, 13056, 13215, 249492169583401767, EarlyDirect13215⟩,
  ⟨12500, 25000, 13216, 13383, 249473713034521502, EarlyDirect13383⟩,
  ⟨12500, 25000, 13384, 13615, 249480761916857853, EarlyDirect13615⟩,
  ⟨12500, 25000, 13616, 13831, 249464263860727778, EarlyDirect13831⟩,
  ⟨12500, 25000, 13832, 14079, 249459168760175556, EarlyDirect14079⟩,
  ⟨12500, 25000, 14080, 14343, 249458500426173882, EarlyDirect14343⟩,
  ⟨12500, 25000, 14344, 14629, 249490289766222781, EarlyDirect14629⟩,
  ⟨12500, 25000, 14630, 14975, 249480004221231195, EarlyDirect14975⟩,
  ⟨12500, 25000, 14976, 15359, 249494240834707909, EarlyDirect15359⟩,
  ⟨12500, 25000, 15360, 15751, 249477197630123351, EarlyDirect15751⟩,
  ⟨12500, 25000, 15752, 16149, 249515112333099764, EarlyDirect16149⟩,
  ⟨12500, 25000, 16150, 16591, 249463688875619399, EarlyDirect16591⟩,
  ⟨12500, 25000, 16592, 17071, 249483979921391406, EarlyDirect17071⟩,
  ⟨12500, 25000, 17072, 17599, 249508136497100538, EarlyDirect17599⟩,
  ⟨12500, 25000, 17600, 18303, 249494314620707119, EarlyDirect18303⟩,
  ⟨12500, 25000, 18304, 19007, 249509861992815938, EarlyDirect19007⟩,
  ⟨12500, 25000, 19008, 19855, 249512034050295529, EarlyDirect19855⟩,
  ⟨12500, 25000, 19856, 20671, 249488698676886644, EarlyDirect20671⟩,
  ⟨12500, 25000, 20672, 21711, 249514257884708855, EarlyDirect21711⟩,
  ⟨12500, 25000, 21712, 22748, 249484167506870943, EarlyDirect22748⟩,
  ⟨12500, 25000, 22749, 24014, 249479225840948832, EarlyDirect24014⟩,
  ⟨12500, 25000, 24015, 25000, 249263561004913954, EarlyDirect25000⟩,
  ⟨25000, 50000, 25001, 26367, 249502206469878689, EarlyDirect26367⟩,
  ⟨25000, 50000, 26368, 27868, 249496138778232305, EarlyDirect27868⟩,
  ⟨25000, 50000, 27869, 29439, 249515487222516323, EarlyDirect29439⟩,
  ⟨25000, 50000, 29440, 30990, 249508936089328671, EarlyDirect30990⟩,
  ⟨25000, 50000, 30991, 32749, 249512300880169174, EarlyDirect32749⟩,
  ⟨25000, 50000, 32750, 34681, 249509739971610501, EarlyDirect34681⟩,
  ⟨25000, 50000, 34682, 36730, 249507465772986907, EarlyDirect36730⟩,
  ⟨25000, 50000, 36731, 38945, 249492457785626148, EarlyDirect38945⟩,
  ⟨25000, 50000, 38946, 41211, 249513991083584887, EarlyDirect41211⟩,
  ⟨25000, 50000, 41212, 43742, 249515144787921734, EarlyDirect43742⟩,
  ⟨25000, 50000, 43743, 46382, 249509822525263876, EarlyDirect46382⟩,
  ⟨25000, 50000, 46383, 49179, 249511137582849964, EarlyDirect49179⟩,
  ⟨25000, 50000, 49180, 50000, 248606496295795296, EarlyDirect50000⟩,
  ⟨50000, 100000, 50001, 52734, 249503243021692586, EarlyDirect52734⟩,
  ⟨50000, 100000, 52735, 55735, 249500236919750528, EarlyDirect55735⟩,
  ⟨50000, 100000, 55736, 58879, 249512437981112738, EarlyDirect58879⟩,
  ⟨50000, 100000, 58880, 62061, 249511184842274841, EarlyDirect62061⟩,
  ⟨50000, 100000, 62062, 65867, 249506468520849116, EarlyDirect65867⟩,
  ⟨50000, 100000, 65868, 69833, 249509963025477746, EarlyDirect69833⟩,
  ⟨50000, 100000, 69834, 74045, 249507297864065975, EarlyDirect74045⟩,
  ⟨50000, 100000, 74046, 79317, 249512020585090140, EarlyDirect79317⟩,
  ⟨50000, 100000, 79318, 84508, 249504744361589450, EarlyDirect84508⟩,
  ⟨50000, 100000, 84509, 90362, 249509697565567311, EarlyDirect90362⟩,
  ⟨50000, 100000, 90363, 97080, 249506495917982021, EarlyDirect97080⟩,
  ⟨50000, 100000, 97081, 100000, 248757202439388687, EarlyDirect100000⟩,
  ⟨100000, 200000, 100001, 108372, 249514085784660549, EarlyDirect108372⟩,
  ⟨100000, 200000, 108373, 118326, 249514331469667443, EarlyDirect118326⟩,
  ⟨100000, 200000, 118327, 130689, 249512288119126372, EarlyDirect130689⟩,
  ⟨100000, 200000, 130690, 146663, 249511341481304068, EarlyDirect146663⟩,
  ⟨100000, 200000, 146664, 167914, 249512804979515145, EarlyDirect167914⟩,
  ⟨100000, 200000, 167915, 194986, 249514838018133590, EarlyDirect194986⟩,
  ⟨100000, 200000, 194987, 200000, 247967106880636479, EarlyDirect200000⟩,
  ⟨200000, 400000, 200001, 233495, 249517118337015243, EarlyDirect233495⟩,
  ⟨200000, 400000, 233496, 274633, 249516987612163229, EarlyDirect274633⟩,
  ⟨200000, 400000, 274634, 323726, 249515142894806832, EarlyDirect323726⟩,
  ⟨200000, 400000, 323727, 381526, 249513659245967585, EarlyDirect381526⟩,
  ⟨200000, 400000, 381527, 400000, 248317856123349644, EarlyDirect400000⟩,
  ⟨400000, 800000, 400001, 468750, 249513417637399628, EarlyDirect468750⟩,
  ⟨400000, 800000, 468751, 548813, 249514152574474898, EarlyDirect548813⟩,
  ⟨400000, 800000, 548814, 645460, 249514305706757044, EarlyDirect645460⟩,
  ⟨400000, 800000, 645461, 764382, 249516019625929040, EarlyDirect764382⟩,
  ⟨400000, 800000, 764383, 800000, 248364201543599101, EarlyDirect800000⟩,
  ⟨800000, 1600000, 800001, 950000, 249517419278383032, EarlyDirect950000⟩,
  ⟨800000, 1600000, 950001, 1133446, 249511847321787447, EarlyDirect1133446⟩,
  ⟨800000, 1600000, 1133447, 1361710, 249516430781856253, EarlyDirect1361710⟩,
  ⟨800000, 1600000, 1361711, 1600000, 249309022201458838, EarlyDirect1600000⟩,
  ⟨1600000, 3200000, 1600001, 1942968, 249517137559496460, EarlyDirect1942968⟩,
  ⟨1600000, 3200000, 1942969, 2375072, 249513948574807751, EarlyDirect2375072⟩,
  ⟨1600000, 3200000, 2375073, 2919653, 249515474622787185, EarlyDirect2919653⟩,
  ⟨1600000, 3200000, 2919654, 3200000, 248689625605968615, EarlyDirect3200000⟩,
  ⟨3200000, 6400000, 3200001, 3928125, 249514822524634555, EarlyDirect3928125⟩,
  ⟨3200000, 6400000, 3928126, 4816455, 249516020769364670, EarlyDirect4816455⟩,
  ⟨3200000, 6400000, 4816456, 5914420, 249514843744572051, EarlyDirect5914420⟩,
  ⟨3200000, 6400000, 5914421, 6400000, 248662494438884953, EarlyDirect6400000⟩,
  ⟨6400000, 10000000, 6400001, 7753515, 249516123134299425, EarlyDirect7753515⟩,
  ⟨6400000, 10000000, 7753516, 9412052, 249514466132349511, EarlyDirect9412052⟩,
  ⟨6400000, 10000000, 9412053, 10000000, 248664760713409787, EarlyDirect10000000⟩]

private def tunedEarlyPlan : List BandPlan := [
  ⟨25000, [12671, 12847, 13055, 13215, 13383, 13615, 13831, 14079, 14343, 14629, 14975, 15359, 15751, 16149, 16591, 17071, 17599, 18303, 19007, 19855, 20671, 21711, 22748, 24014, 25000]⟩,
  ⟨50000, [26367, 27868, 29439, 30990, 32749, 34681, 36730, 38945, 41211, 43742, 46382, 49179, 50000]⟩,
  ⟨100000, [52734, 55735, 58879, 62061, 65867, 69833, 74045, 79317, 84508, 90362, 97080, 100000]⟩,
  ⟨200000, [108372, 118326, 130689, 146663, 167914, 194986, 200000]⟩,
  ⟨400000, [233495, 274633, 323726, 381526, 400000]⟩,
  ⟨800000, [468750, 548813, 645460, 764382, 800000]⟩,
  ⟨1600000, [950000, 1133446, 1361710, 1600000]⟩,
  ⟨3200000, [1942968, 2375072, 2919653, 3200000]⟩,
  ⟨6400000, [3928125, 4816455, 5914420, 6400000]⟩,
  ⟨10000000, [7753515, 9412052, 10000000]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem tunedEarlyPlanChecked :
    certifyBands (earlyTableRate EarlyCertifiedTo10000000Scores) 10000000 12500 tunedEarlyPlan = true := by decide +kernel

private theorem tunedEarlyBound (x : ℕ) (hx : 12500 < x) (hcap : x ≤ 10000000) :
    OMA.S_oeis_a342100.rho x ≤ OMA.S_oeis_a342100.rho 7254 := by
  refine certifyBands_valid (earlyTableRate EarlyCertifiedTo10000000Scores) 12500 10000000
    tunedEarlyPlan ?_ tunedEarlyPlanChecked x hx hcap
  intro left cap start stop y _ hl hy hs hc
  rw [earlyTableRate_eq, List.drop_zero]
  exact eagerPrunedBandScore_valid momentRows80000 (packedRecursiveRankUpper 8192)
    schedule3203 80000 1000000 (momentScale/20000) left cap start stop y
    momentRows80000_valid (by
      rw [packedRecursiveRankUpper_eq]
      exact recursiveRankUpper_valid 8192) (by decide) schedule3203_chain hl hy hs hc


section

private def exactRatioBlock (ending : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, total => decide (total = ending)
  | steps+1, current, total =>
    withNat (current+1) fun next ↦
    withNat (total + if abundantBit next then 1 else 0) fun nextTotal ↦
      decide (7254*nextTotal ≤ 1810*next) && exactRatioBlock ending steps next nextTotal

private theorem exactRatioBlock_correct {steps start total ending : ℕ} (ht : count start = total)
    (hblock : exactRatioBlock ending steps start total = true) :
    count (start+steps) = ending ∧ ∀ x : ℕ, start < x → x ≤ start+steps → 7254*count x ≤ 1810*x := by
  induction steps generalizing start total with
  | zero =>
    have he : total = ending := of_decide_eq_true hblock
    exact ⟨ht.trans he, fun x hx hx' ↦ (by omega : False).elim⟩
  | succ steps ih =>
    simp only [exactRatioBlock, withNat_spec, Bool.and_eq_true, decide_eq_true_eq] at hblock
    have hnext := count_succ start
    rw [ht] at hnext
    obtain ⟨hend, htail⟩ := ih hnext hblock.2
    have heq : start+(steps+1) = start+1+steps := by omega
    rw [heq]
    refine ⟨hend, fun x hx hx' ↦ ?_⟩
    by_cases hn : x = start+1
    · simpa only [hn, hnext] using hblock.1
    · exact htail x (by omega) hx'

end

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10000 : exactRatioBlock 2501 54 10000 2488 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10054 :
    exactRatioBlock 2527 100 10054 2501 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10154 :
    exactRatioBlock 2551 100 10154 2527 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10254 :
    exactRatioBlock 2573 100 10254 2551 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10354 :
    exactRatioBlock 2599 100 10354 2573 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10454 :
    exactRatioBlock 2624 100 10454 2599 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10554 :
    exactRatioBlock 2648 100 10554 2624 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10654 :
    exactRatioBlock 2674 100 10654 2648 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10754 :
    exactRatioBlock 2699 100 10754 2674 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10854 :
    exactRatioBlock 2723 100 10854 2699 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom10954 :
    exactRatioBlock 2750 100 10954 2723 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11054 :
    exactRatioBlock 2777 100 11054 2750 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11154 :
    exactRatioBlock 2799 100 11154 2777 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11254 :
    exactRatioBlock 2825 100 11254 2799 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11354 :
    exactRatioBlock 2852 100 11354 2825 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11454 :
    exactRatioBlock 2875 100 11454 2852 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11554 :
    exactRatioBlock 2897 100 11554 2875 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11654 :
    exactRatioBlock 2924 100 11654 2897 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11754 :
    exactRatioBlock 2948 100 11754 2924 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11854 :
    exactRatioBlock 2969 100 11854 2948 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom11954 :
    exactRatioBlock 2994 100 11954 2969 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom12054 :
    exactRatioBlock 3020 100 12054 2994 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom12154 :
    exactRatioBlock 3044 100 12154 3020 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom12254 :
    exactRatioBlock 3069 100 12254 3044 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom12354 :
    exactRatioBlock 3091 100 12354 3069 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem ratioScanFrom12454 :
    exactRatioBlock 3104 46 12454 3091 = true := by
  decide +kernel

section

private theorem stitchRatioBounds (low middle high : ℕ)
    (lower : ∀ x : ℕ, low < x → x ≤ middle → 7254*count x ≤ 1810*x)
    (upper : ∀ x : ℕ, middle < x → x ≤ high → 7254*count x ≤ 1810*x) :
    ∀ x : ℕ, low < x → x ≤ high → 7254*count x ≤ 1810*x := by
  intro x hx hh
  by_cases hm : x ≤ middle
  · exact lower x hx hm
  · exact upper x (by omega) hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem directTailThrough12500 (x : ℕ) (hx : 10000 < x) (hcap : x ≤ 12500) :
    OMA.S_oeis_a342100.rho x ≤ OMA.S_oeis_a342100.rho 7254 := by
  have startCount : count 10000 = 2488 := by
    simpa only [scanAt10000] using (scan_correct 10000).total_eq.symm
  have block10000 := exactRatioBlock_correct startCount ratioScanFrom10000
  have through10054 := block10000.2
  have block10054 := exactRatioBlock_correct block10000.1 ratioScanFrom10054
  have through10154 := stitchRatioBounds 10000 10054 10154 through10054 block10054.2
  have block10154 := exactRatioBlock_correct block10054.1 ratioScanFrom10154
  have through10254 := stitchRatioBounds 10000 10154 10254 through10154 block10154.2
  have block10254 := exactRatioBlock_correct block10154.1 ratioScanFrom10254
  have through10354 := stitchRatioBounds 10000 10254 10354 through10254 block10254.2
  have block10354 := exactRatioBlock_correct block10254.1 ratioScanFrom10354
  have through10454 := stitchRatioBounds 10000 10354 10454 through10354 block10354.2
  have block10454 := exactRatioBlock_correct block10354.1 ratioScanFrom10454
  have through10554 := stitchRatioBounds 10000 10454 10554 through10454 block10454.2
  have block10554 := exactRatioBlock_correct block10454.1 ratioScanFrom10554
  have through10654 := stitchRatioBounds 10000 10554 10654 through10554 block10554.2
  have block10654 := exactRatioBlock_correct block10554.1 ratioScanFrom10654
  have through10754 := stitchRatioBounds 10000 10654 10754 through10654 block10654.2
  have block10754 := exactRatioBlock_correct block10654.1 ratioScanFrom10754
  have through10854 := stitchRatioBounds 10000 10754 10854 through10754 block10754.2
  have block10854 := exactRatioBlock_correct block10754.1 ratioScanFrom10854
  have through10954 := stitchRatioBounds 10000 10854 10954 through10854 block10854.2
  have block10954 := exactRatioBlock_correct block10854.1 ratioScanFrom10954
  have through11054 := stitchRatioBounds 10000 10954 11054 through10954 block10954.2
  have block11054 := exactRatioBlock_correct block10954.1 ratioScanFrom11054
  have through11154 := stitchRatioBounds 10000 11054 11154 through11054 block11054.2
  have block11154 := exactRatioBlock_correct block11054.1 ratioScanFrom11154
  have through11254 := stitchRatioBounds 10000 11154 11254 through11154 block11154.2
  have block11254 := exactRatioBlock_correct block11154.1 ratioScanFrom11254
  have through11354 := stitchRatioBounds 10000 11254 11354 through11254 block11254.2
  have block11354 := exactRatioBlock_correct block11254.1 ratioScanFrom11354
  have through11454 := stitchRatioBounds 10000 11354 11454 through11354 block11354.2
  have block11454 := exactRatioBlock_correct block11354.1 ratioScanFrom11454
  have through11554 := stitchRatioBounds 10000 11454 11554 through11454 block11454.2
  have block11554 := exactRatioBlock_correct block11454.1 ratioScanFrom11554
  have through11654 := stitchRatioBounds 10000 11554 11654 through11554 block11554.2
  have block11654 := exactRatioBlock_correct block11554.1 ratioScanFrom11654
  have through11754 := stitchRatioBounds 10000 11654 11754 through11654 block11654.2
  have block11754 := exactRatioBlock_correct block11654.1 ratioScanFrom11754
  have through11854 := stitchRatioBounds 10000 11754 11854 through11754 block11754.2
  have block11854 := exactRatioBlock_correct block11754.1 ratioScanFrom11854
  have through11954 := stitchRatioBounds 10000 11854 11954 through11854 block11854.2
  have block11954 := exactRatioBlock_correct block11854.1 ratioScanFrom11954
  have through12054 := stitchRatioBounds 10000 11954 12054 through11954 block11954.2
  have block12054 := exactRatioBlock_correct block11954.1 ratioScanFrom12054
  have through12154 := stitchRatioBounds 10000 12054 12154 through12054 block12054.2
  have block12154 := exactRatioBlock_correct block12054.1 ratioScanFrom12154
  have through12254 := stitchRatioBounds 10000 12154 12254 through12154 block12154.2
  have block12254 := exactRatioBlock_correct block12154.1 ratioScanFrom12254
  have through12354 := stitchRatioBounds 10000 12254 12354 through12254 block12254.2
  have block12354 := exactRatioBlock_correct block12254.1 ratioScanFrom12354
  have through12454 := stitchRatioBounds 10000 12354 12454 through12354 block12354.2
  have block12454 := exactRatioBlock_correct block12354.1 ratioScanFrom12454
  have through12500 := stitchRatioBounds 10000 12454 12500 through12454 block12454.2
  rw [bounded_registered_records.2.1]
  change (count x : ℚ)/x ≤ (1810 : ℚ)/7254
  have hxq : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  apply (div_le_div_iff₀ hxq (by decide : (0 : ℚ) < 7254)).2
  exact_mod_cast (show count x * 7254 ≤ 1810 * x by
    simpa only [Nat.mul_comm (count x) 7254] using through12500 x (by omega) hcap)

end

end AbundantRecords

theorem OMA.solution : OMA.R_oeis_a342100_R2.H2 := by
  intro x hx hcap
  by_cases hsmall : x ≤ 12500
  · exact AbundantRecords.directTailThrough12500 x hx hsmall
  · exact AbundantRecords.tunedEarlyBound x (by omega) hcap
