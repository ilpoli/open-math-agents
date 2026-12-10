import OMAReductions.R_oeis_a342100_R2_H3_R1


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

private theorem momentCoefficient_le_update (row : MomentRow) {p k : ℕ} (hp : 1 < p)
    (hk : 0 < k) (hk' : k ≤ 4) :
    row.coefficient k ≤ (updateMomentRow p row).coefficient k := by
  rw [updateMomentRow_coefficient row hk hk']
  have hden : 0 < p*(p-1)^k := Nat.mul_pos (by omega) (Nat.pow_pos_iff.2 (Or.inl (by omega)))
  have hsum : (p-1)^(k+1)+(p-1)^k = p*(p-1)^k := calc
    _ = (p-1)*(p-1)^k + 1*(p-1)^k := by simp only [Nat.pow_succ', Nat.one_mul]
    _ = (p-1+1)*(p-1)^k := (Nat.add_mul ..).symm
    _ = p*(p-1)^k := by rw [show p-1+1 = p by omega]
  have hpow : (p-1)^k ≤ p^k := Nat.pow_le_pow_left (Nat.sub_le _ _) k
  have hnum : row.coefficient k * (p*(p-1)^k) ≤ momentNumerator p k row := calc
    _ = ((p-1)^(k+1)+(p-1)^k)*row.coefficient k := by rw [hsum]; exact Nat.mul_comm _ _
    _ ≤ ((p-1)^(k+1)+p^k)*row.coefficient k := Nat.mul_le_mul_right _ (Nat.add_le_add_left hpow _)
    _ ≤ momentNumerator p k row := Nat.le_add_right _ _
  exact Nat.le_of_mul_le_mul_right (hnum.trans (le_ceilingQuotient_mul _ _ hden)) hden

private theorem momentCoefficient_monotone (limit : ℕ) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 4) :
    Monotone (fun i ↦ (momentRowAt limit i).coefficient k) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [momentRowAt]
  split
  · rename_i hp
    exact momentCoefficient_le_update _ hp.one_lt hk hk'
  · rfl

private theorem momentRisk_le_scaled (lo hi : MomentRow) {k d e s t : ℕ}
    (hcoeff : lo.coefficient k ≤ hi.coefficient k) (hd : 0 < d) (he : 0 < e)
    (hratio : s*e ≤ t*d) : momentRisk lo k d s ≤ momentRisk hi k e t := by
  have hpow : s^k*e^k ≤ t^k*d^k := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hratio k
  have hnum := Nat.mul_le_mul hcoeff hpow
  have hleft := le_ceilingQuotient_mul (hi.coefficient k*t^k) (e^k) (pow_pos he k)
  unfold momentRisk
  apply (ceilQuotient_le_iff (pow_pos hd k)).2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos he k)
  calc
    lo.coefficient k*s^k*e^k = lo.coefficient k*(s^k*e^k) := Nat.mul_assoc ..
    _ ≤ hi.coefficient k*(t^k*d^k) := hnum
    _ = hi.coefficient k*t^k*d^k := (Nat.mul_assoc ..).symm
    _ ≤ (ceilingQuotient (hi.coefficient k*t^k) (e^k)*e^k)*d^k := Nat.mul_le_mul_right _ hleft
    _ = ceilingQuotient (hi.coefficient k*t^k) (e^k)*d^k*e^k := by ac_rfl

private theorem cofactorRisk_le_scaled (lo hi : MomentRow) {d e s t : ℕ}
    (hcoeff : ∀ k, 0 < k → k ≤ 4 → lo.coefficient k ≤ hi.coefficient k)
    (hd : 0 < d) (he : 0 < e) (hratio : s*e ≤ t*d) : cofactorRisk lo d s ≤ cofactorRisk hi e t := by
  have hb (k : ℕ) (hk : 0 < k) (hk' : k ≤ 4) :
      momentRisk lo k d s ≤ momentRisk hi k e t :=
    momentRisk_le_scaled lo hi (hcoeff k hk hk') hd he hratio
  unfold cofactorRisk
  exact min_le_min le_rfl (min_le_min (hb 1 (by decide) (by decide))
    (min_le_min (hb 2 (by decide) (by decide))
      (min_le_min (hb 3 (by decide) (by decide)) (hb 4 (by decide) (by decide)))))

private theorem saturatedProbability_le_scale (rows : ℕ → MomentRow) (limit a p sigma : ℕ) :
    saturatedProbability rows limit a p sigma ≤ momentScale := by
  unfold saturatedProbability
  split
  · exact min_le_left _ _
  · rfl

private theorem saturatedProbability_antitone (rows : ℕ → MomentRow) {limit a q r sigma : ℕ}
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hq : 1 ≤ q) (hqr : q ≤ r) (hr : r ≤ limit) :
    saturatedProbability rows limit a r sigma ≤ saturatedProbability rows limit a q sigma := by
  by_cases hdq : sigma*q < 2*(a*(q-1))
  · have hdqQ : (sigma : ℚ)*q < 2*((a : ℚ)*((q : ℚ)-1)) := by
      exact_mod_cast (show sigma*q < 2*(a*(q-1)) from hdq)
    have hqQ : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have hrQ : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
    have hqrQ : (q : ℚ) ≤ r := by exact_mod_cast hqr
    have hnonneg : (0 : ℚ) ≤ a := by positivity
    have hcross : (r : ℚ) * (2*((a : ℚ)*((q : ℚ)-1)) - sigma*q) ≤
        (q : ℚ) * (2*((a : ℚ)*((r : ℚ)-1)) - sigma*r) := by
      nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hqrQ)]
    have hdrQ : (sigma : ℚ)*r < 2*((a : ℚ)*((r : ℚ)-1)) := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos hqQ.le (sub_nonpos.mpr h)
      have hp := mul_pos hrQ (sub_pos.mpr hdqQ)
      exact (not_lt_of_ge (hcross.trans hn)) hp
    have hdr : sigma*r < 2*(a*(r-1)) := by
      have hcast : ((r-1 : ℕ) : ℚ) = (r : ℚ)-1 := Nat.cast_sub (hq.trans hqr)
      rw [← hcast] at hdrQ
      exact_mod_cast hdrQ
    have hcrossNat : (sigma*r)*(2*(a*(q-1))-sigma*q) ≤
        (sigma*q)*(2*(a*(r-1))-sigma*r) := by
      have h := mul_le_mul_of_nonneg_left hcross (show (0 : ℚ) ≤ sigma by positivity)
      have hqcast : ((2*(a*(q-1))-sigma*q : ℕ) : ℚ) =
          2*((a : ℚ)*((q : ℚ)-1))-sigma*q := by
        simp [Nat.cast_sub hdq.le, Nat.cast_sub hq]
      have hrcast : ((2*(a*(r-1))-sigma*r : ℕ) : ℚ) =
          2*((a : ℚ)*((r : ℚ)-1))-sigma*r := by
        simp [Nat.cast_sub hdr.le, Nat.cast_sub (hq.trans hqr)]
      rw [← hqcast, ← hrcast] at h
      simp only [← mul_assoc] at h ⊢
      exact_mod_cast h
    unfold saturatedProbability
    rw [if_pos ⟨hr, hdr⟩, if_pos ⟨hqr.trans hr, hdq⟩, hrows (r+1) (by omega) (by omega),
      hrows (q+1) (by omega) (by omega)]
    exact cofactorRisk_le_scaled _ _
      (fun k hk hk' ↦ momentCoefficient_monotone limit hk hk' (by omega))
      (by omega) (by omega) hcrossNat
  · have hq' : saturatedProbability rows limit a q sigma = momentScale := by
      simp [saturatedProbability, hdq]
    rw [hq']
    exact saturatedProbability_le_scale rows limit a r sigma

end


section

/-- The nonterminal primes each contribute one positive-exponent class. -/
private theorem classCount_sum_chain {p : ℕ} {rest : List ℕ} (h : PrimeChain p rest) (a x : ℕ) :
    ∀ pre last, p::rest = pre ++ [last] →
      classCount a p x = (pre.map (fun q ↦ classCount (a*q) q x)).sum + classCount a last x := by
  induction h with
  | endAt p =>
    intro pre last heq
    cases pre with
    | nil => simpa using congrArg (fun l : List ℕ ↦ classCount a (l.headD 0) x) heq
    | cons hd tl => simp at heq
  | @next p q rest hp hpq hgap chain ih =>
    intro pre last heq
    cases pre with
    | nil => simp at heq
    | cons hd tl =>
      have hpHd : p = hd := (List.cons.inj heq).1
      subst hd
      have ht := ih tl last (List.cons.inj heq).2
      rw [classCount_split hp, classCount_skip hpq hgap, ht]
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem PrimeChain.mem_upper {p : ℕ} {rest : List ℕ} (h : PrimeChain p rest)
    {q : ℕ} (hq : q ∈ p::rest) : p ≤ q := by
  induction h with
  | endAt p =>
    have heq : q = p := List.mem_singleton.mp hq
    exact heq.symm.le
  | next hp hpq _ _ ih =>
    rcases List.mem_cons.1 hq with rfl | hm
    · rfl
    · exact hpq.le.trans (ih hm)

private theorem PrimeChain.smooth_of_mem {p a : ℕ} {rest : List ℕ} (h : PrimeChain p rest)
    (hs : smoothBelow p a) {q : ℕ} (hq : q ∈ p::rest) : smoothBelow q a :=
  fun r hr ↦ (hs r hr).trans_le (h.mem_upper hq)

private theorem PrimeChain.prePrime {p : ℕ} {rest : List ℕ} (h : PrimeChain p rest)
    {pre : List ℕ} {last q : ℕ} (heq : p::rest = pre ++ [last]) (hq : q ∈ pre) : q.Prime := by
  induction h generalizing pre with
  | endAt p =>
    cases pre with
    | nil => simp at hq
    | cons hd tl => simp at heq
  | @next p s rest hp hpq hgap chain ih =>
    cases pre with
    | nil => simp at hq
    | cons hd tl =>
      have hhd : p = hd := (List.cons.inj heq).1
      subst hd
      rcases List.mem_cons.1 hq with rfl | ht
      · exact hp
      · exact ih (List.cons.inj heq).2 ht

/-- Consecutive groups, each lying between its first prime and `p + p / width`. -/
private def primeGroups (width : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, xs => xs.map (fun p ↦ [p])
  | _, [] => []
  | fuel+1, p::rest =>
    let inGroup := fun q ↦ decide (q ≤ p+p/width)
    (p::rest.takeWhile inGroup)::primeGroups width fuel (rest.dropWhile inGroup)

private theorem primeGroups_flatten (width fuel : ℕ) (xs : List ℕ) :
    (primeGroups width fuel xs).flatten = xs := by
  induction fuel generalizing xs with
  | zero =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [primeGroups, List.map_cons, List.flatten_cons, List.singleton_append] using congrArg (List.cons x) ih
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons p rest => simp [primeGroups, ih, List.takeWhile_append_dropWhile]

private theorem primeGroups_ordered (width fuel : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (· ≤ ·)) :
    ∀ p ps, p::ps ∈ primeGroups width fuel xs → ∀ q ∈ ps, p ≤ q := by
  induction fuel generalizing xs with
  | zero =>
    intro p ps hg q hq
    obtain ⟨r, hr, he⟩ := List.mem_map.1 hg
    have he' : ps = [] := (List.cons.inj he).2.symm
    simp [he'] at hq
  | succ fuel ih =>
    cases xs with
    | nil => simp [primeGroups]
    | cons r rest =>
      intro p ps hg q hq
      simp only [primeGroups, List.mem_cons] at hg
      obtain ⟨hh, ht⟩ := List.pairwise_cons.1 hs
      rcases hg with he | hg
      · obtain ⟨heq, rfl⟩ := List.cons.inj he
        subst p
        exact hh q ((List.takeWhile_sublist _).subset hq)
      · exact ih _ (ht.sublist (List.dropWhile_sublist _)) _ _ hg q hq

private theorem PrimeChain.pairwise {p : ℕ} {rest : List ℕ} (h : PrimeChain p rest) :
    (p::rest).Pairwise (· ≤ ·) := by
  induction h with
  | endAt p => simp
  | next hp hpq _ htail ih =>
    exact List.pairwise_cons.2 ⟨fun _ hq ↦ hpq.le.trans (htail.mem_upper hq), ih⟩

private theorem group_sum_flatten {α : Type*} (f : α → ℕ) (groups : List (List α)) :
    ((groups.flatten).map f).sum = (groups.map (fun group ↦ (group.map f).sum)).sum := by
  induction groups with
  | nil => rfl
  | cons g groups ih => simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

end


section

private def reciprocalWeight (q : ℕ) : ℕ := ceilingQuotient momentScale q

private def harmonicWeight (group : List ℕ) : ℕ := (group.map reciprocalWeight).sum

private def groupedRate (a numerator harmonic members error : ℕ) : ℕ :=
  ceilingQuotient (numerator*harmonic) (momentScale*a) + members*error

private theorem groupedRate_valid (a x numerator error : ℕ) (group : List ℕ) (ha : 0 < a)
    (hc : ∀ q ∈ group, (momentScale : ℚ)*(classCount (a*q) q x : ℚ) ≤
      (x : ℚ)*((numerator : ℚ)*reciprocalWeight q/(momentScale*a)+error)) :
    momentScale*(group.map (fun q ↦ classCount (a*q) q x)).sum ≤
      x*groupedRate a numerator (harmonicWeight group) group.length error := by
  have hpos : 0 < momentScale*a := Nat.mul_pos (by decide) ha
  have hsum : (momentScale : ℚ)*((group.map (fun q ↦ classCount (a*q) q x)).sum : ℚ) ≤
      (x : ℚ)*((numerator : ℚ)*harmonicWeight group/(momentScale*a)+group.length*error) := by
    induction group with
    | nil => simp [harmonicWeight]
    | cons q qs ih =>
      have h := hc q (by simp)
      have ht := ih (fun q' hq' ↦ hc q' (List.mem_cons_of_mem _ hq'))
      simp only [harmonicWeight, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one] at h ht ⊢
      convert add_le_add h ht using 1 <;> first | rfl | ring
  have hrate := rational_le_ceilingQuotient (numerator*harmonicWeight group) (momentScale*a) hpos
  push_cast at hrate
  have hx : (0 : ℚ) ≤ x := by positivity
  have h := hsum.trans (mul_le_mul_of_nonneg_left
    (add_le_add hrate (le_refl ((group.length : ℚ)*error))) hx)
  unfold groupedRate
  exact_mod_cast h

private theorem cast_div_floor_le {x d : ℕ} (hd : 0 < d) : ((x/d : ℕ) : ℚ) ≤ (x : ℚ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast Nat.div_mul_le_self x d

private theorem cofactor_size_le_weight {a q x : ℕ} (ha : 0 < a) (hq : 0 < q) :
    ((x/(a*q) : ℕ) : ℚ) ≤ (x : ℚ)*reciprocalWeight q/(momentScale*a) := by
  have hs : (0 : ℚ) < momentScale := by norm_num [momentScale]
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hx : (0 : ℚ) ≤ x := by positivity
  have hrw := rational_le_ceilingQuotient momentScale q hq
  calc
    _ ≤ (x : ℚ)/((a : ℚ)*q) := by
      simpa only [Nat.cast_mul] using cast_div_floor_le (x := x) (Nat.mul_pos ha hq)
    _ = (x : ℚ)*((momentScale : ℚ)/q)/(momentScale*a) := by
      have hqq : (0 : ℚ) < q := by exact_mod_cast hq
      field_simp [haq.ne', hqq.ne', hs.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrw hx) (by positivity)

private theorem saturatedClassCount_scaled (rows : ℕ → MomentRow) {limit a q sigma x : ℕ}
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hq : q.Prime) (hs : smoothBelow q a)
    (hσ : divisorSum a = sigma) :
    (momentScale : ℚ)*(classCount (a*q) q x : ℚ) ≤
      ((x/(a*q) : ℕ) : ℚ)*saturatedProbability rows limit a q sigma := by
  unfold saturatedProbability
  split
  · rename_i h
    have hb := saturatedCofactors_risk a q 1 (x/(a*q)) limit sigma ha hq hlimit h.1 hs hσ h.2
    rw [hrows (q+1) (by omega) (by omega), show limit+1-(q+1) = limit-q by omega]
    rw [mul_comm]
    apply (le_div_iff₀ (by norm_num [momentScale] : (0 : ℚ) < momentScale)).1
    simpa only [classCount, pow_one] using hb
  · rw [mul_comm (momentScale : ℚ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show classCount (a*q) q x ≤ x/(a*q) by
      simpa [classCount, abundantSlice] using
        (Finset.card_filter_le (s := Finset.Icc 1 (x/(a*q)))
          (fun m ↦ roughAtLeast q m ∧ abundant (a*q*m))))

private theorem groupedMoment_valid (rows : ℕ → MomentRow) {limit a p sigma x : ℕ}
    (group : List ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hp : 0 < p) (hσ : divisorSum a = sigma)
    (hgroup : ∀ q ∈ group, p ≤ q ∧ q ≤ limit ∧ q.Prime ∧ smoothBelow q a) :
    momentScale*(group.map (fun q ↦ classCount (a*q) q x)).sum ≤
      x*groupedRate a (saturatedProbability rows limit a p sigma) (harmonicWeight group) group.length 0 := by
  apply groupedRate_valid _ _ _ _ _ ha
  intro q hq
  obtain ⟨hpq, hql, hqp, hqs⟩ := hgroup q hq
  have hmono := saturatedProbability_antitone rows (a := a) (sigma := sigma) hrows hp hpq hql
  have hmonoQ : (saturatedProbability rows limit a q sigma : ℚ) ≤
      saturatedProbability rows limit a p sigma := by exact_mod_cast hmono
  have hsize := cofactor_size_le_weight (x := x) ha hqp.pos
  have hbound := saturatedClassCount_scaled rows (x := x) hrows hlimit ha hqp hqs hσ
  have h := hbound.trans (mul_le_mul hsize hmonoQ (by positivity) (by positivity))
  push_cast
  simp only [add_zero]
  convert h using 1 <;> first | rfl | ring

private theorem groupedWheel_valid {a p x start : ℕ} (wheel : Wheel) (hw : wheel.valid)
    (ha : 0 < a) (hstart : 0 < start) (hx : start ≤ x) (hp : wheel.lastPrime < p)
    (group : List ℕ) (hg : ∀ q ∈ group, p ≤ q ∧ 0 < q) :
    momentScale*(group.map (fun q ↦ classCount (a*q) q x)).sum ≤
      x*groupedRate a (wheel.line start).density (harmonicWeight group) group.length
        (wheel.line start).correction := by
  apply groupedRate_valid _ _ _ _ _ ha
  intro q hq
  obtain ⟨hpq, hq0⟩ := hg q hq
  have hscale : (0 : ℚ) ≤ momentScale := by positivity
  have hxQ : (0 : ℚ) ≤ x := by positivity
  have hsQ : (0 : ℚ) < start := by exact_mod_cast hstart
  have hxs : (start : ℚ) ≤ x := by exact_mod_cast hx
  have hcc : (classCount (a*q) q x : ℚ) ≤ (roughCount wheel.modulus (x/(a*q)) : ℚ) := by
    exact_mod_cast classCount_le_wheel wheel hw (hp.trans_le hpq) (a := a*q) (x := x)
  have hden := rational_le_ceilingQuotient (momentScale*wheel.residues) wheel.modulus hw.1
  have herr := rational_le_ceilingQuotient (momentScale*wheel.discrepancy) (wheel.discrepancyDen*start)
    (Nat.mul_pos hw.2.1 hstart)
  have hdenQ : (momentScale : ℚ)*wheel.density ≤ (wheel.line start).density := by
    unfold Wheel.density Wheel.line
    push_cast at hden
    simpa only [mul_div_assoc] using hden
  have herrQ : (momentScale : ℚ)*wheel.error / start ≤ (wheel.line start).correction := by
    unfold Wheel.error Wheel.line
    push_cast at herr
    simpa only [mul_div_assoc, div_div] using herr
  have hc := mul_le_mul_of_nonneg_left (hcc.trans (Wheel.count_le hw (x/(a*q)))) hscale
  have hm := mul_le_mul hdenQ (cofactor_size_le_weight (x := x) ha hq0) (by positivity) (by positivity)
  have he : (momentScale : ℚ)*wheel.error ≤ (x : ℚ)*(wheel.line start).correction := by
    calc
      _ = (momentScale : ℚ)*wheel.error / start*start := (div_mul_cancel₀ _ hsQ.ne').symm
      _ ≤ ((wheel.line start).correction : ℚ)*x := mul_le_mul herrQ hxs hsQ.le (by positivity)
      _ = _ := mul_comm _ _
  apply hc.trans
  convert add_le_add hm he using 1 <;> ring

end


section

private def groupedWeight (a harmonic members : ℕ) (line : WheelLine) : ℕ :=
  line.density*harmonic + members*line.correction*(momentScale*a)

/-- Pick the smallest bound before the shared division. -/
private def bestGroupRate (lines : List WheelLine) (a probability first harmonic members : ℕ) : ℕ :=
  ceilingQuotient ((lines.filter (fun line ↦ decide (line.prime < first))).foldl
    (fun n line ↦ min n (groupedWeight a harmonic members line)) (probability*harmonic))
    (momentScale*a)

private theorem bestGroupRate_valid (rows : ℕ → MomentRow) {limit a p sigma x start : ℕ}
    (group : List ℕ)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (ha : 0 < a) (hp : 0 < p) (hσ : divisorSum a = sigma)
    (hstart : 0 < start) (hx : start ≤ x)
    (hgroup : ∀ q ∈ group, p ≤ q ∧ q ≤ limit ∧ q.Prime ∧ smoothBelow q a) :
    momentScale*(group.map (fun q ↦ classCount (a*q) q x)).sum ≤
      x*bestGroupRate (roughWheels.map (Wheel.line start)) a (saturatedProbability rows limit a p sigma)
        p (harmonicWeight group) group.length := by
  let valid := (roughWheels.map (Wheel.line start)).filter (fun line ↦ decide (line.prime < p))
  let weight := groupedWeight a (harmonicWeight group) group.length
  let b := saturatedProbability rows limit a p sigma*harmonicWeight group
  have hd : 0 < momentScale*a := Nat.mul_pos (by decide) ha
  have h (u : ℕ) (ls : List WheelLine) :
      ceilingQuotient (ls.foldl (fun n line ↦ min n (weight line)) u) (momentScale*a) =
        ls.foldl (fun n line ↦ min n (ceilingQuotient (weight line) (momentScale*a)))
          (ceilingQuotient u (momentScale*a)) := by
    induction ls generalizing u with
    | nil => rfl
    | cons l ls ih => simp only [List.foldl_cons, ih, ceilQuotient_min hd]
  change _ ≤ x*ceilingQuotient (valid.foldl (fun n line ↦ min n (weight line)) b) (momentScale*a)
  rw [h]
  have he (u : ℕ) (ls : List WheelLine) : x * (ls.foldl
      (fun n line ↦ min n (ceilingQuotient (weight line) (momentScale*a))) u) =
      ls.foldl (fun n line ↦ min n (x * ceilingQuotient (weight line) (momentScale*a))) (x*u) := by
    induction ls generalizing u with
    | nil => rfl
    | cons l ls ih => simp only [List.foldl_cons, ih, mul_min]
  rw [he]
  apply le_foldl_min
  · simpa only [groupedRate, Nat.mul_zero, add_zero] using
      groupedMoment_valid rows group hrows hlimit ha hp hσ hgroup
  · intro line hl
    obtain ⟨hl, hm⟩ := List.mem_filter.1 hl
    obtain ⟨wheel, hw, rfl⟩ := List.mem_map.1 hl
    have hb := groupedWheel_valid wheel (roughWheels_valid wheel hw) ha hstart hx
      (of_decide_eq_true hm) group (fun q hq ↦ ⟨(hgroup q hq).1, (hgroup q hq).2.2.1.pos⟩)
    simpa only [weight, groupedWeight, groupedRate, ceilQuotient_add_multiple hd] using hb

private def groupTailBound (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit width : ℕ) (ps : List ℕ) (a sigma : ℕ) : ℕ :=
  let terminal := ps.getLastD 0
  let groups := primeGroups width ps.length ps.dropLast
  let rate := fun group : List ℕ ↦
    let p := group.headD 0
    bestGroupRate lines a (saturatedProbability rows limit a p sigma) p (harmonicWeight group) group.length
  (groups.map rate).sum + params.deficient a terminal sigma

private theorem groupTailBound_valid (rows : ℕ → MomentRow) (params : ClassBounds)
    {limit width p a sigma start x : ℕ} {rest : List ℕ}
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hlimit : 0 < limit) (hstart : 0 < start) (hx : start ≤ x)
    (hchain : PrimeChain p rest) (hcap : ∀ q ∈ p::rest, q ≤ limit)
    (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma)
    (hexact : ∀ q, smoothBelow q a → momentScale*classCount a q x ≤ x*params.deficient a q sigma) :
    momentScale*classCount a p x ≤
      x*groupTailBound rows params (roughWheels.map (Wheel.line start)) limit width (p::rest) a sigma := by
  let ps := p::rest
  let last := ps.getLastD 0
  let pre := ps.dropLast
  let groups := primeGroups width ps.length pre
  let f := fun q ↦ classCount (a*q) q x
  let rate := fun group : List ℕ ↦
    let first := group.headD 0
    bestGroupRate (roughWheels.map (Wheel.line start)) a
      (saturatedProbability rows limit a first sigma) first (harmonicWeight group) group.length
  have heq : p::rest = pre ++ [last] := by
    simpa only [last, pre, ps, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil p rest), Option.getD_some] using
      (List.dropLast_concat_getLast (List.cons_ne_nil p rest)).symm
  have hl : last ∈ p::rest := by rw [heq]; simp
  have hprim (g : List ℕ) (hg : g ∈ groups) {q : ℕ} (hq : q ∈ g) : q.Prime ∧ q ∈ pre := by
    have hm := List.mem_flatten_of_mem hg hq
    rw [primeGroups_flatten] at hm
    exact ⟨hchain.prePrime heq hm, hm⟩
  have hs : ∀ g ∈ groups, momentScale*(g.map f).sum ≤ x*rate g := by
    intro g hg
    cases g with
    | nil => simp
    | cons q qs =>
      have hq : q ∈ q::qs := List.mem_cons_self
      have hp := (hprim _ hg hq).1.pos
      apply bestGroupRate_valid rows (q::qs) hrows hlimit ha hp hσ hstart hx
      intro r hr
      obtain ⟨hrprime, hrpre⟩ := hprim _ hg hr
      have hrps : r ∈ p::rest := by rw [heq]; exact List.mem_append_left _ hrpre
      have hordered := primeGroups_ordered width ps.length pre
        (hchain.pairwise.sublist (List.dropLast_sublist _)) q qs hg
      refine ⟨?_, hcap r hrps, hrprime, hchain.smooth_of_mem hsm hrps⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact hordered r hr
  have hsum : ∀ gs : List (List ℕ), (∀ g ∈ gs, momentScale*(g.map f).sum ≤ x*rate g) →
      momentScale*(gs.map (fun g ↦ (g.map f).sum)).sum ≤ x*(gs.map rate).sum := by
    intro gs hs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (hs g List.mem_cons_self) (ih (fun g hg ↦ hs g (List.mem_cons_of_mem _ hg)))
  have hg := hsum groups hs
  rw [← group_sum_flatten, primeGroups_flatten] at hg
  change _ ≤ x*((groups.map rate).sum + params.deficient a last sigma)
  rw [classCount_sum_chain hchain a x pre last heq, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add hg (hexact last (hchain.smooth_of_mem hsm hl))

private def groupedCoverClasses (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit width : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], p, a, sigma => params.deficient a p sigma
  | q::rest, p, a, sigma =>
    if 2*a ≤ sigma then params.rich a p
    else if params.stop a p sigma then params.deficient a p sigma
    else if params.smoothLimit < a*p then groupTailBound rows params lines limit width (p::q::rest) a sigma
    else eagerPowerBound (fun d ↦ params.rich d p)
      (fun e ↦ withNat (a*p^e) fun factor ↦ withNat (sigma*geometric p (e+1)) fun sig ↦
        groupedCoverClasses rows params lines limit width rest q factor sig)
      (params.remainder a p sigma) a p sigma params.smoothLimit params.exponentFuel 0

private theorem groupedCoverClasses_valid (rows : ℕ → MomentRow) (params : ClassBounds)
    {limit width start x : ℕ} (hlimit : 0 < limit) (hstart : 0 < start) (hx : start ≤ x)
    (hrows : ∀ q : ℕ, 0 < q → q ≤ limit+1 → rows q = momentRowAt limit (limit+1-q))
    (hrich : ∀ a p : ℕ, momentScale*classCount a p x ≤ x*params.rich a p)
    (hexact : ∀ a p sigma : ℕ, 0 < a → smoothBelow p a → divisorSum a = sigma →
      momentScale*classCount a p x ≤ x*params.deficient a p sigma)
    (htail : ∀ a p sigma e : ℕ, 0 < a → p.Prime → smoothBelow p a → divisorSum a = sigma →
      momentScale*classCount (a*p^e) p x ≤ x*params.remainder a p sigma e)
    {p : ℕ} {rest : List ℕ} (hchain : PrimeChain p rest) (hcap : ∀ q ∈ p::rest, q ≤ limit)
    (a sigma : ℕ) (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma) :
    momentScale*classCount a p x ≤
      x*groupedCoverClasses rows params (roughWheels.map (Wheel.line start)) limit width rest p a sigma := by
  induction hchain generalizing a sigma with
  | endAt p => exact hexact _ _ _ ha hsm hσ
  | @next p q rest hp hpq hgap hrest ih =>
    rw [groupedCoverClasses]
    split
    · exact hrich _ _
    split
    · exact hexact _ _ _ ha hsm hσ
    split
    · exact groupTailBound_valid rows params hrows hlimit hstart hx
        (.next hp hpq hgap hrest) hcap ha hsm hσ
        (fun s hs ↦ hexact _ s _ ha hs hσ)
    · simp only [eagerPowerBound_eq, withNat_spec]
      have hc (e : ℕ) : momentScale*classCount (a*p^e) (p+1) x ≤
          x*groupedCoverClasses rows params (roughWheels.map (Wheel.line start)) limit width rest q
            (a*p^e) (sigma*geometric p (e+1)) := by
        have hs (r : ℕ) (hr : r ∈ (a*p^e).primeFactors) :=
          (smoothBelow_mul_pow ha hp hsm e r hr).trans_le hpq
        rw [classCount_skip hpq hgap]
        exact ih (fun r hr ↦ hcap r (List.mem_cons_of_mem _ hr)) _ _ (Nat.mul_pos ha (Nat.pow_pos_iff.mpr (Or.inl hp.pos))) hs
          ((divisorSum_mul_prime_pow ha hp hsm e).trans (by rw [hσ]))
      simpa only [pow_zero, mul_one] using primePowerBound_valid (fun d ↦ params.rich d p)
        (fun e ↦ groupedCoverClasses rows params (roughWheels.map (Wheel.line start)) limit width rest q
          (a*p^e) (sigma*geometric p (e+1)))
        (params.remainder a p sigma) a p sigma params.smoothLimit x hp (fun d ↦ hrich d p) hc
        (fun e ↦ htail a p sigma e ha hp hsm hσ) params.exponentFuel 0

end


private def eagerScoreSum {α : Type} (score : α → ℕ) : List α → ℕ → ℕ
  | [], total => total
  | hd::tl, total => withNat (total + score hd) fun next ↦ eagerScoreSum score tl next

private theorem eagerScoreSum_eq {α : Type} (score : α → ℕ) (xs : List α) (total : ℕ) :
    eagerScoreSum score xs total = total + (xs.map score).sum := by
  induction xs generalizing total with
  | nil => simp [eagerScoreSum]
  | cons hd tl ih => simp only [eagerScoreSum, withNat_spec, ih, List.map_cons, List.sum_cons, Nat.add_assoc]


section

private inductive WheelEnvelope where
  | leaf (line : WheelLine)
  | fork (densityDelta correctionDelta : ℕ) (lower higher : WheelEnvelope)

private def WheelEnvelope.pick (mass factor : ℕ) : WheelEnvelope → WheelLine
  | .leaf line => line
  | .fork densityDelta correctionDelta lower higher =>
    if factor*correctionDelta ≤ densityDelta*mass then lower.pick mass factor else higher.pick mass factor

private def WheelEnvelope.lines : WheelEnvelope → List WheelLine
  | .leaf line => [line]
  | .fork _ _ lower higher => lower.lines ++ higher.lines

private theorem WheelEnvelope.pick_mem (mass factor : ℕ) (envelope : WheelEnvelope) :
    envelope.pick mass factor ∈ envelope.lines := by
  induction envelope with
  | leaf line => simp [WheelEnvelope.pick, WheelEnvelope.lines]
  | fork d c lower higher hl hh =>
    rw [WheelEnvelope.pick, WheelEnvelope.lines, List.mem_append]
    split
    · exact Or.inl hl
    · exact Or.inr hh

end


private def wheelEnvelopeAtTrillion : WheelEnvelope :=
  .fork 7435827061617881 277144730
    (.fork 1209113920018347 1478105228
      (.fork 3015306361648921 17737262737
        (.fork 2617058351619818 35474525475
          (.leaf ⟨53, 136087034284230542, 70949050950⟩)
          (.leaf ⟨47, 138704092635850360, 35474525475⟩))
        (.fork 3374271404702364 8868631369
          (.leaf ⟨43, 141719398997499281, 17737262738⟩)
          (.leaf ⟨41, 145093670402201645, 8868631369⟩)))
      (.fork 5095071712966201 1108578921
        (.fork 688523204454892 369526307
          (.leaf ⟨37, 148721012162256686, 4434315685⟩)
          (.leaf ⟨31, 152852151388986038, 2217157843⟩))
        (.fork 5640972253641152 554289461
          (.leaf ⟨29, 157947223101952239, 1108578922⟩)
          (.leaf ⟨23, 163588195355593391, 554289461⟩))))
    (.fork 20779220779220779 19632711
      (.fork 11282834812246577 69286183
        (.fork 1900266915746792 27714473
          (.leaf ⟨19, 171024022417211272, 277144731⟩)
          (.leaf ⟨17, 180525356995945232, 138572366⟩))
        (.fork 15984015984015984 20077579
          (.leaf ⟨13, 191808191808191809, 69286183⟩)
          (.leaf ⟨11, 207792207792207793, 49208604⟩)))
      (.fork 66666666666666667 5208333
        (.fork 38095238095238095 11346726
          (.leaf ⟨7, 228571428571428572, 29575893⟩)
          (.leaf ⟨5, 266666666666666667, 18229167⟩))
        (.fork 166666666666666666 3255209
          (.leaf ⟨3, 333333333333333334, 13020834⟩)
          (.leaf ⟨2, 500000000000000000, 9765625⟩))))

private def envelopeGroupRate (lines : List WheelLine) (a probability first harmonic members : ℕ) : ℕ :=
  if 53 < first then
    let denominator := momentScale*a
    let line := wheelEnvelopeAtTrillion.pick harmonic (members*denominator)
    ceilingQuotient (min (probability*harmonic) (groupedWeight a harmonic members line)) denominator
  else bestGroupRate lines a probability first harmonic members


section

deriving instance DecidableEq for WheelLine

private theorem envelope_lines_at_trillion :
    wheelEnvelopeAtTrillion.lines.reverse = roughWheels.map (Wheel.line 51200000000) := by
  decide +kernel

private theorem envelope_prime_le (line : WheelLine) (h : line ∈ wheelEnvelopeAtTrillion.lines) :
    line.prime ≤ 53 := by
  have hcheck : wheelEnvelopeAtTrillion.lines.all (fun l ↦ decide (l.prime ≤ 53)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.1 hcheck line h)

private theorem foldl_min_le_seed {α : Type*} (weight : α → ℕ) (xs : List α) (seed : ℕ) :
    xs.foldl (fun n x ↦ min n (weight x)) seed ≤ seed := by
  induction xs generalizing seed with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_index {α : Type*} (weight : α → ℕ) (xs : List α) (seed : ℕ)
    {x : α} (hx : x ∈ xs) : xs.foldl (fun n y ↦ min n (weight y)) seed ≤ weight x := by
  induction xs generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.1 hx with rfl | hm
    · exact (foldl_min_le_seed weight ys _).trans (min_le_right _ _)
    · exact ih _ hm

private theorem bestGroupRate_le_envelope {a probability first harmonic members : ℕ}
    (lines : List WheelLine) (hline : wheelEnvelopeAtTrillion.lines.reverse = lines) :
    bestGroupRate lines a probability first harmonic members ≤
      envelopeGroupRate lines a probability first harmonic members := by
  by_cases ha : a = 0
  · subst a
    by_cases hp : 53 < first
    · simp [envelopeGroupRate, bestGroupRate, ceilingQuotient, hp]
    · simp [envelopeGroupRate, hp]
  unfold envelopeGroupRate
  split
  · rename_i hfirst
    let line := wheelEnvelopeAtTrillion.pick harmonic (members*(momentScale*a))
    have he := WheelEnvelope.pick_mem harmonic (members*(momentScale*a)) wheelEnvelopeAtTrillion
    have hl : line ∈ lines := by rw [← hline, List.mem_reverse]; exact he
    have hm : line ∈ lines.filter (fun l ↦ decide (l.prime < first)) :=
      List.mem_filter.2 ⟨hl, decide_eq_true ((envelope_prime_le line he).trans_lt hfirst)⟩
    unfold bestGroupRate
    apply ceilQuotient_mono (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero ha))
    exact le_min (foldl_min_le_seed _ _ _) (foldl_min_le_index _ _ _ hm)
  · exact le_rfl

end


section


private structure GroupSummary where
  first : ℕ
  harmonic : ℕ
  members : ℕ
  deriving DecidableEq

private def summarizeGroup (group : List ℕ) : GroupSummary :=
  ⟨group.headD 0, harmonicWeight group, group.length⟩

private structure GroupPlan where
  last : ℕ
  groups : List GroupSummary
  deriving DecidableEq

private def makeGroupPlan (width : ℕ) (ps : List ℕ) : GroupPlan :=
  ⟨ps.getLastD 0, (primeGroups width ps.length ps.dropLast).map summarizeGroup⟩

private inductive GroupIndex where
  | leaf (plan : GroupPlan)
  | fork (leftMax : ℕ) (left right : GroupIndex)

private def GroupIndex.get (p : ℕ) : GroupIndex → GroupPlan
  | .leaf plan => plan
  | .fork leftMax left right => if p ≤ leftMax then left.get p else right.get p

private def checkGroupIndex (index : GroupIndex) (width : ℕ) : List ℕ → Bool
  | [] => true
  | p::rest => decide (index.get p = makeGroupPlan width (p::rest)) && checkGroupIndex index width rest

private theorem checkGroupIndex_valid (index : GroupIndex) (width : ℕ) (schedule : List ℕ)
    (hcheck : checkGroupIndex index width schedule = true) {p : ℕ} {rest : List ℕ}
    (hs : p::rest <:+ schedule) : index.get p = makeGroupPlan width (p::rest) := by
  induction schedule with
  | nil =>
    have hl := hs.length_le
    simp at hl
  | cons q qs ih =>
    simp only [checkGroupIndex, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases List.suffix_cons_iff.1 hs with heq | ht
    · have hp : p = q := (List.cons.inj heq).1
      subst p
      have hr : rest = qs := (List.cons.inj heq).2
      subst rest
      exact hcheck.1
    · exact ih hcheck.2 ht

private def GroupPlan.bound (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit a sigma : ℕ) (plan : GroupPlan) : ℕ :=
  eagerScoreSum (fun group : GroupSummary ↦ envelopeGroupRate lines a
    (saturatedProbability rows limit a group.first sigma) group.first group.harmonic group.members)
    plan.groups (params.deficient a plan.last sigma)

private def plannedCoverClasses (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit : ℕ) (index : GroupIndex) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], p, a, sigma => params.deficient a p sigma
  | q::rest, p, a, sigma =>
    if 2*a ≤ sigma then params.rich a p
    else if params.stop a p sigma then params.deficient a p sigma
    else if params.smoothLimit < a*p then (index.get p).bound rows params lines limit a sigma
    else eagerPowerBound (fun d ↦ params.rich d p)
      (fun e ↦ withNat (a*p^e) fun factor ↦ withNat (sigma*geometric p (e+1)) fun sig ↦
        plannedCoverClasses rows params lines limit index rest q factor sig)
      (params.remainder a p sigma) a p sigma params.smoothLimit params.exponentFuel 0


end


section

private theorem groupTail_le_envelopePlan (rows : ℕ → MomentRow) (params : ClassBounds)
    (lines : List WheelLine) (hlines : wheelEnvelopeAtTrillion.lines.reverse = lines)
    (limit width : ℕ) (ps : List ℕ) (a sigma : ℕ) :
    groupTailBound rows params lines limit width ps a sigma ≤
      (makeGroupPlan width ps).bound rows params lines limit a sigma := by
  let groups := primeGroups width ps.length ps.dropLast
  let base (g : GroupSummary) := bestGroupRate lines a (saturatedProbability rows limit a g.first sigma)
    g.first g.harmonic g.members
  let improved (g : GroupSummary) := envelopeGroupRate lines a (saturatedProbability rows limit a g.first sigma)
    g.first g.harmonic g.members
  have hsum (xs : List GroupSummary) : (xs.map base).sum ≤ (xs.map improved).sum := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons hd tl ih =>
      exact Nat.add_le_add (bestGroupRate_le_envelope lines hlines) ih
  have hb := hsum (groups.map summarizeGroup)
  simp only [groupTailBound, GroupPlan.bound, eagerScoreSum_eq, makeGroupPlan, List.map_map]
  simp only [List.map_map] at hb
  exact (Nat.add_le_add_right hb _).trans_eq (Nat.add_comm _ _)

private theorem eagerPowerBound_mono (rich lower upper remainder : ℕ → ℕ)
    (hc : ∀ i, lower i ≤ upper i) (a p sigma smoothLimit fuel e : ℕ) :
    eagerPowerBound rich lower remainder a p sigma smoothLimit fuel e ≤
      eagerPowerBound rich upper remainder a p sigma smoothLimit fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [eagerPowerBound, eagerPowerBound]
    simp only [withNat_spec]
    split
    · rfl
    split
    · exact Nat.add_le_add_right (hc _) _
    · exact Nat.add_le_add (hc _) (ih _)

private theorem groupedCoverClasses_le_envelope (rows : ℕ → MomentRow) (params : ClassBounds)
    (lines : List WheelLine) (hlines : wheelEnvelopeAtTrillion.lines.reverse = lines)
    (limit width : ℕ) (index : GroupIndex) (schedule : List ℕ)
    (hcheck : checkGroupIndex index width schedule = true) (rest : List ℕ) (p a sigma : ℕ)
    (hs : p::rest <:+ schedule) :
    groupedCoverClasses rows params lines limit width rest p a sigma ≤
      plannedCoverClasses rows params lines limit index rest p a sigma := by
  induction rest generalizing p a sigma with
  | nil => rfl
  | cons q rest ih =>
    rw [plannedCoverClasses, groupedCoverClasses]
    split
    · rfl
    split
    · rfl
    split
    · rw [checkGroupIndex_valid index width schedule hcheck hs]
      exact groupTail_le_envelopePlan rows params lines hlines limit width (p::q::rest) a sigma
    · have ht : q::rest <:+ schedule := (List.suffix_cons _ _).trans hs
      simp only [withNat_spec]
      exact eagerPowerBound_mono _ _ _ _ (fun e ↦ ih q (a*p^e) (sigma*geometric p (e+1)) ht) _ _ _ _ _ _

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


private theorem PrimeChain.takeWhile_le {p : ℕ} {rest : List ℕ} (h : PrimeChain p rest) (bound : ℕ) :
    PrimeChain p (rest.takeWhile (fun q ↦ decide (q ≤ bound))) := by
  induction h with
  | endAt p => exact .endAt p
  | @next p q rest hp hpq hgap tail ih =>
    by_cases hq : q ≤ bound
    · rw [List.takeWhile_cons_of_pos (p := fun s : ℕ ↦ decide (s ≤ bound)) (a := q) (decide_eq_true hq)]
      exact .next hp hpq hgap ih
    · rw [List.takeWhile_cons_of_neg (p := fun s : ℕ ↦ decide (s ≤ bound)) (a := q) (by simp [hq])]
      exact .endAt p


private def valuationPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
  821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
  911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
  1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201,
  1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
  1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607,
  1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709,
  1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
  1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
  1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039,
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
  2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
  2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609,
  2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
  2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797,
  2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909,
  2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037,
  3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203
  ]

private def valuationGroups : GroupIndex :=
  .fork 1433
    (.fork 619
      (.fork 269
        (.fork 109
          (.fork 47
            (.fork 19
              (.fork 7
                (.fork 3
                  (.fork 2
                    (.leaf ⟨3203, [⟨2,833333333333333334,2⟩, ⟨5,342857142857142858,2⟩, ⟨11,167832167832167834,2⟩, ⟨17,154933369228698346,3⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨3,333333333333333334,1⟩, ⟨5,342857142857142858,2⟩, ⟨11,167832167832167834,2⟩, ⟨17,154933369228698346,3⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))
                  (.fork 5
                    (.leaf ⟨3203, [⟨5,342857142857142858,2⟩, ⟨11,167832167832167834,2⟩, ⟨17,154933369228698346,3⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨7,142857142857142858,1⟩, ⟨11,167832167832167834,2⟩, ⟨17,154933369228698346,3⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)))
                (.fork 13
                  (.fork 11
                    (.leaf ⟨3203, [⟨11,167832167832167834,2⟩, ⟨17,154933369228698346,3⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨13,188378185282210052,3⟩, ⟨23,110219084006383907,3⟩, ⟨37,114817605155937165,5⟩, ⟨59,100757526098077489,7⟩, ⟨89,84032228745326614,9⟩, ⟨137,83729878541068879,14⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))
                  (.fork 17
                    (.leaf ⟨3203, [⟨17,154933369228698346,3⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨19,96109839816933640,2⟩, ⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))))
              (.fork 37
                (.fork 29
                  (.fork 23
                    (.leaf ⟨3203, [⟨23,110219084006383907,3⟩, ⟨37,114817605155937165,5⟩, ⟨59,100757526098077489,7⟩, ⟨89,84032228745326614,9⟩, ⟨137,83729878541068879,14⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)
                    (.leaf ⟨3203, [⟨29,141413908019773115,5⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))
                  (.fork 31
                    (.leaf ⟨3203, [⟨31,106931149399083459,4⟩, ⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨37,114817605155937165,5⟩, ⟨59,100757526098077489,7⟩, ⟨89,84032228745326614,9⟩, ⟨137,83729878541068879,14⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)))
                (.fork 43
                  (.fork 41
                    (.leaf ⟨3203, [⟨41,121133173294233839,6⟩, ⟨67,88960164339449027,7⟩, ⟨101,90314435968205168,11⟩, ⟨157,78190023401370311,15⟩, ⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨43,96742929391794814,5⟩, ⟨67,88960164339449027,7⟩, ⟨101,90314435968205168,11⟩, ⟨157,78190023401370311,15⟩, ⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))
                  (.leaf ⟨3203, [⟨47,88412488572634800,5⟩, ⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))))
            (.fork 79
              (.fork 67
                (.fork 59
                  (.fork 53
                    (.leaf ⟨3203, [⟨53,107577257855295038,7⟩, ⟨83,80572817982119913,8⟩, ⟨127,78719265070739612,12⟩, ⟨191,80926581292146187,19⟩, ⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)
                    (.leaf ⟨3203, [⟨59,100757526098077489,7⟩, ⟨89,84032228745326614,9⟩, ⟨137,83729878541068879,14⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))
                  (.fork 61
                    (.leaf ⟨3203, [⟨61,95044328611884383,7⟩, ⟨97,87289788366456086,10⟩, ⟨149,78460005289386054,14⟩, ⟨227,73408424617109944,20⟩, ⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)
                    (.leaf ⟨3203, [⟨67,88960164339449027,7⟩, ⟨101,90314435968205168,11⟩, ⟨157,78190023401370311,15⟩, ⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)))
                (.fork 73
                  (.fork 71
                    (.leaf ⟨3203, [⟨71,93644519168208239,8⟩, ⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨73,98080118445083587,9⟩, ⟨113,70677021714830268,10⟩, ⟨173,75906195712977317,16⟩, ⟨263,68727381975911545,22⟩, ⟨397,64115974509461218,31⟩, ⟨599,62989583948395832,46⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩))
                  (.leaf ⟨3203, [⟨79,93231045830221179,9⟩, ⟨127,78719265070739612,12⟩, ⟨191,80926581292146187,19⟩, ⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)))
              (.fork 101
                (.fork 89
                  (.fork 83
                    (.leaf ⟨3203, [⟨83,80572817982119913,8⟩, ⟨127,78719265070739612,12⟩, ⟨191,80926581292146187,19⟩, ⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)
                    (.leaf ⟨3203, [⟨89,84032228745326614,9⟩, ⟨137,83729878541068879,14⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))
                  (.fork 97
                    (.leaf ⟨3203, [⟨97,87289788366456086,10⟩, ⟨149,78460005289386054,14⟩, ⟨227,73408424617109944,20⟩, ⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)
                    (.leaf ⟨3203, [⟨101,90314435968205168,11⟩, ⟨157,78190023401370311,15⟩, ⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)))
                (.fork 107
                  (.fork 103
                    (.leaf ⟨3203, [⟨103,80413445869195267,10⟩, ⟨157,78190023401370311,15⟩, ⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨107,77074134756709954,10⟩, ⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))
                  (.leaf ⟨3203, [⟨109,73863309689339964,10⟩, ⟨167,74019105336395617,15⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)))))
          (.fork 191
            (.fork 151
              (.fork 137
                (.fork 127
                  (.fork 113
                    (.leaf ⟨3203, [⟨113,70677021714830268,10⟩, ⟨173,75906195712977317,16⟩, ⟨263,68727381975911545,22⟩, ⟨397,64115974509461218,31⟩, ⟨599,62989583948395832,46⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)
                    (.leaf ⟨3203, [⟨127,78719265070739612,12⟩, ⟨191,80926581292146187,19⟩, ⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩))
                  (.fork 131
                    (.leaf ⟨3203, [⟨131,81262198567208021,13⟩, ⟨197,73922601330922732,18⟩, ⟨307,69202053448967369,26⟩, ⟨461,64846164985715518,37⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)
                    (.leaf ⟨3203, [⟨137,83729878541068879,14⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)))
                (.fork 149
                  (.fork 139
                    (.leaf ⟨3203, [⟨139,76430608468076178,13⟩, ⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)
                    (.leaf ⟨3203, [⟨149,78460005289386054,14⟩, ⟨227,73408424617109944,20⟩, ⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩))
                  (.leaf ⟨3203, [⟨151,71748595893412899,13⟩, ⟨227,73408424617109944,20⟩, ⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)))
              (.fork 173
                (.fork 163
                  (.fork 157
                    (.leaf ⟨3203, [⟨157,78190023401370311,15⟩, ⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨163,80154074661548992,16⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))
                  (.fork 167
                    (.leaf ⟨3203, [⟨167,74019105336395617,15⟩, ⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨173,75906195712977317,16⟩, ⟨263,68727381975911545,22⟩, ⟨397,64115974509461218,31⟩, ⟨599,62989583948395832,46⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)))
                (.fork 181
                  (.fork 179
                    (.leaf ⟨3203, [⟨179,73928130260989361,16⟩, ⟨269,69937757880782596,23⟩, ⟨409,65715427656687256,33⟩, ⟨617,59665843482554327,45⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨181,75749047101546523,17⟩, ⟨277,64975236636515609,22⟩, ⟨419,66506694309874758,34⟩, ⟨631,59635950434341950,46⟩, ⟨947,54810037560375079,63⟩, ⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩))
                  (.leaf ⟨3203, [⟨191,80926581292146187,19⟩, ⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩))))
            (.fork 229
              (.fork 211
                (.fork 197
                  (.fork 193
                    (.leaf ⟨3203, [⟨193,75690979197905349,18⟩, ⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)
                    (.leaf ⟨3203, [⟨197,73922601330922732,18⟩, ⟨307,69202053448967369,26⟩, ⟨461,64846164985715518,37⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩))
                  (.fork 199
                    (.leaf ⟨3203, [⟨199,68846459198943036,17⟩, ⟨307,69202053448967369,26⟩, ⟨461,64846164985715518,37⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)
                    (.leaf ⟨3203, [⟨211,73488984823545372,19⟩, ⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)))
                (.fork 227
                  (.fork 223
                    (.leaf ⟨3203, [⟨223,74925370499400267,20⟩, ⟨337,69998842488382707,29⟩, ⟨509,61839263492373822,39⟩, ⟨769,58985135248279186,56⟩, ⟨1163,55841532379908020,80⟩, ⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩)
                    (.leaf ⟨3203, [⟨227,73408424617109944,20⟩, ⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩))
                  (.leaf ⟨3203, [⟨229,69003138273497609,19⟩, ⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)))
              (.fork 251
                (.fork 239
                  (.fork 233
                    (.leaf ⟨3203, [⟨233,70383499939720815,20⟩, ⟨353,67080377772526292,29⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨239,68924515635960283,20⟩, ⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))
                  (.fork 241
                    (.leaf ⟨3203, [⟨241,67525930537884503,20⟩, ⟨367,65138583662779616,29⟩, ⟨557,64803712868231955,44⟩, ⟨839,57320735673462027,59⟩, ⟨1259,54972210832396058,85⟩, ⟨1889,52254894755681868,122⟩, ⟨2837,13637052414434710,41⟩]⟩)
                    (.leaf ⟨3203, [⟨251,68782313732303567,21⟩, ⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)))
                (.fork 263
                  (.fork 257
                    (.leaf ⟨3203, [⟨257,70047738472165534,22⟩, ⟨389,63296750443278541,30⟩, ⟨587,62984529775033062,45⟩, ⟨881,59602914394873892,65⟩, ⟨1327,51374599309977036,84⟩, ⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨263,68727381975911545,22⟩, ⟨397,64115974509461218,31⟩, ⟨599,62989583948395832,46⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩))
                  (.leaf ⟨3203, [⟨269,69937757880782596,23⟩, ⟨409,65715427656687256,33⟩, ⟨617,59665843482554327,45⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩))))))
        (.fork 443
          (.fork 359
            (.fork 313
              (.fork 283
                (.fork 277
                  (.fork 271
                    (.leaf ⟨3203, [⟨271,66220285761823488,22⟩, ⟨409,65715427656687256,33⟩, ⟨617,59665843482554327,45⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨277,64975236636515609,22⟩, ⟨419,66506694309874758,34⟩, ⟨631,59635950434341950,46⟩, ⟨947,54810037560375079,63⟩, ⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩))
                  (.fork 281
                    (.leaf ⟨3203, [⟨281,66127060090249262,23⟩, ⟨431,66444820962614535,35⟩, ⟨647,58075302340429498,46⟩, ⟨971,57235188708138632,68⟩, ⟨1459,53708668734992336,96⟩, ⟨2203,47217689295009466,125⟩]⟩)
                    (.leaf ⟨3203, [⟨283,62568341229039297,22⟩, ⟨431,66444820962614535,35⟩, ⟨647,58075302340429498,46⟩, ⟨971,57235188708138632,68⟩, ⟨1459,53708668734992336,96⟩, ⟨2203,47217689295009466,125⟩]⟩)))
                (.fork 307
                  (.fork 293
                    (.leaf ⟨3203, [⟨293,65942331089483970,24⟩, ⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)
                    (.leaf ⟨3203, [⟨307,69202053448967369,26⟩, ⟨461,64846164985715518,37⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩))
                  (.fork 311
                    (.leaf ⟨3203, [⟨311,70273749069525374,27⟩, ⟨467,60517140374929499,35⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)
                    (.leaf ⟨3203, [⟨313,69199642609050426,27⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))))
              (.fork 347
                (.fork 331
                  (.fork 317
                    (.leaf ⟨3203, [⟨317,66004754430136687,26⟩, ⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)
                    (.leaf ⟨3203, [⟨331,69027910938027878,28⟩, ⟨499,61864720746420345,38⟩, ⟨751,60329905568974162,56⟩, ⟨1129,54387533013116871,76⟩, ⟨1697,51743876321518236,108⟩, ⟨2549,28127301109061027,80⟩]⟩))
                  (.fork 337
                    (.leaf ⟨3203, [⟨337,69998842488382707,29⟩, ⟨509,61839263492373822,39⟩, ⟨769,58985135248279186,56⟩, ⟨1163,55841532379908020,80⟩, ⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩)
                    (.leaf ⟨3203, [⟨347,68996119980177289,29⟩, ⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)))
                (.fork 353
                  (.fork 349
                    (.leaf ⟨3203, [⟨349,69945707285420275,30⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨353,67080377772526292,29⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))
                  (.leaf ⟨3203, [⟨359,64247516582724592,28⟩, ⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))))
            (.fork 401
              (.fork 383
                (.fork 373
                  (.fork 367
                    (.leaf ⟨3203, [⟨367,65138583662779616,29⟩, ⟨557,64803712868231955,44⟩, ⟨839,57320735673462027,59⟩, ⟨1259,54972210832396058,85⟩, ⟨1889,52254894755681868,122⟩, ⟨2837,13637052414434710,41⟩]⟩)
                    (.leaf ⟨3203, [⟨373,64209120158897883,29⟩, ⟨563,64200275845016748,44⟩, ⟨853,58488067920844448,61⟩, ⟨1283,54715526025473353,86⟩, ⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩))
                  (.fork 379
                    (.leaf ⟨3203, [⟨379,63304353945725439,29⟩, ⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨383,64174614247686866,30⟩, ⟨577,63577381172877849,45⟩, ⟨877,59228012865332702,64⟩, ⟨1319,51881174721540974,84⟩, ⟨1979,53105368802540620,129⟩, ⟨2969,8116355181786529,25⟩]⟩)))
                (.fork 397
                  (.fork 389
                    (.leaf ⟨3203, [⟨389,63296750443278541,30⟩, ⟨587,62984529775033062,45⟩, ⟨881,59602914394873892,65⟩, ⟨1327,51374599309977036,84⟩, ⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨397,64115974509461218,31⟩, ⟨599,62989583948395832,46⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩))
                  (.leaf ⟨3203, [⟨401,64930425414422101,32⟩, ⟨607,60758777188192072,45⟩, ⟨911,56593739595605573,63⟩, ⟨1367,54357955356402893,91⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)))
              (.fork 431
                (.fork 419
                  (.fork 409
                    (.leaf ⟨3203, [⟨409,65715427656687256,33⟩, ⟨617,59665843482554327,45⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨419,66506694309874758,34⟩, ⟨631,59635950434341950,46⟩, ⟨947,54810037560375079,63⟩, ⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩))
                  (.fork 421
                    (.leaf ⟨3203, [⟨421,65704845518888748,34⟩, ⟨641,60156448532877366,47⟩, ⟨967,56891903749884388,67⟩, ⟨1451,54627153743742690,97⟩, ⟨2179,47676615407905290,126⟩]⟩)
                    (.leaf ⟨3203, [⟨431,66444820962614535,35⟩, ⟨647,58075302340429498,46⟩, ⟨971,57235188708138632,68⟩, ⟨1459,53708668734992336,96⟩, ⟨2203,47217689295009466,125⟩]⟩)))
                (.fork 439
                  (.fork 433
                    (.leaf ⟨3203, [⟨433,65670230401861174,35⟩, ⟨653,58583114857167273,47⟩, ⟨983,56546991750163451,68⟩, ⟨1481,54152611265429939,98⟩, ⟨2237,45408536151713442,121⟩]⟩)
                    (.leaf ⟨3203, [⟨439,64892155147837287,35⟩, ⟨659,58069015286985672,47⟩, ⟨991,56879226031963812,69⟩, ⟨1487,52803082985664165,96⟩, ⟨2237,45408536151713442,121⟩]⟩))
                  (.leaf ⟨3203, [⟨443,65644560806756592,36⟩, ⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)))))
          (.fork 541
            (.fork 487
              (.fork 463
                (.fork 457
                  (.fork 449
                    (.leaf ⟨3203, [⟨449,64873108564681586,36⟩, ⟨677,57543159070406804,48⟩, ⟨1019,56888290747840417,71⟩, ⟨1531,53220963848910722,100⟩, ⟨2297,40991252701191500,111⟩]⟩)
                    (.leaf ⟨3203, [⟨457,65587170790260986,37⟩, ⟨691,58500697866782963,50⟩, ⟨1039,55580267033151609,71⟩, ⟨1559,52359999196420271,100⟩, ⟨2339,39261468554210300,107⟩]⟩))
                  (.fork 461
                    (.leaf ⟨3203, [⟨461,64846164985715518,37⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)
                    (.leaf ⟨3203, [⟨463,62676967588752394,36⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)))
                (.fork 479
                  (.fork 467
                    (.leaf ⟨3203, [⟨467,60517140374929499,35⟩, ⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)
                    (.leaf ⟨3203, [⟨479,61212783510883983,36⟩, ⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))
                  (.leaf ⟨3203, [⟨487,61891437241226720,37⟩, ⟨733,60799178375591811,55⟩, ⟨1103,54987059815114917,75⟩, ⟨1657,52760026687554584,108⟩, ⟨2503,30105682607752093,85⟩]⟩)))
              (.fork 509
                (.fork 499
                  (.fork 491
                    (.leaf ⟨3203, [⟨491,61202305631095926,37⟩, ⟨739,60341540209063466,55⟩, ⟨1109,55285264713578018,76⟩, ⟨1667,51555203475401546,106⟩, ⟨2503,30105682607752093,85⟩]⟩)
                    (.leaf ⟨3203, [⟨499,61864720746420345,38⟩, ⟨751,60329905568974162,56⟩, ⟨1129,54387533013116871,76⟩, ⟨1697,51743876321518236,108⟩, ⟨2549,28127301109061027,80⟩]⟩))
                  (.fork 503
                    (.leaf ⟨3203, [⟨503,61192270653157921,38⟩, ⟨757,59884087238764309,56⟩, ⟨1151,56426228215435861,80⟩, ⟨1733,51154190915442910,109⟩, ⟨2609,25792551720257575,74⟩]⟩)
                    (.leaf ⟨3203, [⟨509,61839263492373822,39⟩, ⟨769,58985135248279186,56⟩, ⟨1163,55841532379908020,80⟩, ⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩)))
                (.fork 523
                  (.fork 521
                    (.leaf ⟨3203, [⟨521,62468678127971317,40⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)
                    (.leaf ⟨3203, [⟨523,60549292331426211,39⟩, ⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩))
                  (.leaf ⟨3203, [⟨541,63631739182939236,42⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))))
            (.fork 587
              (.fork 569
                (.fork 557
                  (.fork 547
                    (.leaf ⟨3203, [⟨547,61783310347449402,41⟩, ⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨557,64803712868231955,44⟩, ⟨839,57320735673462027,59⟩, ⟨1259,54972210832396058,85⟩, ⟨1889,52254894755681868,122⟩, ⟨2837,13637052414434710,41⟩]⟩))
                  (.fork 563
                    (.leaf ⟨3203, [⟨563,64200275845016748,44⟩, ⟨853,58488067920844448,61⟩, ⟨1283,54715526025473353,86⟩, ⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩)
                    (.leaf ⟨3203, [⟨569,63596409853291794,44⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)))
                (.fork 577
                  (.fork 571
                    (.leaf ⟨3203, [⟨571,61838940609003569,43⟩, ⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨577,63577381172877849,45⟩, ⟨877,59228012865332702,64⟩, ⟨1319,51881174721540974,84⟩, ⟨1979,53105368802540620,129⟩, ⟨2969,8116355181786529,25⟩]⟩))
                  (.leaf ⟨3203, [⟨587,62984529775033062,45⟩, ⟨881,59602914394873892,65⟩, ⟨1327,51374599309977036,84⟩, ⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩)))
              (.fork 607
                (.fork 599
                  (.fork 593
                    (.leaf ⟨3203, [⟨593,64675924589205276,47⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)
                    (.leaf ⟨3203, [⟨599,62989583948395832,46⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩))
                  (.fork 601
                    (.leaf ⟨3203, [⟨601,61320134866592826,45⟩, ⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)
                    (.leaf ⟨3203, [⟨607,60758777188192072,45⟩, ⟨911,56593739595605573,63⟩, ⟨1367,54357955356402893,91⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)))
                (.fork 617
                  (.fork 613
                    (.leaf ⟨3203, [⟨613,61297164852864279,46⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨617,59665843482554327,45⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩))
                  (.leaf ⟨3203, [⟨619,58045097939604570,44⟩, ⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)))))))
      (.fork 1019
        (.fork 823
          (.fork 727
            (.fork 673
              (.fork 647
                (.fork 641
                  (.fork 631
                    (.leaf ⟨3203, [⟨631,59635950434341950,46⟩, ⟨947,54810037560375079,63⟩, ⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩)
                    (.leaf ⟨3203, [⟨641,60156448532877366,47⟩, ⟨967,56891903749884388,67⟩, ⟨1451,54627153743742690,97⟩, ⟨2179,47676615407905290,126⟩]⟩))
                  (.fork 643
                    (.leaf ⟨3203, [⟨643,58596386130381266,46⟩, ⟨967,56891903749884388,67⟩, ⟨1451,54627153743742690,97⟩, ⟨2179,47676615407905290,126⟩]⟩)
                    (.leaf ⟨3203, [⟨647,58075302340429498,46⟩, ⟨971,57235188708138632,68⟩, ⟨1459,53708668734992336,96⟩, ⟨2203,47217689295009466,125⟩]⟩)))
                (.fork 659
                  (.fork 653
                    (.leaf ⟨3203, [⟨653,58583114857167273,47⟩, ⟨983,56546991750163451,68⟩, ⟨1481,54152611265429939,98⟩, ⟨2237,45408536151713442,121⟩]⟩)
                    (.leaf ⟨3203, [⟨659,58069015286985672,47⟩, ⟨991,56879226031963812,69⟩, ⟨1487,52803082985664165,96⟩, ⟨2237,45408536151713442,121⟩]⟩))
                  (.fork 661
                    (.leaf ⟨3203, [⟨661,57560646339753450,47⟩, ⟨997,57884023289261365,71⟩, ⟨1499,52128690696021828,96⟩, ⟨2251,44069049448437640,118⟩]⟩)
                    (.leaf ⟨3203, [⟨673,58041876340252451,48⟩, ⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩))))
              (.fork 701
                (.fork 683
                  (.fork 677
                    (.leaf ⟨3203, [⟨677,57543159070406804,48⟩, ⟨1019,56888290747840417,71⟩, ⟨1531,53220963848910722,100⟩, ⟨2297,40991252701191500,111⟩]⟩)
                    (.leaf ⟨3203, [⟨683,58026840394332690,49⟩, ⟨1031,56228760553596569,71⟩, ⟨1549,53220859329954968,101⟩, ⟨2333,39690101216019130,108⟩]⟩))
                  (.fork 691
                    (.leaf ⟨3203, [⟨691,58500697866782963,50⟩, ⟨1039,55580267033151609,71⟩, ⟨1559,52359999196420271,100⟩, ⟨2339,39261468554210300,107⟩]⟩)
                    (.leaf ⟨3203, [⟨701,59920747403930741,52⟩, ⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)))
                (.fork 719
                  (.fork 709
                    (.leaf ⟨3203, [⟨709,60377454721538382,53⟩, ⟨1069,55261742658700394,73⟩, ⟨1607,52993854164568969,105⟩, ⟨2411,34195669579325237,95⟩]⟩)
                    (.leaf ⟨3203, [⟨719,59902471181037459,53⟩, ⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))
                  (.leaf ⟨3203, [⟨727,59431613798364755,53⟩, ⟨1091,57119266661598564,77⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩))))
            (.fork 769
              (.fork 751
                (.fork 739
                  (.fork 733
                    (.leaf ⟨3203, [⟨733,60799178375591811,55⟩, ⟨1103,54987059815114917,75⟩, ⟨1657,52760026687554584,108⟩, ⟨2503,30105682607752093,85⟩]⟩)
                    (.leaf ⟨3203, [⟨739,60341540209063466,55⟩, ⟨1109,55285264713578018,76⟩, ⟨1667,51555203475401546,106⟩, ⟨2503,30105682607752093,85⟩]⟩))
                  (.fork 743
                    (.leaf ⟨3203, [⟨743,59890073491311917,55⟩, ⟨1117,55582592656744269,77⟩, ⟨1693,51941307440704151,108⟩, ⟨2543,28520537444098385,81⟩]⟩)
                    (.leaf ⟨3203, [⟨751,60329905568974162,56⟩, ⟨1129,54387533013116871,76⟩, ⟨1697,51743876321518236,108⟩, ⟨2549,28127301109061027,80⟩]⟩)))
                (.fork 761
                  (.fork 757
                    (.leaf ⟨3203, [⟨757,59884087238764309,56⟩, ⟨1151,56426228215435861,80⟩, ⟨1733,51154190915442910,109⟩, ⟨2609,25792551720257575,74⟩]⟩)
                    (.leaf ⟨3203, [⟨761,58563083275752419,55⟩, ⟨1151,56426228215435861,80⟩, ⟨1733,51154190915442910,109⟩, ⟨2609,25792551720257575,74⟩]⟩))
                  (.leaf ⟨3203, [⟨769,58985135248279186,56⟩, ⟨1163,55841532379908020,80⟩, ⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩)))
              (.fork 809
                (.fork 787
                  (.fork 773
                    (.leaf ⟨3203, [⟨773,57684745131244075,55⟩, ⟨1163,55841532379908020,80⟩, ⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩)
                    (.leaf ⟨3203, [⟨787,58104900263288182,56⟩, ⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩))
                  (.fork 797
                    (.leaf ⟨3203, [⟨797,59361675234057139,58⟩, ⟨1201,56109072884314574,83⟩, ⟨1811,52239902385635437,117⟩, ⟨2719,19046643967768329,56⟩]⟩)
                    (.leaf ⟨3203, [⟨809,59764011865203253,59⟩, ⟨1217,55552758576449981,83⟩, ⟨1831,52604388375740867,119⟩, ⟨2749,17581430510090286,52⟩]⟩)))
                (.fork 821
                  (.fork 811
                    (.leaf ⟨3203, [⟨811,58527917922063574,58⟩, ⟨1217,55552758576449981,83⟩, ⟨1831,52604388375740867,119⟩, ⟨2749,17581430510090286,52⟩]⟩)
                    (.leaf ⟨3203, [⟨821,60560243809385680,61⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))
                  (.leaf ⟨3203, [⟨823,59342217012796155,60⟩, ⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)))))
          (.fork 919
            (.fork 863
              (.fork 853
                (.fork 829
                  (.fork 827
                    (.leaf ⟨3203, [⟨827,58935557621469001,60⟩, ⟨1249,54707888316545621,84⟩, ⟨1877,52612139358207526,122⟩, ⟨2819,14344770840169417,43⟩]⟩)
                    (.leaf ⟨3203, [⟨829,57726367778663680,59⟩, ⟨1249,54707888316545621,84⟩, ⟨1877,52612139358207526,122⟩, ⟨2819,14344770840169417,43⟩]⟩))
                  (.fork 839
                    (.leaf ⟨3203, [⟨839,57320735673462027,59⟩, ⟨1259,54972210832396058,85⟩, ⟨1889,52254894755681868,122⟩, ⟨2837,13637052414434710,41⟩]⟩)
                    (.leaf ⟨3203, [⟨853,58488067920844448,61⟩, ⟨1283,54715526025473353,86⟩, ⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩)))
                (.fork 859
                  (.fork 857
                    (.leaf ⟨3203, [⟨857,58095158205100922,61⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨859,56928297061577001,60⟩, ⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩))
                  (.leaf ⟨3203, [⟨863,57314541236244228,61⟩, ⟨1297,53420911234802279,85⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)))
              (.fork 887
                (.fork 881
                  (.fork 877
                    (.leaf ⟨3203, [⟨877,59228012865332702,64⟩, ⟨1319,51881174721540974,84⟩, ⟨1979,53105368802540620,129⟩, ⟨2969,8116355181786529,25⟩]⟩)
                    (.leaf ⟨3203, [⟨881,59602914394873892,65⟩, ⟨1327,51374599309977036,84⟩, ⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩))
                  (.fork 883
                    (.leaf ⟨3203, [⟨883,58467840615078205,64⟩, ⟨1327,51374599309977036,84⟩, ⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨887,58088917286458655,64⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)))
                (.fork 911
                  (.fork 907
                    (.leaf ⟨3203, [⟨907,56961521570562375,63⟩, ⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)
                    (.leaf ⟨3203, [⟨911,56593739595605573,63⟩, ⟨1367,54357955356402893,91⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩))
                  (.leaf ⟨3203, [⟨919,56955905769609160,64⟩, ⟨1381,54353242654185767,92⟩, ⟨2081,52078542002428471,133⟩, ⟨3137,2207767289591436,7⟩]⟩))))
            (.fork 971
              (.fork 947
                (.fork 937
                  (.fork 929
                    (.leaf ⟨3203, [⟨929,56591879449403100,64⟩, ⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨937,56230249467661567,64⟩, ⟨1409,56256190301276240,97⟩, ⟨2129,50944452400248091,133⟩]⟩))
                  (.fork 941
                    (.leaf ⟨3203, [⟨941,55872736816485600,64⟩, ⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩)
                    (.leaf ⟨3203, [⟨947,54810037560375079,63⟩, ⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩)))
                (.fork 967
                  (.fork 953
                    (.leaf ⟨3203, [⟨953,55857372950893476,65⟩, ⟨1433,55783785574700033,98⟩, ⟨2153,48603832319275691,128⟩]⟩)
                    (.leaf ⟨3203, [⟨967,56891903749884388,67⟩, ⟨1451,54627153743742690,97⟩, ⟨2179,47676615407905290,126⟩]⟩))
                  (.leaf ⟨3203, [⟨971,57235188708138632,68⟩, ⟨1459,53708668734992336,96⟩, ⟨2203,47217689295009466,125⟩]⟩)))
              (.fork 997
                (.fork 983
                  (.fork 977
                    (.leaf ⟨3203, [⟨977,56890723550295238,68⟩, ⟨1471,53477194239343839,96⟩, ⟨2207,46763762831096619,124⟩]⟩)
                    (.leaf ⟨3203, [⟨983,56546991750163451,68⟩, ⟨1481,54152611265429939,98⟩, ⟨2237,45408536151713442,121⟩]⟩))
                  (.fork 991
                    (.leaf ⟨3203, [⟨991,56879226031963812,69⟩, ⟨1487,52803082985664165,96⟩, ⟨2237,45408536151713442,121⟩]⟩)
                    (.leaf ⟨3203, [⟨997,57884023289261365,71⟩, ⟨1499,52128690696021828,96⟩, ⟨2251,44069049448437640,118⟩]⟩)))
                (.fork 1013
                  (.fork 1009
                    (.leaf ⟨3203, [⟨1009,58209939038415239,72⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩)
                    (.leaf ⟨3203, [⟨1013,57218858760912761,71⟩, ⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩))
                  (.leaf ⟨3203, [⟨1019,56888290747840417,71⟩, ⟨1531,53220963848910722,100⟩, ⟨2297,40991252701191500,111⟩]⟩))))))
        (.fork 1217
          (.fork 1103
            (.fork 1061
              (.fork 1039
                (.fork 1031
                  (.fork 1021
                    (.leaf ⟨3203, [⟨1021,56560104343090432,71⟩, ⟨1543,53868947469942007,102⟩, ⟨2333,39690101216019130,108⟩]⟩)
                    (.leaf ⟨3203, [⟨1031,56228760553596569,71⟩, ⟨1549,53220859329954968,101⟩, ⟨2333,39690101216019130,108⟩]⟩))
                  (.fork 1033
                    (.leaf ⟨3203, [⟨1033,55904406240967852,71⟩, ⟨1553,52575281537831017,100⟩, ⟨2333,39690101216019130,108⟩]⟩)
                    (.leaf ⟨3203, [⟨1039,55580267033151609,71⟩, ⟨1559,52359999196420271,100⟩, ⟨2339,39261468554210300,107⟩]⟩)))
                (.fork 1051
                  (.fork 1049
                    (.leaf ⟨3203, [⟨1049,56533939274621581,73⟩, ⟨1579,52574258951607488,102⟩, ⟨2371,37131072649949646,102⟩]⟩)
                    (.leaf ⟨3203, [⟨1051,55580650428101085,72⟩, ⟨1579,52574258951607488,102⟩, ⟨2371,37131072649949646,102⟩]⟩))
                  (.leaf ⟨3203, [⟨1061,55894199804464468,73⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)))
              (.fork 1091
                (.fork 1069
                  (.fork 1063
                    (.leaf ⟨3203, [⟨1063,54951692735661451,72⟩, ⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩)
                    (.leaf ⟨3203, [⟨1069,55261742658700394,73⟩, ⟨1607,52993854164568969,105⟩, ⟨2411,34195669579325237,95⟩]⟩))
                  (.fork 1087
                    (.leaf ⟨3203, [⟨1087,58039229863070506,78⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)
                    (.leaf ⟨3203, [⟨1091,57119266661598564,77⟩, ⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)))
                (.fork 1097
                  (.fork 1093
                    (.leaf ⟨3203, [⟨1093,56813549926630896,77⟩, ⟨1657,52760026687554584,108⟩, ⟨2503,30105682607752093,85⟩]⟩)
                    (.leaf ⟨3203, [⟨1097,55898636843373805,76⟩, ⟨1657,52760026687554584,108⟩, ⟨2503,30105682607752093,85⟩]⟩))
                  (.leaf ⟨3203, [⟨1103,54987059815114917,75⟩, ⟨1657,52760026687554584,108⟩, ⟨2503,30105682607752093,85⟩]⟩))))
            (.fork 1163
              (.fork 1129
                (.fork 1117
                  (.fork 1109
                    (.leaf ⟨3203, [⟨1109,55285264713578018,76⟩, ⟨1667,51555203475401546,106⟩, ⟨2503,30105682607752093,85⟩]⟩)
                    (.leaf ⟨3203, [⟨1117,55582592656744269,77⟩, ⟨1693,51941307440704151,108⟩, ⟨2543,28520537444098385,81⟩]⟩))
                  (.fork 1123
                    (.leaf ⟨3203, [⟨1123,54687337509027169,76⟩, ⟨1693,51941307440704151,108⟩, ⟨2543,28520537444098385,81⟩]⟩)
                    (.leaf ⟨3203, [⟨1129,54387533013116871,76⟩, ⟨1697,51743876321518236,108⟩, ⟨2549,28127301109061027,80⟩]⟩)))
                (.fork 1153
                  (.fork 1151
                    (.leaf ⟨3203, [⟨1151,56426228215435861,80⟩, ⟨1733,51154190915442910,109⟩, ⟨2609,25792551720257575,74⟩]⟩)
                    (.leaf ⟨3203, [⟨1153,55557418484766877,79⟩, ⟨1733,51154190915442910,109⟩, ⟨2609,25792551720257575,74⟩]⟩))
                  (.leaf ⟨3203, [⟨1163,55841532379908020,80⟩, ⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩)))
              (.fork 1193
                (.fork 1181
                  (.fork 1171
                    (.leaf ⟨3203, [⟨1171,56124547653516631,81⟩, ⟨1759,50386648050790296,109⟩, ⟨2647,24265817499663114,70⟩]⟩)
                    (.leaf ⟨3203, [⟨1181,55839081520820515,81⟩, ⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩))
                  (.fork 1187
                    (.leaf ⟨3203, [⟨1187,55555087671479252,81⟩, ⟨1783,51135536692859423,112⟩, ⟨2677,22385677823839771,65⟩]⟩)
                    (.leaf ⟨3203, [⟨1193,56392048766671075,83⟩, ⟨1801,51688273609564814,115⟩, ⟨2707,20153519828791756,59⟩]⟩)))
                (.fork 1213
                  (.fork 1201
                    (.leaf ⟨3203, [⟨1201,56109072884314574,83⟩, ⟨1811,52239902385635437,117⟩, ⟨2719,19046643967768329,56⟩]⟩)
                    (.leaf ⟨3203, [⟨1213,55828614532609686,83⟩, ⟨1823,52788104374022182,119⟩, ⟨2741,17946260863975730,53⟩]⟩))
                  (.leaf ⟨3203, [⟨1217,55552758576449981,83⟩, ⟨1831,52604388375740867,119⟩, ⟨2749,17581430510090286,52⟩]⟩)))))
          (.fork 1303
            (.fork 1277
              (.fork 1237
                (.fork 1229
                  (.fork 1223
                    (.leaf ⟨3203, [⟨1223,55277215534517625,83⟩, ⟨1847,53146649716282220,121⟩, ⟨2777,16493019524546202,49⟩]⟩)
                    (.leaf ⟨3203, [⟨1229,54459554046373716,82⟩, ⟨1847,53146649716282220,121⟩, ⟨2777,16493019524546202,49⟩]⟩))
                  (.fork 1231
                    (.leaf ⟨3203, [⟨1231,53645884396251665,81⟩, ⟨1847,53146649716282220,121⟩, ⟨2777,16493019524546202,49⟩]⟩)
                    (.leaf ⟨3203, [⟨1237,53374955227955831,81⟩, ⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩)))
                (.fork 1259
                  (.fork 1249
                    (.leaf ⟨3203, [⟨1249,54707888316545621,84⟩, ⟨1877,52612139358207526,122⟩, ⟨2819,14344770840169417,43⟩]⟩)
                    (.leaf ⟨3203, [⟨1259,54972210832396058,85⟩, ⟨1889,52254894755681868,122⟩, ⟨2837,13637052414434710,41⟩]⟩))
                  (.leaf ⟨3203, [⟨1277,56280472210549670,88⟩, ⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩)))
              (.fork 1291
                (.fork 1283
                  (.fork 1279
                    (.leaf ⟨3203, [⟨1279,55497386854245832,87⟩, ⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩)
                    (.leaf ⟨3203, [⟨1283,54715526025473353,86⟩, ⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩))
                  (.fork 1289
                    (.leaf ⟨3203, [⟨1289,54971299763369390,87⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨1291,54195504573299568,86⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)))
                (.fork 1301
                  (.fork 1297
                    (.leaf ⟨3203, [⟨1297,53420911234802279,85⟩, ⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨1301,53675542507041156,86⟩, ⟨1973,53274715393260188,129⟩, ⟨2963,8453850963089263,26⟩]⟩))
                  (.leaf ⟨3203, [⟨1303,52906902998970441,85⟩, ⟨1973,53274715393260188,129⟩, ⟨2963,8453850963089263,26⟩]⟩))))
            (.fork 1373
              (.fork 1327
                (.fork 1319
                  (.fork 1307
                    (.leaf ⟨3203, [⟨1307,52139443290605130,84⟩, ⟨1973,53274715393260188,129⟩, ⟨2963,8453850963089263,26⟩]⟩)
                    (.leaf ⟨3203, [⟨1319,51881174721540974,84⟩, ⟨1979,53105368802540620,129⟩, ⟨2969,8116355181786529,25⟩]⟩))
                  (.fork 1321
                    (.leaf ⟨3203, [⟨1321,51628330317772979,84⟩, ⟨1987,53273463842328273,130⟩, ⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨1327,51374599309977036,84⟩, ⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩)))
                (.fork 1367
                  (.fork 1361
                    (.leaf ⟨3203, [⟨1361,55092709213860645,92⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)
                    (.leaf ⟨3203, [⟨1367,54357955356402893,91⟩, ⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩))
                  (.leaf ⟨3203, [⟨1373,54113518521410941,91⟩, ⟨2063,52083925715993827,132⟩, ⟨3109,3170439828247374,10⟩]⟩)))
              (.fork 1423
                (.fork 1399
                  (.fork 1381
                    (.leaf ⟨3203, [⟨1381,54353242654185767,92⟩, ⟨2081,52078542002428471,133⟩, ⟨3137,2207767289591436,7⟩]⟩)
                    (.leaf ⟨3203, [⟨1399,55547599333475440,95⟩, ⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩))
                  (.fork 1409
                    (.leaf ⟨3203, [⟨1409,56256190301276240,97⟩, ⟨2129,50944452400248091,133⟩]⟩)
                    (.leaf ⟨3203, [⟨1423,56485434436439894,98⟩, ⟨2137,50005485057135537,131⟩]⟩)))
                (.fork 1429
                  (.fork 1427
                    (.leaf ⟨3203, [⟨1427,56250639466050697,98⟩, ⟨2141,49537539338838859,130⟩]⟩)
                    (.leaf ⟨3203, [⟨1429,56483575637681139,99⟩, ⟨2153,48603832319275691,128⟩]⟩))
                  (.leaf ⟨3203, [⟨1433,55783785574700033,98⟩, ⟨2153,48603832319275691,128⟩]⟩))))))))
    (.fork 2287
      (.fork 1861
        (.fork 1619
          (.fork 1531
            (.fork 1483
              (.fork 1453
                (.fork 1447
                  (.fork 1439
                    (.leaf ⟨3203, [⟨1439,55550417052418687,98⟩, ⟨2161,48139364135346290,127⟩]⟩)
                    (.leaf ⟨3203, [⟨1447,55318238747198116,98⟩, ⟨2179,47676615407905290,126⟩]⟩))
                  (.fork 1451
                    (.leaf ⟨3203, [⟨1451,54627153743742690,97⟩, ⟨2179,47676615407905290,126⟩]⟩)
                    (.leaf ⟨3203, [⟨1453,54396899980690891,97⟩, ⟨2203,47217689295009466,125⟩]⟩)))
                (.fork 1471
                  (.fork 1459
                    (.leaf ⟨3203, [⟨1459,53708668734992336,96⟩, ⟨2203,47217689295009466,125⟩]⟩)
                    (.leaf ⟨3203, [⟨1471,53477194239343839,96⟩, ⟨2207,46763762831096619,124⟩]⟩))
                  (.fork 1481
                    (.leaf ⟨3203, [⟨1481,54152611265429939,98⟩, ⟨2237,45408536151713442,121⟩]⟩)
                    (.leaf ⟨3203, [⟨1483,53477391819109884,97⟩, ⟨2237,45408536151713442,121⟩]⟩))))
              (.fork 1499
                (.fork 1489
                  (.fork 1487
                    (.leaf ⟨3203, [⟨1487,52803082985664165,96⟩, ⟨2237,45408536151713442,121⟩]⟩)
                    (.leaf ⟨3203, [⟨1489,52130588029376337,95⟩, ⟨2237,45408536151713442,121⟩]⟩))
                  (.fork 1493
                    (.leaf ⟨3203, [⟨1493,52352651584686690,96⟩, ⟨2243,44514880924139825,119⟩]⟩)
                    (.leaf ⟨3203, [⟨1499,52128690696021828,96⟩, ⟨2251,44069049448437640,118⟩]⟩)))
                (.fork 1523
                  (.fork 1511
                    (.leaf ⟨3203, [⟨1511,51905826289749499,96⟩, ⟨2267,43624802447104898,117⟩]⟩)
                    (.leaf ⟨3203, [⟨1523,53004198722738213,99⟩, ⟨2287,41864616645486137,113⟩]⟩))
                  (.leaf ⟨3203, [⟨1531,53220963848910722,100⟩, ⟨2297,40991252701191500,111⟩]⟩))))
            (.fork 1579
              (.fork 1559
                (.fork 1549
                  (.fork 1543
                    (.leaf ⟨3203, [⟨1543,53868947469942007,102⟩, ⟨2333,39690101216019130,108⟩]⟩)
                    (.leaf ⟨3203, [⟨1549,53220859329954968,101⟩, ⟨2333,39690101216019130,108⟩]⟩))
                  (.fork 1553
                    (.leaf ⟨3203, [⟨1553,52575281537831017,100⟩, ⟨2333,39690101216019130,108⟩]⟩)
                    (.leaf ⟨3203, [⟨1559,52359999196420271,100⟩, ⟨2339,39261468554210300,107⟩]⟩)))
                (.fork 1571
                  (.fork 1567
                    (.leaf ⟨3203, [⟨1567,52999339230240200,102⟩, ⟨2351,37980691701916990,104⟩]⟩)
                    (.leaf ⟨3203, [⟨1571,52786528051573001,102⟩, ⟨2357,37555340787412523,103⟩]⟩))
                  (.leaf ⟨3203, [⟨1579,52574258951607488,102⟩, ⟨2371,37131072649949646,102⟩]⟩)))
              (.fork 1607
                (.fork 1597
                  (.fork 1583
                    (.leaf ⟨3203, [⟨1583,52362709697892889,102⟩, ⟨2377,36709309680738342,101⟩]⟩)
                    (.leaf ⟨3203, [⟨1597,53827797509804445,106⟩, ⟨2399,34612509929471132,96⟩]⟩))
                  (.fork 1601
                    (.leaf ⟨3203, [⟨1601,53618463783557102,106⟩, ⟨2411,34195669579325237,95⟩]⟩)
                    (.leaf ⟨3203, [⟨1607,52993854164568969,105⟩, ⟨2411,34195669579325237,95⟩]⟩)))
                (.fork 1613
                  (.fork 1609
                    (.leaf ⟨3203, [⟨1609,52786342286191577,105⟩, ⟨2417,33780903921921670,94⟩]⟩)
                    (.leaf ⟨3203, [⟨1613,52578574282824090,105⟩, ⟨2423,33367167885512898,93⟩]⟩))
                  (.leaf ⟨3203, [⟨1619,52371322995243482,105⟩, ⟨2437,32954456370861639,92⟩]⟩)))))
          (.fork 1733
            (.fork 1669
              (.fork 1657
                (.fork 1627
                  (.fork 1621
                    (.leaf ⟨3203, [⟨1621,51753657769795674,104⟩, ⟨2437,32954456370861639,92⟩]⟩)
                    (.leaf ⟨3203, [⟨1627,51547095206273256,104⟩, ⟨2441,32544115788178011,91⟩]⟩))
                  (.fork 1637
                    (.leaf ⟨3203, [⟨1637,51750798894887028,105⟩, ⟨2459,31725783949594970,89⟩]⟩)
                    (.leaf ⟨3203, [⟨1657,52760026687554584,108⟩, ⟨2503,30105682607752093,85⟩]⟩)))
                (.fork 1667
                  (.fork 1663
                    (.leaf ⟨3203, [⟨1663,52156526385804433,107⟩, ⟨2503,30105682607752093,85⟩]⟩)
                    (.leaf ⟨3203, [⟨1667,51555203475401546,106⟩, ⟨2503,30105682607752093,85⟩]⟩))
                  (.leaf ⟨3203, [⟨1669,51354844026715974,106⟩, ⟨2521,29706162032442464,84⟩]⟩)))
              (.fork 1709
                (.fork 1697
                  (.fork 1693
                    (.leaf ⟨3203, [⟨1693,51941307440704151,108⟩, ⟨2543,28520537444098385,81⟩]⟩)
                    (.leaf ⟨3203, [⟨1697,51743876321518236,108⟩, ⟨2549,28127301109061027,80⟩]⟩))
                  (.fork 1699
                    (.leaf ⟨3203, [⟨1699,51154601130003798,107⟩, ⟨2549,28127301109061027,80⟩]⟩)
                    (.leaf ⟨3203, [⟨1709,51741416758314014,109⟩, ⟨2579,26951903962210493,77⟩]⟩)))
                (.fork 1723
                  (.fork 1721
                    (.leaf ⟨3203, [⟨1721,51544026439832676,109⟩, ⟨2591,26564156773377612,76⟩]⟩)
                    (.leaf ⟨3203, [⟨1723,50962968915137731,108⟩, ⟨2591,26564156773377612,76⟩]⟩))
                  (.leaf ⟨3203, [⟨1733,51154190915442910,109⟩, ⟨2609,25792551720257575,74⟩]⟩))))
            (.fork 1787
              (.fork 1759
                (.fork 1747
                  (.fork 1741
                    (.leaf ⟨3203, [⟨1741,50960445486762350,109⟩, ⟨2617,25409263103929479,73⟩]⟩)
                    (.leaf ⟨3203, [⟨1747,50768179875771429,109⟩, ⟨2621,25027146176149578,72⟩]⟩))
                  (.fork 1753
                    (.leaf ⟨3203, [⟨1753,50577303796060355,109⟩, ⟨2633,24645612410411310,71⟩]⟩)
                    (.leaf ⟨3203, [⟨1759,50386648050790296,109⟩, ⟨2647,24265817499663114,70⟩]⟩)))
                (.fork 1783
                  (.fork 1777
                    (.leaf ⟨3203, [⟨1777,51323891280694709,112⟩, ⟨2671,22760069437467626,66⟩]⟩)
                    (.leaf ⟨3203, [⟨1783,51135536692859423,112⟩, ⟨2677,22385677823839771,65⟩]⟩))
                  (.leaf ⟨3203, [⟨1787,50948236681189836,112⟩, ⟨2683,22012125339715751,64⟩]⟩)))
              (.fork 1823
                (.fork 1801
                  (.fork 1789
                    (.leaf ⟨3203, [⟨1789,50761356698809949,112⟩, ⟨2687,21639408232000506,63⟩]⟩)
                    (.leaf ⟨3203, [⟨1801,51688273609564814,115⟩, ⟨2707,20153519828791756,59⟩]⟩))
                  (.fork 1811
                    (.leaf ⟨3203, [⟨1811,52239902385635437,117⟩, ⟨2719,19046643967768329,56⟩]⟩)
                    (.leaf ⟨3203, [⟨1823,52788104374022182,119⟩, ⟨2741,17946260863975730,53⟩]⟩)))
                (.fork 1847
                  (.fork 1831
                    (.leaf ⟨3203, [⟨1831,52604388375740867,119⟩, ⟨2749,17581430510090286,52⟩]⟩)
                    (.leaf ⟨3203, [⟨1847,53146649716282220,121⟩, ⟨2777,16493019524546202,49⟩]⟩))
                  (.leaf ⟨3203, [⟨1861,53682177998228116,123⟩, ⟨2797,15416072726087041,46⟩]⟩))))))
        (.fork 2069
          (.fork 1973
            (.fork 1901
              (.fork 1877
                (.fork 1871
                  (.fork 1867
                    (.leaf ⟨3203, [⟨1867,53502358405692396,123⟩, ⟨2801,15058546805457795,45⟩]⟩)
                    (.leaf ⟨3203, [⟨1871,53680515731452118,124⟩, ⟨2819,14344770840169417,43⟩]⟩))
                  (.fork 1873
                    (.leaf ⟨3203, [⟨1873,53146042187892524,123⟩, ⟨2819,14344770840169417,43⟩]⟩)
                    (.leaf ⟨3203, [⟨1877,52612139358207526,122⟩, ⟨2819,14344770840169417,43⟩]⟩)))
                (.fork 1889
                  (.fork 1879
                    (.leaf ⟨3203, [⟨1879,52079374307594846,121⟩, ⟨2819,14344770840169417,43⟩]⟩)
                    (.leaf ⟨3203, [⟨1889,52254894755681868,122⟩, ⟨2837,13637052414434710,41⟩]⟩))
                  (.leaf ⟨3203, [⟨1901,52780494390297090,124⟩, ⟨2857,12582072155150350,38⟩]⟩)))
              (.fork 1933
                (.fork 1913
                  (.fork 1907
                    (.leaf ⟨3203, [⟨1907,52604472964291544,124⟩, ⟨2861,12232054654275306,37⟩]⟩)
                    (.leaf ⟨3203, [⟨1913,52429617252329122,124⟩, ⟨2879,11882526517260276,36⟩]⟩))
                  (.fork 1931
                    (.leaf ⟨3203, [⟨1931,52600601252134672,125⟩, ⟨2897,11188803364292154,34⟩]⟩)
                    (.leaf ⟨3203, [⟨1933,52427919535463897,125⟩, ⟨2903,10843618690491670,33⟩]⟩)))
                (.fork 1951
                  (.fork 1949
                    (.leaf ⟨3203, [⟨1949,52941638904063199,127⟩, ⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨1951,52428555271431079,126⟩, ⟨2927,9812568747655430,30⟩]⟩))
                  (.leaf ⟨3203, [⟨1973,53274715393260188,129⟩, ⟨2963,8453850963089263,26⟩]⟩))))
            (.fork 2011
              (.fork 1997
                (.fork 1987
                  (.fork 1979
                    (.leaf ⟨3203, [⟨1979,53105368802540620,129⟩, ⟨2969,8116355181786529,25⟩]⟩)
                    (.leaf ⟨3203, [⟨1987,53273463842328273,130⟩, ⟨2999,7442954432044353,23⟩]⟩))
                  (.fork 1993
                    (.leaf ⟨3203, [⟨1993,52770192579117402,129⟩, ⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨1997,52268436432604607,128⟩, ⟨2999,7442954432044353,23⟩]⟩)))
                (.fork 2003
                  (.fork 1999
                    (.leaf ⟨3203, [⟨1999,51767685305914571,127⟩, ⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨2003,51934101921592789,128⟩, ⟨3011,6776287691303603,21⟩]⟩))
                  (.leaf ⟨3203, [⟨2011,51766966374498286,128⟩, ⟨3019,6444172115083078,20⟩]⟩)))
              (.fork 2039
                (.fork 2027
                  (.fork 2017
                    (.leaf ⟨3203, [⟨2017,51931734061980605,129⟩, ⟨3037,5782139385333230,18⟩]⟩)
                    (.leaf ⟨3203, [⟨2027,51765220549653953,129⟩, ⟨3041,5452867077134349,17⟩]⟩))
                  (.fork 2029
                    (.leaf ⟨3203, [⟨2029,51600719836087495,129⟩, ⟨3049,5124027879501991,16⟩]⟩)
                    (.leaf ⟨3203, [⟨2039,51435842599313599,129⟩, ⟨3061,4796051493801761,15⟩]⟩)))
                (.fork 2063
                  (.fork 2053
                    (.leaf ⟨3203, [⟨2053,51922929023935739,131⟩, ⟨3083,3818528580704878,12⟩]⟩)
                    (.leaf ⟨3203, [⟨2063,52083925715993827,132⟩, ⟨3109,3170439828247374,10⟩]⟩))
                  (.leaf ⟨3203, [⟨2069,51599194741684568,131⟩, ⟨3109,3170439828247374,10⟩]⟩)))))
          (.fork 2161
            (.fork 2113
              (.fork 2089
                (.fork 2083
                  (.fork 2081
                    (.leaf ⟨3203, [⟨2081,52078542002428471,133⟩, ⟨3137,2207767289591436,7⟩]⟩)
                    (.leaf ⟨3203, [⟨2083,51598003799641349,132⟩, ⟨3137,2207767289591436,7⟩]⟩))
                  (.fork 2087
                    (.leaf ⟨3203, [⟨2087,51117926987351382,131⟩, ⟨3137,2207767289591436,7⟩]⟩)
                    (.leaf ⟨3203, [⟨2089,50638770303115636,130⟩, ⟨3137,2207767289591436,7⟩]⟩)))
                (.fork 2111
                  (.fork 2099
                    (.leaf ⟨3203, [⟨2099,50478848262058704,130⟩, ⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨2111,50318586468997347,130⟩, ⟨3167,1572835840519639,5⟩]⟩))
                  (.leaf ⟨3203, [⟨2113,50476190520627485,131⟩, ⟨3181,941522646303049,3⟩]⟩)))
              (.fork 2141
                (.fork 2131
                  (.fork 2129
                    (.leaf ⟨3203, [⟨2129,50944452400248091,133⟩]⟩)
                    (.leaf ⟨3203, [⟨2131,50474748313822539,132⟩]⟩))
                  (.fork 2137
                    (.leaf ⟨3203, [⟨2137,50005485057135537,131⟩]⟩)
                    (.leaf ⟨3203, [⟨2141,49537539338838859,130⟩]⟩)))
                (.fork 2153
                  (.fork 2143
                    (.leaf ⟨3203, [⟨2143,49070467876905183,129⟩]⟩)
                    (.leaf ⟨3203, [⟨2153,48603832319275691,128⟩]⟩))
                  (.leaf ⟨3203, [⟨2161,48139364135346290,127⟩]⟩))))
            (.fork 2239
              (.fork 2213
                (.fork 2203
                  (.fork 2179
                    (.leaf ⟨3203, [⟨2179,47676615407905290,126⟩]⟩)
                    (.leaf ⟨3203, [⟨2203,47217689295009466,125⟩]⟩))
                  (.fork 2207
                    (.leaf ⟨3203, [⟨2207,46763762831096619,124⟩]⟩)
                    (.leaf ⟨3203, [⟨2213,46310659070335404,123⟩]⟩)))
                (.fork 2237
                  (.fork 2221
                    (.leaf ⟨3203, [⟨2221,45858783787913352,122⟩]⟩)
                    (.leaf ⟨3203, [⟨2237,45408536151713442,121⟩]⟩))
                  (.leaf ⟨3203, [⟨2239,44961508883050053,120⟩]⟩)))
              (.fork 2269
                (.fork 2251
                  (.fork 2243
                    (.leaf ⟨3203, [⟨2243,44514880924139825,119⟩]⟩)
                    (.leaf ⟨3203, [⟨2251,44069049448437640,118⟩]⟩))
                  (.fork 2267
                    (.leaf ⟨3203, [⟨2267,43624802447104898,117⟩]⟩)
                    (.leaf ⟨3203, [⟨2269,43183690845869785,116⟩]⟩)))
                (.fork 2281
                  (.fork 2273
                    (.leaf ⟨3203, [⟨2273,42742968060501781,115⟩]⟩)
                    (.leaf ⟨3203, [⟨2281,42303020854166541,114⟩]⟩))
                  (.leaf ⟨3203, [⟨2287,41864616645486137,113⟩]⟩)))))))
      (.fork 2719
        (.fork 2521
          (.fork 2389
            (.fork 2347
              (.fork 2311
                (.fork 2297
                  (.fork 2293
                    (.leaf ⟨3203, [⟨2293,41427362600886224,112⟩]⟩)
                    (.leaf ⟨3203, [⟨2297,40991252701191500,111⟩]⟩))
                  (.fork 2309
                    (.leaf ⟨3203, [⟨2309,40555902244073520,110⟩]⟩)
                    (.leaf ⟨3203, [⟨2311,40122814327226400,109⟩]⟩)))
                (.fork 2339
                  (.fork 2333
                    (.leaf ⟨3203, [⟨2333,39690101216019130,108⟩]⟩)
                    (.leaf ⟨3203, [⟨2339,39261468554210300,107⟩]⟩))
                  (.fork 2341
                    (.leaf ⟨3203, [⟨2341,38833935420392429,106⟩]⟩)
                    (.leaf ⟨3203, [⟨2347,38406767543416777,105⟩]⟩))))
              (.fork 2377
                (.fork 2357
                  (.fork 2351
                    (.leaf ⟨3203, [⟨2351,37980691701916990,104⟩]⟩)
                    (.leaf ⟨3203, [⟨2357,37555340787412523,103⟩]⟩))
                  (.fork 2371
                    (.leaf ⟨3203, [⟨2371,37131072649949646,102⟩]⟩)
                    (.leaf ⟨3203, [⟨2377,36709309680738342,101⟩]⟩)))
                (.fork 2383
                  (.fork 2381
                    (.leaf ⟨3203, [⟨2381,36288611321461943,100⟩]⟩)
                    (.leaf ⟨3203, [⟨2383,35868619721293946,99⟩]⟩))
                  (.leaf ⟨3203, [⟨2389,35448980610928859,98⟩]⟩))))
            (.fork 2441
              (.fork 2417
                (.fork 2399
                  (.fork 2393
                    (.leaf ⟨3203, [⟨2393,35030395428844304,97⟩]⟩)
                    (.leaf ⟨3203, [⟨2399,34612509929471132,96⟩]⟩))
                  (.fork 2411
                    (.leaf ⟨3203, [⟨2411,34195669579325237,95⟩]⟩)
                    (.leaf ⟨3203, [⟨2417,33780903921921670,94⟩]⟩)))
                (.fork 2437
                  (.fork 2423
                    (.leaf ⟨3203, [⟨2423,33367167885512898,93⟩]⟩)
                    (.leaf ⟨3203, [⟨2437,32954456370861639,92⟩]⟩))
                  (.leaf ⟨3203, [⟨2441,32544115788178011,91⟩]⟩)))
              (.fork 2473
                (.fork 2459
                  (.fork 2447
                    (.leaf ⟨3203, [⟨2447,32134447619394725,90⟩]⟩)
                    (.leaf ⟨3203, [⟨2459,31725783949594970,89⟩]⟩))
                  (.fork 2467
                    (.leaf ⟨3203, [⟨2467,31319114571799118,88⟩]⟩)
                    (.leaf ⟨3203, [⟨2473,30913763943505644,87⟩]⟩)))
                (.fork 2503
                  (.fork 2477
                    (.leaf ⟨3203, [⟨2477,30509396778119473,86⟩]⟩)
                    (.leaf ⟨3203, [⟨2503,30105682607752093,85⟩]⟩))
                  (.leaf ⟨3203, [⟨2521,29706162032442464,84⟩]⟩)))))
          (.fork 2647
            (.fork 2579
              (.fork 2549
                (.fork 2539
                  (.fork 2531
                    (.leaf ⟨3203, [⟨2531,29309494043549167,83⟩]⟩)
                    (.leaf ⟨3203, [⟨2539,28914393292857740,82⟩]⟩))
                  (.fork 2543
                    (.leaf ⟨3203, [⟨2543,28520537444098385,81⟩]⟩)
                    (.leaf ⟨3203, [⟨2549,28127301109061027,80⟩]⟩)))
                (.fork 2557
                  (.fork 2551
                    (.leaf ⟨3203, [⟨2551,27734990398978641,79⟩]⟩)
                    (.leaf ⟨3203, [⟨2557,27342987262953552,78⟩]⟩))
                  (.leaf ⟨3203, [⟨2579,26951903962210493,77⟩]⟩)))
              (.fork 2617
                (.fork 2593
                  (.fork 2591
                    (.leaf ⟨3203, [⟨2591,26564156773377612,76⟩]⟩)
                    (.leaf ⟨3203, [⟨2593,26178205403250248,75⟩]⟩))
                  (.fork 2609
                    (.leaf ⟨3203, [⟨2609,25792551720257575,74⟩]⟩)
                    (.leaf ⟨3203, [⟨2617,25409263103929479,73⟩]⟩)))
                (.fork 2633
                  (.fork 2621
                    (.leaf ⟨3203, [⟨2621,25027146176149578,72⟩]⟩)
                    (.leaf ⟨3203, [⟨2633,24645612410411310,71⟩]⟩))
                  (.leaf ⟨3203, [⟨2647,24265817499663114,70⟩]⟩))))
            (.fork 2687
              (.fork 2671
                (.fork 2659
                  (.fork 2657
                    (.leaf ⟨3203, [⟨2657,23888031326637046,69⟩]⟩)
                    (.leaf ⟨3203, [⟨2659,23511667005974644,68⟩]⟩))
                  (.fork 2663
                    (.leaf ⟨3203, [⟨2663,23135585772428197,67⟩]⟩)
                    (.leaf ⟨3203, [⟨2671,22760069437467626,66⟩]⟩)))
                (.fork 2683
                  (.fork 2677
                    (.leaf ⟨3203, [⟨2677,22385677823839771,65⟩]⟩)
                    (.leaf ⟨3203, [⟨2683,22012125339715751,64⟩]⟩))
                  (.leaf ⟨3203, [⟨2687,21639408232000506,63⟩]⟩)))
              (.fork 2707
                (.fork 2693
                  (.fork 2689
                    (.leaf ⟨3203, [⟨2689,21267245969253948,62⟩]⟩)
                    (.leaf ⟨3203, [⟨2693,20895360509975405,61⟩]⟩))
                  (.fork 2699
                    (.leaf ⟨3203, [⟨2699,20524027424197462,60⟩]⟩)
                    (.leaf ⟨3203, [⟨2707,20153519828791756,59⟩]⟩)))
                (.fork 2713
                  (.fork 2711
                    (.leaf ⟨3203, [⟨2711,19784107194879676,58⟩]⟩)
                    (.leaf ⟨3203, [⟨2713,19415239618339653,57⟩]⟩))
                  (.leaf ⟨3203, [⟨2719,19046643967768329,56⟩]⟩))))))
        (.fork 2953
          (.fork 2833
            (.fork 2777
              (.fork 2749
                (.fork 2731
                  (.fork 2729
                    (.leaf ⟨3203, [⟨2729,18678861694873882,55⟩]⟩)
                    (.leaf ⟨3203, [⟨2731,18312427103448451,54⟩]⟩))
                  (.fork 2741
                    (.leaf ⟨3203, [⟨2741,17946260863975730,53⟩]⟩)
                    (.leaf ⟨3203, [⟨2749,17581430510090286,52⟩]⟩)))
                (.fork 2767
                  (.fork 2753
                    (.leaf ⟨3203, [⟨2753,17217661866947324,51⟩]⟩)
                    (.leaf ⟨3203, [⟨2767,16854421765240095,50⟩]⟩))
                  (.leaf ⟨3203, [⟨2777,16493019524546202,49⟩]⟩)))
              (.fork 2801
                (.fork 2791
                  (.fork 2789
                    (.leaf ⟨3203, [⟨2789,16132918696314297,48⟩]⟩)
                    (.leaf ⟨3203, [⟨2791,15774367244180915,47⟩]⟩))
                  (.fork 2797
                    (.leaf ⟨3203, [⟨2797,15416072726087041,46⟩]⟩)
                    (.leaf ⟨3203, [⟨2801,15058546805457795,45⟩]⟩)))
                (.fork 2819
                  (.fork 2803
                    (.leaf ⟨3203, [⟨2803,14701531453797673,44⟩]⟩)
                    (.leaf ⟨3203, [⟨2819,14344770840169417,43⟩]⟩))
                  (.leaf ⟨3203, [⟨2833,13990035118282222,42⟩]⟩))))
            (.fork 2887
              (.fork 2857
                (.fork 2843
                  (.fork 2837
                    (.leaf ⟨3203, [⟨2837,13637052414434710,41⟩]⟩)
                    (.leaf ⟨3203, [⟨2843,13284567395048033,40⟩]⟩))
                  (.fork 2851
                    (.leaf ⟨3203, [⟨2851,12932826276511276,39⟩]⟩)
                    (.leaf ⟨3203, [⟨2857,12582072155150350,38⟩]⟩)))
                (.fork 2879
                  (.fork 2861
                    (.leaf ⟨3203, [⟨2861,12232054654275306,37⟩]⟩)
                    (.leaf ⟨3203, [⟨2879,11882526517260276,36⟩]⟩))
                  (.leaf ⟨3203, [⟨2887,11535183689889661,35⟩]⟩)))
              (.fork 2917
                (.fork 2903
                  (.fork 2897
                    (.leaf ⟨3203, [⟨2897,11188803364292154,34⟩]⟩)
                    (.leaf ⟨3203, [⟨2903,10843618690491670,33⟩]⟩))
                  (.fork 2909
                    (.leaf ⟨3203, [⟨2909,10499147453839930,32⟩]⟩)
                    (.leaf ⟨3203, [⟨2917,10155386711316726,31⟩]⟩)))
                (.fork 2939
                  (.fork 2927
                    (.leaf ⟨3203, [⟨2927,9812568747655430,30⟩]⟩)
                    (.leaf ⟨3203, [⟨2939,9470922010381770,29⟩]⟩))
                  (.leaf ⟨3203, [⟨2953,9130670224059891,28⟩]⟩)))))
          (.fork 3067
            (.fork 3011
              (.fork 2971
                (.fork 2963
                  (.fork 2957
                    (.leaf ⟨3203, [⟨2957,8792031551523487,27⟩]⟩)
                    (.leaf ⟨3203, [⟨2963,8453850963089263,26⟩]⟩))
                  (.fork 2969
                    (.leaf ⟨3203, [⟨2969,8116355181786529,25⟩]⟩)
                    (.leaf ⟨3203, [⟨2971,7779541439785855,24⟩]⟩)))
                (.fork 3001
                  (.fork 2999
                    (.leaf ⟨3203, [⟨2999,7442954432044353,23⟩]⟩)
                    (.leaf ⟨3203, [⟨3001,7109509950550521,22⟩]⟩))
                  (.leaf ⟨3203, [⟨3011,6776287691303603,21⟩]⟩)))
              (.fork 3041
                (.fork 3023
                  (.fork 3019
                    (.leaf ⟨3203, [⟨3019,6444172115083078,20⟩]⟩)
                    (.leaf ⟨3203, [⟨3023,6112936606636572,19⟩]⟩))
                  (.fork 3037
                    (.leaf ⟨3203, [⟨3037,5782139385333230,18⟩]⟩)
                    (.leaf ⟨3203, [⟨3041,5452867077134349,17⟩]⟩)))
                (.fork 3061
                  (.fork 3049
                    (.leaf ⟨3203, [⟨3049,5124027879501991,16⟩]⟩)
                    (.leaf ⟨3203, [⟨3061,4796051493801761,15⟩]⟩))
                  (.leaf ⟨3203, [⟨3067,4469360869822669,14⟩]⟩))))
            (.fork 3137
              (.fork 3109
                (.fork 3083
                  (.fork 3079
                    (.leaf ⟨3203, [⟨3079,4143309353683118,13⟩]⟩)
                    (.leaf ⟨3203, [⟨3083,3818528580704878,12⟩]⟩))
                  (.fork 3089
                    (.leaf ⟨3203, [⟨3089,3494169190500531,11⟩]⟩)
                    (.leaf ⟨3203, [⟨3109,3170439828247374,10⟩]⟩)))
                (.fork 3121
                  (.fork 3119
                    (.leaf ⟨3203, [⟨3119,2848792996468667,9⟩]⟩)
                    (.leaf ⟨3203, [⟨3121,2528177414551385,8⟩]⟩))
                  (.leaf ⟨3203, [⟨3137,2207767289591436,7⟩]⟩)))
              (.fork 3181
                (.fork 3167
                  (.fork 3163
                    (.leaf ⟨3203, [⟨3163,1888991389049516,6⟩]⟩)
                    (.leaf ⟨3203, [⟨3167,1572835840519639,5⟩]⟩))
                  (.fork 3169
                    (.leaf ⟨3203, [⟨3169,1257079604333974,4⟩]⟩)
                    (.leaf ⟨3203, [⟨3181,941522646303049,3⟩]⟩)))
                (.fork 3191
                  (.fork 3187
                    (.leaf ⟨3203, [⟨3187,627156094904117,2⟩]⟩)
                    (.leaf ⟨3203, [⟨3191,313381385145723,1⟩]⟩))
                  (.leaf ⟨3203, []⟩))))))))



set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem valuationPrimes_eq :
    valuationPrimes = schedule3203 := by decide +kernel

private theorem valuationSchedule_chain : PrimeChain 3 (valuationPrimes.drop 1) := by
  have h : PrimeChain 2 valuationPrimes := by
    rw [valuationPrimes_eq]
    exact schedule3203_chain
  change PrimeChain 2 (3::valuationPrimes.drop 1) at h
  cases h with
  | next _ _ _ chain => exact chain


section

private def checkGroupBlock (index : GroupIndex) (width : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _, [] => true
  | n+1, p::rest =>
    decide (index.get p = makeGroupPlan width (p::rest)) && checkGroupBlock index width n rest

private theorem checkGroupBlock_add (index : GroupIndex) (width first next : ℕ) (ps : List ℕ) :
    checkGroupBlock index width (first+next) ps =
      (checkGroupBlock index width first ps && checkGroupBlock index width next (ps.drop first)) := by
  induction first generalizing ps with
  | zero => simp [checkGroupBlock]
  | succ first ih =>
    cases ps with
    | nil => cases next <;> simp [checkGroupBlock]
    | cons p rest => simp only [Nat.succ_add, checkGroupBlock, List.drop_succ_cons, ih, Bool.and_assoc]

private theorem checkGroupIndex_eq_block (index : GroupIndex) (width : ℕ) (ps : List ℕ) :
    checkGroupIndex index width ps = checkGroupBlock index width ps.length ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp only [List.length_cons, checkGroupIndex, checkGroupBlock, ih]

end


set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom0 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 0) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom4 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom8 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom12 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom16 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom20 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 20) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom24 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 24) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom28 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 28) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom32 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 32) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom36 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom40 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 40) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom44 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 44) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom48 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 48) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom52 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 52) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom56 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 56) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom60 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 60) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom64 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom68 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 68) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom72 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 72) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom76 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 76) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom80 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 80) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom84 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 84) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom88 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 88) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom92 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 92) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom96 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 96) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom100 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 100) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom104 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 104) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom108 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 108) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom112 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 112) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom116 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 116) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom120 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 120) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom124 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 124) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom128 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom132 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 132) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom136 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 136) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom140 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 140) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom144 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 144) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom148 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 148) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom152 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 152) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom156 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 156) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom160 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 160) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom164 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 164) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom168 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 168) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom172 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 172) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom176 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 176) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom180 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 180) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom184 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 184) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom188 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 188) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom192 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 192) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom196 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 196) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom200 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 200) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom204 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 204) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom208 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 208) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom212 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 212) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom216 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 216) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom220 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 220) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom224 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 224) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom228 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 228) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom232 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 232) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom236 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 236) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom240 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 240) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom244 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 244) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom248 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 248) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom252 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 252) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom256 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom260 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 260) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom264 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 264) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom268 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 268) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom272 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 272) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom276 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 276) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom280 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 280) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom284 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 284) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom288 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 288) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom292 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 292) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom296 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 296) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom300 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 300) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom304 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 304) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom308 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 308) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom312 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 312) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom316 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 316) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom320 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 320) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom324 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 324) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom328 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 328) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom332 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 332) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom336 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 336) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom340 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 340) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom344 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 344) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom348 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 348) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom352 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 352) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom356 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 356) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom360 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 360) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom364 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 364) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom368 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 368) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom372 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 372) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom376 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 376) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom380 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 380) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom384 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 384) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom388 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 388) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom392 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 392) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom396 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 396) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom400 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 400) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom404 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 404) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom408 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 408) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom412 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 412) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom416 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 416) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom420 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 420) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom424 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 424) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom428 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 428) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom432 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 432) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom436 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 436) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom440 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 440) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom444 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 444) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom448 :
    checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop 448) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem checkValuationFrom452 :
    checkGroupBlock valuationGroups 2 1 ((2::valuationPrimes).drop 452) = true := by decide +kernel

private theorem checkValuationNext (i remaining : ℕ)
    (first : checkGroupBlock valuationGroups 2 4 ((2::valuationPrimes).drop i) = true)
    (rest : checkGroupBlock valuationGroups 2 remaining ((2::valuationPrimes).drop (i+4)) = true) :
    checkGroupBlock valuationGroups 2 (4+remaining) ((2::valuationPrimes).drop i) = true := by
  simp only [checkGroupBlock_add, List.drop_drop, first, rest, Bool.true_and]

set_option maxRecDepth 150000 in
private theorem valuationPlanChecked : checkGroupIndex valuationGroups 2 (2::valuationPrimes) = true := by
  rw [checkGroupIndex_eq_block]
  exact checkValuationNext 0 449 checkValuationFrom0 <|
    checkValuationNext 4 445 checkValuationFrom4 <|
    checkValuationNext 8 441 checkValuationFrom8 <|
    checkValuationNext 12 437 checkValuationFrom12 <|
    checkValuationNext 16 433 checkValuationFrom16 <|
    checkValuationNext 20 429 checkValuationFrom20 <|
    checkValuationNext 24 425 checkValuationFrom24 <|
    checkValuationNext 28 421 checkValuationFrom28 <|
    checkValuationNext 32 417 checkValuationFrom32 <|
    checkValuationNext 36 413 checkValuationFrom36 <|
    checkValuationNext 40 409 checkValuationFrom40 <|
    checkValuationNext 44 405 checkValuationFrom44 <|
    checkValuationNext 48 401 checkValuationFrom48 <|
    checkValuationNext 52 397 checkValuationFrom52 <|
    checkValuationNext 56 393 checkValuationFrom56 <|
    checkValuationNext 60 389 checkValuationFrom60 <|
    checkValuationNext 64 385 checkValuationFrom64 <|
    checkValuationNext 68 381 checkValuationFrom68 <|
    checkValuationNext 72 377 checkValuationFrom72 <|
    checkValuationNext 76 373 checkValuationFrom76 <|
    checkValuationNext 80 369 checkValuationFrom80 <|
    checkValuationNext 84 365 checkValuationFrom84 <|
    checkValuationNext 88 361 checkValuationFrom88 <|
    checkValuationNext 92 357 checkValuationFrom92 <|
    checkValuationNext 96 353 checkValuationFrom96 <|
    checkValuationNext 100 349 checkValuationFrom100 <|
    checkValuationNext 104 345 checkValuationFrom104 <|
    checkValuationNext 108 341 checkValuationFrom108 <|
    checkValuationNext 112 337 checkValuationFrom112 <|
    checkValuationNext 116 333 checkValuationFrom116 <|
    checkValuationNext 120 329 checkValuationFrom120 <|
    checkValuationNext 124 325 checkValuationFrom124 <|
    checkValuationNext 128 321 checkValuationFrom128 <|
    checkValuationNext 132 317 checkValuationFrom132 <|
    checkValuationNext 136 313 checkValuationFrom136 <|
    checkValuationNext 140 309 checkValuationFrom140 <|
    checkValuationNext 144 305 checkValuationFrom144 <|
    checkValuationNext 148 301 checkValuationFrom148 <|
    checkValuationNext 152 297 checkValuationFrom152 <|
    checkValuationNext 156 293 checkValuationFrom156 <|
    checkValuationNext 160 289 checkValuationFrom160 <|
    checkValuationNext 164 285 checkValuationFrom164 <|
    checkValuationNext 168 281 checkValuationFrom168 <|
    checkValuationNext 172 277 checkValuationFrom172 <|
    checkValuationNext 176 273 checkValuationFrom176 <|
    checkValuationNext 180 269 checkValuationFrom180 <|
    checkValuationNext 184 265 checkValuationFrom184 <|
    checkValuationNext 188 261 checkValuationFrom188 <|
    checkValuationNext 192 257 checkValuationFrom192 <|
    checkValuationNext 196 253 checkValuationFrom196 <|
    checkValuationNext 200 249 checkValuationFrom200 <|
    checkValuationNext 204 245 checkValuationFrom204 <|
    checkValuationNext 208 241 checkValuationFrom208 <|
    checkValuationNext 212 237 checkValuationFrom212 <|
    checkValuationNext 216 233 checkValuationFrom216 <|
    checkValuationNext 220 229 checkValuationFrom220 <|
    checkValuationNext 224 225 checkValuationFrom224 <|
    checkValuationNext 228 221 checkValuationFrom228 <|
    checkValuationNext 232 217 checkValuationFrom232 <|
    checkValuationNext 236 213 checkValuationFrom236 <|
    checkValuationNext 240 209 checkValuationFrom240 <|
    checkValuationNext 244 205 checkValuationFrom244 <|
    checkValuationNext 248 201 checkValuationFrom248 <|
    checkValuationNext 252 197 checkValuationFrom252 <|
    checkValuationNext 256 193 checkValuationFrom256 <|
    checkValuationNext 260 189 checkValuationFrom260 <|
    checkValuationNext 264 185 checkValuationFrom264 <|
    checkValuationNext 268 181 checkValuationFrom268 <|
    checkValuationNext 272 177 checkValuationFrom272 <|
    checkValuationNext 276 173 checkValuationFrom276 <|
    checkValuationNext 280 169 checkValuationFrom280 <|
    checkValuationNext 284 165 checkValuationFrom284 <|
    checkValuationNext 288 161 checkValuationFrom288 <|
    checkValuationNext 292 157 checkValuationFrom292 <|
    checkValuationNext 296 153 checkValuationFrom296 <|
    checkValuationNext 300 149 checkValuationFrom300 <|
    checkValuationNext 304 145 checkValuationFrom304 <|
    checkValuationNext 308 141 checkValuationFrom308 <|
    checkValuationNext 312 137 checkValuationFrom312 <|
    checkValuationNext 316 133 checkValuationFrom316 <|
    checkValuationNext 320 129 checkValuationFrom320 <|
    checkValuationNext 324 125 checkValuationFrom324 <|
    checkValuationNext 328 121 checkValuationFrom328 <|
    checkValuationNext 332 117 checkValuationFrom332 <|
    checkValuationNext 336 113 checkValuationFrom336 <|
    checkValuationNext 340 109 checkValuationFrom340 <|
    checkValuationNext 344 105 checkValuationFrom344 <|
    checkValuationNext 348 101 checkValuationFrom348 <|
    checkValuationNext 352 97 checkValuationFrom352 <|
    checkValuationNext 356 93 checkValuationFrom356 <|
    checkValuationNext 360 89 checkValuationFrom360 <|
    checkValuationNext 364 85 checkValuationFrom364 <|
    checkValuationNext 368 81 checkValuationFrom368 <|
    checkValuationNext 372 77 checkValuationFrom372 <|
    checkValuationNext 376 73 checkValuationFrom376 <|
    checkValuationNext 380 69 checkValuationFrom380 <|
    checkValuationNext 384 65 checkValuationFrom384 <|
    checkValuationNext 388 61 checkValuationFrom388 <|
    checkValuationNext 392 57 checkValuationFrom392 <|
    checkValuationNext 396 53 checkValuationFrom396 <|
    checkValuationNext 400 49 checkValuationFrom400 <|
    checkValuationNext 404 45 checkValuationFrom404 <|
    checkValuationNext 408 41 checkValuationFrom408 <|
    checkValuationNext 412 37 checkValuationFrom412 <|
    checkValuationNext 416 33 checkValuationFrom416 <|
    checkValuationNext 420 29 checkValuationFrom420 <|
    checkValuationNext 424 25 checkValuationFrom424 <|
    checkValuationNext 428 21 checkValuationFrom428 <|
    checkValuationNext 432 17 checkValuationFrom432 <|
    checkValuationNext 436 13 checkValuationFrom436 <|
    checkValuationNext 440 9 checkValuationFrom440 <|
    checkValuationNext 444 5 checkValuationFrom444 <|
    checkValuationNext 448 1 checkValuationFrom448 <|
    checkValuationFrom452


private def mainStart : ℕ := 51200000000

private def mainParams : ClassBounds :=
  fastRoundedParams momentRows80000 80000 mainStart 2000000 (momentScale/40000)

private def mainLines : List WheelLine := wheelEnvelopeAtTrillion.lines.reverse


section

private inductive UniformJob where
  | known (score : ℕ)
  | subtree (p a sigma : ℕ)
  deriving DecidableEq, Repr

private def UniformJob.value (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit : ℕ) (index : GroupIndex) (rest : List ℕ) : UniformJob → ℕ
  | .known score => score
  | .subtree p a sigma => plannedCoverClasses rows params lines limit index rest p a sigma

private def uniformPowerJobs (rich : ℕ → ℕ) (child : ℕ → List UniformJob) (remainder : ℕ → ℕ)
    (a p sigma smoothLimit : ℕ) : ℕ → ℕ → List UniformJob
  | 0, e => [.known (remainder e)]
  | fuel+1, e =>
    let d := a*p^e
    if 2*d ≤ sigma*geometric p (e+1) then [.known (rich d)]
    else if smoothLimit < d*p then child e ++ [.known (remainder (e+1))]
    else child e ++ uniformPowerJobs rich child remainder a p sigma smoothLimit fuel (e+1)

private theorem uniformPowerJobs_sum (eval : UniformJob → ℕ) (hknown : ∀ n, eval (.known n) = n)
    (rich : ℕ → ℕ) (child : ℕ → List UniformJob) (remainder : ℕ → ℕ)
    (a p sigma smoothLimit fuel e : ℕ) :
    ((uniformPowerJobs rich child remainder a p sigma smoothLimit fuel e).map eval).sum =
      eagerPowerBound rich (fun i ↦ ((child i).map eval).sum) remainder a p sigma smoothLimit fuel e := by
  induction fuel generalizing e with
  | zero => simp [uniformPowerJobs, eagerPowerBound, hknown]
  | succ fuel ih =>
    rw [uniformPowerJobs, eagerPowerBound]
    simp only [withNat_spec]
    split
    · simp [hknown]
    · split
      · simp [hknown]
      · simp only [List.map_append, List.sum_append, ih]

private def uniformJobs (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit : ℕ) (index : GroupIndex) : ℕ → List ℕ → ℕ → ℕ → ℕ → List UniformJob
  | 0, _, p, a, sigma => [.subtree p a sigma]
  | _+1, [], p, a, sigma => [.known (params.deficient a p sigma)]
  | depth+1, q::rest, p, a, sigma =>
    if 2*a ≤ sigma then [.known (params.rich a p)]
    else if params.stop a p sigma then [.known (params.deficient a p sigma)]
    else if params.smoothLimit < a*p then [.known ((index.get p).bound rows params lines limit a sigma)]
    else uniformPowerJobs (fun d ↦ params.rich d p)
      (fun e ↦ withNat (a*p^e) fun factor ↦ withNat (sigma*geometric p (e+1)) fun sig ↦
        uniformJobs rows params lines limit index depth rest q factor sig)
      (params.remainder a p sigma) a p sigma params.smoothLimit params.exponentFuel 0

private theorem uniformJobs_sum (rows : ℕ → MomentRow) (params : ClassBounds) (lines : List WheelLine)
    (limit : ℕ) (index : GroupIndex) (depth : ℕ) (rest : List ℕ) (p a sigma : ℕ) :
    ((uniformJobs rows params lines limit index depth rest p a sigma).map
      (UniformJob.value rows params lines limit index (rest.drop depth))).sum =
      plannedCoverClasses rows params lines limit index rest p a sigma := by
  induction depth generalizing rest p a sigma with
  | zero => simp [uniformJobs, UniformJob.value]
  | succ depth ih =>
    cases rest with
    | nil => simp [uniformJobs, UniformJob.value, plannedCoverClasses]
    | cons q rest =>
      rw [uniformJobs, plannedCoverClasses]
      split
      · simp [UniformJob.value]
      split
      · simp [UniformJob.value]
      split
      · simp [UniformJob.value]
      · rw [uniformPowerJobs_sum _ (fun _ ↦ rfl)]
        simp only [withNat_spec, List.drop_succ_cons, ih]

end


private def valuationStateScore (i p a sigma : ℕ) : ℕ :=
  plannedCoverClasses momentRows80000 mainParams mainLines 80000 valuationGroups
    (valuationPrimes.drop i) p a sigma

private def valuationNextJobs (i p a sigma : ℕ) : List UniformJob :=
  uniformJobs momentRows80000 mainParams mainLines 80000 valuationGroups 1
    (valuationPrimes.drop i) p a sigma

private def valuationChildScore (i : ℕ) : UniformJob → ℕ
  | .known n => n
  | .subtree p a sigma => valuationStateScore (i+1) p a sigma

private theorem valuationStateScore_children (i p a sigma : ℕ) :
    valuationStateScore i p a sigma = ((valuationNextJobs i p a sigma).map (valuationChildScore i)).sum := by
  unfold valuationStateScore valuationNextJobs
  refine (uniformJobs_sum momentRows80000 mainParams mainLines 80000 valuationGroups 1
    (valuationPrimes.drop i) p a sigma).symm.trans ?_
  congr 1
  apply List.map_congr_left
  intro job _
  cases job with
  | known n => rfl
  | subtree q b tau =>
    simp only [UniformJob.value, valuationChildScore, valuationStateScore, List.drop_drop]



def UniformBridgeScore : Prop :=
  ((List.range 20).map (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1))).sum + ceilingQuotient momentScale (2^20) = 249489944423592479

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex1 : valuationStateScore 2 5 1 1 = 30523825672925 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex2 : valuationStateScore 3 7 3 4 = 14095525490019 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex3 : valuationStateScore 4 11 15 24 = 22853130077046 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex4 : valuationStateScore 4 11 105 192 = 237743338590466 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex5 : valuationStateScore 4 11 735 1368 = 62540574636913 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex6 : valuationStateScore 4 11 5145 9600 = 10289886616137 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex7 : valuationStateScore 4 11 36015 67224 = 1523798091712 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex8 : valuationStateScore 4 11 252105 470592 = 361968568948 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex9 : valuationStateScore 4 11 1764735 3294168 = 51947238763 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex10 : valuationStateScore 3 7 15 24 = 335386248994555 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 3 7 15 24 = [.subtree 11 15 24, .subtree 11 105 192, .subtree 11 735 1368, .subtree 11 5145 9600, .subtree 11 36015 67224, .subtree 11 252105 470592, .subtree 11 1764735 3294168, .known 21605174570] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse0Vertex3, uniformBridgeCoarse0Vertex4, uniformBridgeCoarse0Vertex5, uniformBridgeCoarse0Vertex6, uniformBridgeCoarse0Vertex7, uniformBridgeCoarse0Vertex8, uniformBridgeCoarse0Vertex9]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex11 : valuationStateScore 3 7 75 124 = 152104981256686 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex12 : valuationStateScore 3 7 375 624 = 38211308021787 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex13 : valuationStateScore 3 7 1875 3124 = 8506889382787 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex14 : valuationStateScore 3 7 9375 15624 = 2263097897046 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex15 : valuationStateScore 3 7 46875 78124 = 601982781963 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex16 : valuationStateScore 3 7 234375 390624 = 241044567747 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex17 : valuationStateScore 3 7 1171875 1953124 = 63975960309 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex18 : valuationStateScore 2 5 3 4 = 551514023543323 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 2 5 3 4 = [.subtree 7 3 4, .subtree 7 15 24, .subtree 7 75 124, .subtree 7 375 624, .subtree 7 1875 3124, .subtree 7 9375 15624, .subtree 7 46875 78124, .subtree 7 234375 390624, .subtree 7 1171875 1953124, .known 38969190424] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse0Vertex2, uniformBridgeCoarse0Vertex10, uniformBridgeCoarse0Vertex11, uniformBridgeCoarse0Vertex12, uniformBridgeCoarse0Vertex13, uniformBridgeCoarse0Vertex14, uniformBridgeCoarse0Vertex15, uniformBridgeCoarse0Vertex16, uniformBridgeCoarse0Vertex17]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex19 : valuationStateScore 4 11 9 13 = 3879852429318 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex20 : valuationStateScore 4 11 63 104 = 16633666285565 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex21 : valuationStateScore 4 11 441 741 = 6472996823857 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex22 : valuationStateScore 4 11 3087 5200 = 1263186095602 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex23 : valuationStateScore 4 11 21609 36413 = 488816138765 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex24 : valuationStateScore 4 11 151263 254904 = 80918541236 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex25 : valuationStateScore 4 11 1058841 1784341 = 38427694574 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex26 : valuationStateScore 3 7 9 13 = 28864293188929 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 3 7 9 13 = [.subtree 11 9 13, .subtree 11 63 104, .subtree 11 441 741, .subtree 11 3087 5200, .subtree 11 21609 36413, .subtree 11 151263 254904, .subtree 11 1058841 1784341, .known 6429180012] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse0Vertex19, uniformBridgeCoarse0Vertex20, uniformBridgeCoarse0Vertex21, uniformBridgeCoarse0Vertex22, uniformBridgeCoarse0Vertex23, uniformBridgeCoarse0Vertex24, uniformBridgeCoarse0Vertex25]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex27 : valuationStateScore 3 7 45 78 = 623540983335054 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex28 : valuationStateScore 3 7 225 403 = 231783330665348 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex29 : valuationStateScore 3 7 1125 2028 = 49064772394637 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex30 : valuationStateScore 3 7 5625 10153 = 11255577394688 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex31 : valuationStateScore 3 7 28125 50778 = 2349230358413 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex32 : valuationStateScore 3 7 140625 253903 = 645168401491 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex33 : valuationStateScore 3 7 703125 1269528 = 153723511706 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex34 : valuationStateScore 2 5 9 13 = 947751907085915 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 2 5 9 13 = [.subtree 7 9 13, .subtree 7 45 78, .subtree 7 225 403, .subtree 7 1125 2028, .subtree 7 5625 10153, .subtree 7 28125 50778, .subtree 7 140625 253903, .subtree 7 703125 1269528, .known 94827835649] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse0Vertex26, uniformBridgeCoarse0Vertex27, uniformBridgeCoarse0Vertex28, uniformBridgeCoarse0Vertex29, uniformBridgeCoarse0Vertex30, uniformBridgeCoarse0Vertex31, uniformBridgeCoarse0Vertex32, uniformBridgeCoarse0Vertex33]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex35 : valuationStateScore 3 7 27 40 = 24986221431973 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex36 : valuationStateScore 3 7 135 240 = 366788049980364 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex37 : valuationStateScore 3 7 675 1240 = 106579019170274 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex38 : valuationStateScore 3 7 3375 6240 = 24330241671709 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex39 : valuationStateScore 3 7 16875 31240 = 5050144953904 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex40 : valuationStateScore 3 7 84375 156240 = 1147082146245 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex41 : valuationStateScore 3 7 421875 781240 = 279936821192 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex42 : valuationStateScore 2 5 27 40 = 529318733887854 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 2 5 27 40 = [.subtree 7 27 40, .subtree 7 135 240, .subtree 7 675 1240, .subtree 7 3375 6240, .subtree 7 16875 31240, .subtree 7 84375 156240, .subtree 7 421875 781240, .known 158037712193] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse0Vertex35, uniformBridgeCoarse0Vertex36, uniformBridgeCoarse0Vertex37, uniformBridgeCoarse0Vertex38, uniformBridgeCoarse0Vertex39, uniformBridgeCoarse0Vertex40, uniformBridgeCoarse0Vertex41]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex43 : valuationStateScore 2 5 81 121 = 195138796422486 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex44 : valuationStateScore 2 5 243 364 = 68651634147477 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex45 : valuationStateScore 2 5 729 1093 = 25328390325841 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex46 : valuationStateScore 2 5 2187 3280 = 9224803649576 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex47 : valuationStateScore 2 5 6561 9841 = 3479191942253 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex48 : valuationStateScore 2 5 19683 29524 = 1288913201262 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex49 : valuationStateScore 2 5 59049 88573 = 653328780038 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex50 : valuationStateScore 2 5 177147 265720 = 252122067307 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex51 : valuationStateScore 2 5 531441 797161 = 218240309261 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex52 : valuationStateScore 2 5 1594323 2391484 = 72764140871 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse0Vertex53 : valuationStateScore 1 3 1 1 = 2363472902541191 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 1 3 1 1 = [.subtree 5 1 1, .subtree 5 3 4, .subtree 5 9 13, .subtree 5 27 40, .subtree 5 81 121, .subtree 5 243 364, .subtree 5 729 1093, .subtree 5 2187 3280, .subtree 5 6561 9841, .subtree 5 19683 29524, .subtree 5 59049 88573, .subtree 5 177147 265720, .subtree 5 531441 797161, .subtree 5 1594323 2391484, .known 56227364802] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse0Vertex1, uniformBridgeCoarse0Vertex18, uniformBridgeCoarse0Vertex34, uniformBridgeCoarse0Vertex42, uniformBridgeCoarse0Vertex43, uniformBridgeCoarse0Vertex44, uniformBridgeCoarse0Vertex45, uniformBridgeCoarse0Vertex46, uniformBridgeCoarse0Vertex47, uniformBridgeCoarse0Vertex48, uniformBridgeCoarse0Vertex49, uniformBridgeCoarse0Vertex50, uniformBridgeCoarse0Vertex51, uniformBridgeCoarse0Vertex52]
    <;> decide +kernel

private theorem uniformBridgeVertex3655 :
    valuationStateScore 1 3 1 1 = 2363472902541191 := uniformBridgeCoarse0Vertex53

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex1 : valuationStateScore 5 13 2 3 = 14835374406392 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex2 : valuationStateScore 5 13 22 36 = 7029358106760 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex3 : valuationStateScore 5 13 242 399 = 1342201178307 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex4 : valuationStateScore 5 13 2662 4392 = 271000585330 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex5 : valuationStateScore 5 13 29282 48315 = 86378649603 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex6 : valuationStateScore 5 13 322102 531468 = 17849344369 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex7 : valuationStateScore 4 11 2 3 = 23584818902890 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 4 11 2 3 = [.subtree 13 2 3, .subtree 13 22 36, .subtree 13 242 399, .subtree 13 2662 4392, .subtree 13 29282 48315, .subtree 13 322102 531468, .known 2656632129] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex1, uniformBridgeCoarse1Vertex2, uniformBridgeCoarse1Vertex3, uniformBridgeCoarse1Vertex4, uniformBridgeCoarse1Vertex5, uniformBridgeCoarse1Vertex6]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex8 : valuationStateScore 6 17 14 24 = 12268854593750 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex9 : valuationStateScore 6 17 182 336 = 35262436602478 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex10 : valuationStateScore 6 17 2366 4392 = 5808182912007 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex11 : valuationStateScore 6 17 30758 57120 = 503040229735 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex12 : valuationStateScore 6 17 399854 742584 = 112182001562 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex13 : valuationStateScore 5 13 14 24 = 53983835464458 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 5 13 14 24 = [.subtree 17 14 24, .subtree 17 182 336, .subtree 17 2366 4392, .subtree 17 30758 57120, .subtree 17 399854 742584, .known 29139124926] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex8, uniformBridgeCoarse1Vertex9, uniformBridgeCoarse1Vertex10, uniformBridgeCoarse1Vertex11, uniformBridgeCoarse1Vertex12]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex14 : valuationStateScore 5 13 154 288 = 171985948457185 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex15 : valuationStateScore 5 13 1694 3192 = 22060718410771 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex16 : valuationStateScore 5 13 18634 35136 = 2214918554048 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex17 : valuationStateScore 5 13 204974 386520 = 336942328201 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex18 : valuationStateScore 4 11 14 24 = 250683767700444 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 4 11 14 24 = [.subtree 13 14 24, .subtree 13 154 288, .subtree 13 1694 3192, .subtree 13 18634 35136, .subtree 13 204974 386520, .known 101404485781] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex13, uniformBridgeCoarse1Vertex14, uniformBridgeCoarse1Vertex15, uniformBridgeCoarse1Vertex16, uniformBridgeCoarse1Vertex17]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex19 : valuationStateScore 4 11 98 171 = 73306681930658 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex20 : valuationStateScore 4 11 686 1200 = 12505614442813 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex21 : valuationStateScore 4 11 4802 8403 = 2671457141186 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex22 : valuationStateScore 4 11 33614 58824 = 536632182031 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex23 : valuationStateScore 4 11 235298 411771 = 217531678948 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex24 : valuationStateScore 4 11 1647086 2882400 = 31127112944 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex25 : valuationStateScore 3 7 2 3 = 363549275352663 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 3 7 2 3 = [.subtree 11 2 3, .subtree 11 14 24, .subtree 11 98 171, .subtree 11 686 1200, .subtree 11 4802 8403, .subtree 11 33614 58824, .subtree 11 235298 411771, .subtree 11 1647086 2882400, .known 11644260749] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex7, uniformBridgeCoarse1Vertex18, uniformBridgeCoarse1Vertex19, uniformBridgeCoarse1Vertex20, uniformBridgeCoarse1Vertex21, uniformBridgeCoarse1Vertex22, uniformBridgeCoarse1Vertex23, uniformBridgeCoarse1Vertex24]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex26 : valuationStateScore 9 29 10 18 = 6029389294445 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex27 : valuationStateScore 9 29 230 432 = 7274489174317 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex28 : valuationStateScore 9 29 5290 9954 = 990932071217 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex29 : valuationStateScore 9 29 121670 228960 = 201228075933 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex30 : valuationStateScore 8 23 10 18 = 14506816277871 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 8 23 10 18 = [.subtree 29 10 18, .subtree 29 230 432, .subtree 29 5290 9954, .subtree 29 121670 228960, .known 10777661959] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex26, uniformBridgeCoarse1Vertex27, uniformBridgeCoarse1Vertex28, uniformBridgeCoarse1Vertex29]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex31 : valuationStateScore 8 23 190 360 = 28624361318552 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex32 : valuationStateScore 8 23 3610 6858 = 3239289610344 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex33 : valuationStateScore 8 23 68590 130320 = 401651499504 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex34 : valuationStateScore 8 23 1303210 2476098 = 32529194740 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex35 : valuationStateScore 7 19 10 18 = 46809680740622 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 7 19 10 18 = [.subtree 23 10 18, .subtree 23 190 360, .subtree 23 3610 6858, .subtree 23 68590 130320, .subtree 23 1303210 2476098, .known 5032839611] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex30, uniformBridgeCoarse1Vertex31, uniformBridgeCoarse1Vertex32, uniformBridgeCoarse1Vertex33, uniformBridgeCoarse1Vertex34]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex36 : valuationStateScore 7 19 170 324 = 101719082115020 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex37 : valuationStateScore 7 19 2890 5526 = 8795128070453 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex38 : valuationStateScore 7 19 49130 93960 = 891774465616 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex39 : valuationStateScore 7 19 835210 1597338 = 61300410931 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex40 : valuationStateScore 6 17 10 18 = 158290544068378 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 6 17 10 18 = [.subtree 19 10 18, .subtree 19 170 324, .subtree 19 2890 5526, .subtree 19 49130 93960, .subtree 19 835210 1597338, .known 13578265736] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex35, uniformBridgeCoarse1Vertex36, uniformBridgeCoarse1Vertex37, uniformBridgeCoarse1Vertex38, uniformBridgeCoarse1Vertex39]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex41 : valuationStateScore 6 17 130 252 = 351162683308617 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex42 : valuationStateScore 6 17 1690 3294 = 33306085392984 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex43 : valuationStateScore 6 17 21970 42840 = 2789218210009 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex44 : valuationStateScore 6 17 285610 556938 = 303534378377 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex45 : valuationStateScore 5 13 10 18 = 545908079049950 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 5 13 10 18 = [.subtree 17 10 18, .subtree 17 130 252, .subtree 17 1690 3294, .subtree 17 21970 42840, .subtree 17 285610 556938, .known 56013691585] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex40, uniformBridgeCoarse1Vertex41, uniformBridgeCoarse1Vertex42, uniformBridgeCoarse1Vertex43, uniformBridgeCoarse1Vertex44]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex46 : valuationStateScore 5 13 110 216 = 737174141539643 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex47 : valuationStateScore 5 13 1210 2394 = 80825311161595 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex48 : valuationStateScore 5 13 13310 26352 = 8705489290628 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex49 : valuationStateScore 5 13 146410 289890 = 882754769008 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex50 : valuationStateScore 5 13 1610510 3188808 = 87643549255 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex51 : valuationStateScore 4 11 10 18 = 1373596351197231 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 4 11 10 18 = [.subtree 13 10 18, .subtree 13 110 216, .subtree 13 1210 2394, .subtree 13 13310 26352, .subtree 13 146410 289890, .subtree 13 1610510 3188808, .known 12931837152] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex45, uniformBridgeCoarse1Vertex46, uniformBridgeCoarse1Vertex47, uniformBridgeCoarse1Vertex48, uniformBridgeCoarse1Vertex49, uniformBridgeCoarse1Vertex50]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex52 : valuationStateScore 3 7 10 18 = 5183120178950208 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 3 7 10 18 = [.subtree 11 10 18, .known 3809523827752977] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex51]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex53 : valuationStateScore 3 7 50 93 = 1662262887296213 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex54 : valuationStateScore 3 7 250 468 = 344120729589921 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex55 : valuationStateScore 3 7 1250 2343 = 73205450251340 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex56 : valuationStateScore 3 7 6250 11718 = 15048728344724 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex57 : valuationStateScore 3 7 31250 58593 = 3054927400239 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex58 : valuationStateScore 3 7 156250 292968 = 784878424578 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex59 : valuationStateScore 3 7 781250 1464843 = 169441738046 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex60 : valuationStateScore 2 5 2 3 = 7645401843702100 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 2 5 2 3 = [.subtree 7 2 3, .subtree 7 10 18, .subtree 7 50 93, .subtree 7 250 468, .subtree 7 1250 2343, .subtree 7 6250 11718, .subtree 7 31250 58593, .subtree 7 156250 292968, .subtree 7 781250 1464843, .known 85346354168] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex25, uniformBridgeCoarse1Vertex52, uniformBridgeCoarse1Vertex53, uniformBridgeCoarse1Vertex54, uniformBridgeCoarse1Vertex55, uniformBridgeCoarse1Vertex56, uniformBridgeCoarse1Vertex57, uniformBridgeCoarse1Vertex58, uniformBridgeCoarse1Vertex59]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse1Vertex61 : valuationStateScore 1 3 2 3 = 90978735186801059 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 1 3 2 3 = [.subtree 5 2 3, .known 83333333343098959] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse1Vertex60]
    <;> decide +kernel

private theorem uniformBridgeVertex8403 :
    valuationStateScore 1 3 2 3 = 90978735186801059 := uniformBridgeCoarse1Vertex61

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex1 : valuationStateScore 8 23 4 7 = 12262179480182 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex2 : valuationStateScore 8 23 76 140 = 14712948320032 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex3 : valuationStateScore 8 23 1444 2667 = 1548410995121 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex4 : valuationStateScore 8 23 27436 50680 = 162373633745 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex5 : valuationStateScore 8 23 521284 962927 = 39736149089 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex6 : valuationStateScore 7 19 4 7 = 28727906312593 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 7 19 4 7 = [.subtree 23 4 7, .subtree 23 76 140, .subtree 23 1444 2667, .subtree 23 27436 50680, .subtree 23 521284 962927, .known 2257734424] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex1, uniformBridgeCoarse2Vertex2, uniformBridgeCoarse2Vertex3, uniformBridgeCoarse2Vertex4, uniformBridgeCoarse2Vertex5]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex7 : valuationStateScore 7 19 68 126 = 54353045172663 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex8 : valuationStateScore 7 19 1156 2149 = 4898051940314 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex9 : valuationStateScore 7 19 19652 36540 = 500769548274 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex10 : valuationStateScore 7 19 334084 621187 = 101804369166 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex11 : valuationStateScore 6 17 4 7 = 88595735656670 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 6 17 4 7 = [.subtree 19 4 7, .subtree 19 68 126, .subtree 19 1156 2149, .subtree 19 19652 36540, .subtree 19 334084 621187, .known 14158313660] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex6, uniformBridgeCoarse2Vertex7, uniformBridgeCoarse2Vertex8, uniformBridgeCoarse2Vertex9, uniformBridgeCoarse2Vertex10]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex12 : valuationStateScore 6 17 52 98 = 292321444496061 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex13 : valuationStateScore 6 17 676 1281 = 38066316917472 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex14 : valuationStateScore 6 17 8788 16660 = 3443755619946 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex15 : valuationStateScore 6 17 114244 216587 = 476646512249 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex16 : valuationStateScore 6 17 1485172 2815638 = 39457512309 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex17 : valuationStateScore 5 13 4 7 = 422954168323885 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 5 13 4 7 = [.subtree 17 4 7, .subtree 17 52 98, .subtree 17 676 1281, .subtree 17 8788 16660, .subtree 17 114244 216587, .subtree 17 1485172 2815638, .known 10811609178] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex11, uniformBridgeCoarse2Vertex12, uniformBridgeCoarse2Vertex13, uniformBridgeCoarse2Vertex14, uniformBridgeCoarse2Vertex15, uniformBridgeCoarse2Vertex16]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex18 : valuationStateScore 5 13 44 84 = 1023351882381736 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex19 : valuationStateScore 5 13 484 931 = 115454032169638 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex20 : valuationStateScore 5 13 5324 10248 = 11005809805844 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex21 : valuationStateScore 5 13 58564 112735 = 1318722979531 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex22 : valuationStateScore 5 13 644204 1240092 = 133759069356 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex23 : valuationStateScore 4 11 4 7 = 1574250659959029 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 4 11 4 7 = [.subtree 13 4 7, .subtree 13 44 84, .subtree 13 484 931, .subtree 13 5324 10248, .subtree 13 58564 112735, .subtree 13 644204 1240092, .known 32285229039] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex17, uniformBridgeCoarse2Vertex18, uniformBridgeCoarse2Vertex19, uniformBridgeCoarse2Vertex20, uniformBridgeCoarse2Vertex21, uniformBridgeCoarse2Vertex22]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex24 : valuationStateScore 3 7 4 7 = 11098060201997720 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 3 7 4 7 = [.subtree 11 4 7, .known 9523809542038691] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex23]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex25 : valuationStateScore 2 5 4 7 = 27764726881685221 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 2 5 4 7 = [.subtree 7 4 7, .known 16666666679687501] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex24]
    <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeCoarse2Vertex26 : valuationStateScore 1 3 4 7 = 69431393558117513 := by
  rw [valuationStateScore_children]
  have jobs : valuationNextJobs 1 3 4 7 = [.subtree 5 4 7, .known 41666666676432292] := by decide +kernel
  rw [jobs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, valuationChildScore, Nat.reduceAdd, uniformBridgeCoarse2Vertex25]
    <;> decide +kernel

private theorem uniformBridgeVertex11448 :
    valuationStateScore 1 3 4 7 = 69431393558117513 := uniformBridgeCoarse2Vertex26

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex12741 :
    valuationStateScore 1 3 8 15 = 39847647452858228 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex14847 :
    valuationStateScore 1 3 16 31 = 22049811339434985 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex16546 :
    valuationStateScore 1 3 32 63 = 11728755520408273 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex16784 :
    valuationStateScore 1 3 64 127 = 6203154132536453 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex17488 :
    valuationStateScore 1 3 128 255 = 3242881050084886 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18149 :
    valuationStateScore 1 3 256 511 = 1690209970075009 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18735 :
    valuationStateScore 1 3 512 1023 = 887765368886050 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18815 :
    valuationStateScore 1 3 1024 2047 = 474807046293942 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18816 :
    valuationStateScore 1 3 2048 4095 = 293975963121634 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18817 :
    valuationStateScore 1 3 4096 8191 = 147699079847349 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18818 :
    valuationStateScore 1 3 8192 16383 = 74269619213582 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18819 :
    valuationStateScore 1 3 16384 32767 = 37393243431021 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18820 :
    valuationStateScore 1 3 32768 65535 = 18864217254247 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18821 :
    valuationStateScore 1 3 65536 131071 = 9548646592528 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18822 :
    valuationStateScore 1 3 131072 262143 = 4852923388435 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18823 :
    valuationStateScore 1 3 262144 524287 = 2472645052197 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem uniformBridgeVertex18824 :
    valuationStateScore 1 3 524288 1048575 = 1280883337490 := by decide +kernel

private theorem uniformBridgeArithmeticMap :
    (List.range 20).map (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) = [2363472902541191, 90978735186801059, 69431393558117513, 39847647452858228, 22049811339434985, 11728755520408273, 6203154132536453, 3242881050084886, 1690209970075009, 887765368886050, 474807046293942, 293975963121634, 147699079847349, 74269619213582, 37393243431021, 18864217254247, 9548646592528, 4852923388435, 2472645052197, 1280883337490] := by
  rw [show List.range 20 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] from by decide +kernel]
  have h0 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 0 = 2363472902541191 := uniformBridgeVertex3655
  have h1 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 1 = 90978735186801059 := uniformBridgeVertex8403
  have h2 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 2 = 69431393558117513 := uniformBridgeVertex11448
  have h3 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 3 = 39847647452858228 := uniformBridgeVertex12741
  have h4 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 4 = 22049811339434985 := uniformBridgeVertex14847
  have h5 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 5 = 11728755520408273 := uniformBridgeVertex16546
  have h6 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 6 = 6203154132536453 := uniformBridgeVertex16784
  have h7 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 7 = 3242881050084886 := uniformBridgeVertex17488
  have h8 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 8 = 1690209970075009 := uniformBridgeVertex18149
  have h9 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 9 = 887765368886050 := uniformBridgeVertex18735
  have h10 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 10 = 474807046293942 := uniformBridgeVertex18815
  have h11 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 11 = 293975963121634 := uniformBridgeVertex18816
  have h12 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 12 = 147699079847349 := uniformBridgeVertex18817
  have h13 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 13 = 74269619213582 := uniformBridgeVertex18818
  have h14 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 14 = 37393243431021 := uniformBridgeVertex18819
  have h15 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 15 = 18864217254247 := uniformBridgeVertex18820
  have h16 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 16 = 9548646592528 := uniformBridgeVertex18821
  have h17 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 17 = 4852923388435 := uniformBridgeVertex18822
  have h18 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 18 = 2472645052197 := uniformBridgeVertex18823
  have h19 : (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1)) 19 = 1280883337490 := uniformBridgeVertex18824
  exact congrArg₂ List.cons h0 <|
    congrArg₂ List.cons h1 <|
    congrArg₂ List.cons h2 <|
    congrArg₂ List.cons h3 <|
    congrArg₂ List.cons h4 <|
    congrArg₂ List.cons h5 <|
    congrArg₂ List.cons h6 <|
    congrArg₂ List.cons h7 <|
    congrArg₂ List.cons h8 <|
    congrArg₂ List.cons h9 <|
    congrArg₂ List.cons h10 <|
    congrArg₂ List.cons h11 <|
    congrArg₂ List.cons h12 <|
    congrArg₂ List.cons h13 <|
    congrArg₂ List.cons h14 <|
    congrArg₂ List.cons h15 <|
    congrArg₂ List.cons h16 <|
    congrArg₂ List.cons h17 <|
    congrArg₂ List.cons h18 <|
    congrArg₂ List.cons h19 <|
    rfl

theorem a342100UniformBridgeScore : UniformBridgeScore := by
  unfold UniformBridgeScore
  rw [uniformBridgeArithmeticMap]
  decide +kernel

section

open Finset

private theorem classCount_as_multiples (a p x : ℕ) (ha : 0 < a) :
    classCount a p x = ((Icc 1 x).filter (fun n ↦ abundant n ∧ a ∣ n ∧ roughAtLeast p (n/a))).card := by
  unfold classCount abundantSlice
  refine Finset.card_nbij' (· * a) (· / a) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨⟨Nat.mul_pos hm.1.1 ha, (Nat.le_div_iff_mul_le ha).1 hm.1.2⟩, ?_, dvd_mul_left _ _, ?_⟩
    · simpa only [Nat.mul_comm] using hm.2.2
    · rw [Nat.mul_div_cancel _ ha]
      exact hm.2.1
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have he := Nat.div_mul_cancel hn.2.2.1
    have hpos : 1 ≤ n/a := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero (by omega : n/a ≤ 0)] at he
      omega
    refine ⟨⟨hpos, Nat.div_le_div_right hn.1.2⟩, hn.2.2.2, ?_⟩
    rw [Nat.mul_comm, he]
    exact hn.2.1
  · intro m _
    exact Nat.mul_div_cancel _ ha
  · intro n hn
    exact Nat.div_mul_cancel (Finset.mem_filter.1 hn).2.2.1

private theorem roughAtLeast_two_all (m : ℕ) : roughAtLeast 2 m := by
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).two_le

private theorem roughAtLeast_three_iff {m : ℕ} (hm : m ≠ 0) :
    roughAtLeast 3 m ↔ ¬ 2 ∣ m := by
  constructor
  · intro h hd
    have hb : 2 ∈ m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm).2 ⟨by decide, hd⟩
    have := h 2 hb
    omega
  · intro h p hp
    obtain ⟨hpp, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hm).1 hp
    have := hpp.two_le
    by_contra! hlt
    have hp2 : p = 2 := by omega
    exact h (hp2 ▸ hpd)

private theorem mod_double_eq_iff (n a : ℕ) (ha : 0 < a) :
    n % (2*a) = a ↔ a ∣ n ∧ ¬ 2 ∣ n/a := by
  constructor
  · intro h
    have hn : n = (n/(2*a)*2+1)*a := by
      calc
        n = n%(2*a) + (2*a)*(n/(2*a)) := (Nat.mod_add_div _ _).symm
        _ = (n/(2*a)*2+1)*a := by rw [h]; ring
    constructor
    · rw [hn]
      exact dvd_mul_left _ _
    · have hq : n/a = n/(2*a)*2+1 := by
        conv_lhs => rw [hn]
        exact Nat.mul_div_cancel _ ha
      rw [hq, Nat.dvd_iff_mod_eq_zero]
      omega
  · rintro ⟨hd, hodd⟩
    have hq : n/a%2 = 1 := by rw [Nat.dvd_iff_mod_eq_zero] at hodd; omega
    have hn : n = a + (n/a/2)*(2*a) := by
      calc
        n = n/a*a := (Nat.div_mul_cancel hd).symm
        _ = (n/a%2 + 2*(n/a/2))*a := by rw [Nat.mod_add_div]
        _ = a+(n/a/2)*(2*a) := by rw [hq]; ring
    conv_lhs => rw [hn]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : a < 2*a)]

private theorem classCount_exact_two_power (a x : ℕ) (ha : 0 < a) :
    classCount a 3 x = ((Icc 1 x).filter (fun n ↦ abundant n ∧ n % (2*a) = a)).card := by
  rw [classCount_as_multiples _ _ _ ha]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hb, hd, hc⟩
    have hq : 0 < n/a := Nat.div_pos (Nat.le_of_dvd hn.1 hd) ha
    exact ⟨hn, hb, (mod_double_eq_iff n a ha).2 ⟨hd, (roughAtLeast_three_iff hq.ne').1 hc⟩⟩
  · rintro ⟨hn, hb, hr⟩
    obtain ⟨hd, hc⟩ := (mod_double_eq_iff n a ha).1 hr
    have hq : 0 < n/a := Nat.div_pos (Nat.le_of_dvd hn.1 hd) ha
    exact ⟨hn, hb, hd, (roughAtLeast_three_iff hq.ne').2 hc⟩

private theorem classCount_all_multiples (a x : ℕ) (ha : 0 < a) :
    classCount a 2 x = ((Icc 1 x).filter (fun n ↦ abundant n ∧ n % a = 0)).card := by
  rw [classCount_as_multiples _ _ _ ha]
  congr 1
  ext n
  simp [roughAtLeast_two_all, Nat.dvd_iff_mod_eq_zero]

end


private theorem valuationUniformCount (a sigma x : ℕ)
    (ha : 0 < a) (hsm : smoothBelow 3 a) (hσ : divisorSum a = sigma) (hx : mainStart ≤ x) :
    momentScale*classCount a 3 x ≤ x*valuationStateScore 1 3 a sigma := by
  have hstart : 0 < mainStart := by decide
  have hparams : mainParams = roundedClassParams momentRows80000 80000 mainStart 2000000 (momentScale/40000) :=
    fastRoundedParams_eq _ _ _ _ _
  have hr (a p : ℕ) : momentScale*classCount a p x ≤ x*mainParams.rich a p := by
    rw [hparams]
    exact bestUniformRate_valid a p x mainStart hstart hx
  have he (a p sigma : ℕ) (ha : 0 < a) (hsm : smoothBelow p a) (hσ : divisorSum a = sigma) :
      momentScale*classCount a p x ≤ x*mainParams.deficient a p sigma := by
    rw [hparams]
    change _ ≤ x * min _ _
    rw [← Nat.mul_min_mul_left]
    exact le_min (bestUniformRate_valid a p x mainStart hstart hx)
      (exactProbability_valid momentRows80000 80000 a p sigma x momentRows80000_valid (by decide) ha hsm hσ)
  have ht (a p sigma e : ℕ) (ha : 0 < a) (hp : p.Prime) (hsm : smoothBelow p a)
      (hσ : divisorSum a = sigma) : momentScale*classCount (a*p^e) p x ≤ x*mainParams.remainder a p sigma e := by
    rw [hparams]
    change _ ≤ x * min _ _
    rw [← Nat.mul_min_mul_left]
    exact le_min (bestUniformRate_valid (a*p^e) p x mainStart hstart hx)
      (saturatedProbability_valid momentRows80000 80000 a p sigma e x momentRows80000_valid
        (by decide) ha hp hsm hσ)
  have hall : ((3::valuationPrimes.drop 1).all (fun p ↦ decide (p ≤ 80000))) = true := by decide +kernel
  have hcap (p : ℕ) (hp : p ∈ 3::valuationPrimes.drop 1) : p ≤ 80000 :=
    of_decide_eq_true (List.all_eq_true.1 hall p hp)
  have hvalues : mainLines = roughWheels.map (Wheel.line mainStart) := envelope_lines_at_trillion
  have h₁ := groupedCoverClasses_valid momentRows80000 mainParams (width := 2) (by decide : 0 < 80000) hstart hx
    momentRows80000_valid hr he ht valuationSchedule_chain hcap a sigma ha hsm hσ
  rw [← hvalues] at h₁
  have hs : (3::valuationPrimes.drop 1) <:+ (2::valuationPrimes) := List.suffix_cons 2 valuationPrimes
  have h₂ := groupedCoverClasses_le_envelope momentRows80000 mainParams mainLines rfl 80000 2
    valuationGroups (2::valuationPrimes) valuationPlanChecked (valuationPrimes.drop 1) 3 a sigma hs
  exact h₁.trans (Nat.mul_le_mul_left x h₂)


private theorem classCount_two_partition (a x length : ℕ) :
    classCount a 2 x = ((List.range length).map (fun e ↦ classCount (a*2^e) 3 x)).sum +
      classCount (a*2^length) 2 x := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, ih]
    rw [classCount_split Nat.prime_two (a*2^length) x]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, pow_succ, Nat.mul_assoc, Nat.add_assoc]

private theorem sumClassRates (a x : ℕ) (rate : ℕ → ℕ) (exponents : List ℕ)
    (hcount : ∀ e ∈ exponents, momentScale * classCount (a*2^e) 3 x ≤ x*rate e) :
    momentScale * (exponents.map (fun e ↦ classCount (a*2^e) 3 x)).sum ≤ x*(exponents.map rate).sum := by
  induction exponents with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (hcount e List.mem_cons_self)
      (ih (fun k hk ↦ hcount k (List.mem_cons_of_mem _ hk)))

private theorem geometric_two_succ (n : ℕ) : geometric 2 n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [geometric, pow_succ, ← ih]
    omega

private theorem divisorSum_power_two (n : ℕ) : divisorSum (2^n) = 2 * 2^n - 1 := by
  have h := divisorSum_mul_prime_pow (a := 1) (by decide) Nat.prime_two
    (by simp [smoothBelow]) n
  have hg := geometric_two_succ (n+1)
  rw [pow_succ] at hg
  have hone : divisorSum 1 = 1 := by
    rw [divisorSum_eq _ (by decide)]
    simp
  simp only [one_mul, hone] at h
  omega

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

private theorem uniformBridgePowerCount (x e : ℕ) (hx : mainStart ≤ x) :
    momentScale * classCount (2^e) 3 x ≤ x * valuationStateScore 1 3 (2^e) (2 * 2^e - 1) := by
  refine valuationUniformCount _ _ x (pow_pos (by decide) e) ?_ (divisorSum_power_two e) hx
  intro p hp
  cases e with
  | zero => simp at hp
  | succ e =>
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) Nat.prime_two, Finset.mem_singleton] at hp
    omega

private def UniformBridgeStatement : Prop := ∀ n : ℕ, mainStart ≤ n →
  OMA.S_oeis_a342100.rho n ≤ OMA.S_oeis_a342100.rho 7254

private theorem uniformBridgeDensityOfScore (score : UniformBridgeScore) : UniformBridgeStatement := by
  intro x hx
  have root : classCount 1 2 x = count x := by simpa [classCount] using root_count x
  have parts := classCount_two_partition 1 x 20
  simp only [one_mul] at parts
  have head := sumClassRates 1 x (fun e ↦ valuationStateScore 1 3 (2^e) (2 * 2^e - 1))
    (List.range 20) (fun e _ ↦ by simpa only [one_mul] using uniformBridgePowerCount x e hx)
  simp only [one_mul] at head
  have tail := classCount_triv (2^20) 2 x (by decide)
  have hcount : momentScale * count x ≤ x * 249489944423592479 := by
    unfold UniformBridgeScore at score
    rw [← root, parts, ← score]
    simp only [Nat.mul_add]
    exact Nat.add_le_add head tail
  exact rho_le_of_total_bound (Nat.lt_of_lt_of_le (by decide : 0 < mainStart) hx) hcount (by decide +kernel)

end AbundantRecords

theorem OMA.solution : OMA.R_oeis_a342100_R2_H3_R1.H4 := by
  intro n hn _
  exact AbundantRecords.uniformBridgeDensityOfScore AbundantRecords.a342100UniformBridgeScore n
    (show AbundantRecords.mainStart ≤ n from by
      change 51200000000 ≤ n
      omega)
