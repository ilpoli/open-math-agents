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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem at7254 : newRecord 7254 (scan 7253) = true ∧
    (scan 7254).bestAt = 7254 ∧ (scan 7254).bestCount = 1810 ∧
    (scan 7254).records = 115 := by decide +kernel

theorem bounded_records : record 7254 ∧ count 7254 = 1810 ∧ (pastRecords 7254).card = 115 := by
  have bestCount := (scan_correct 7254).best_count_eq
  rw [at7254.2.1, at7254.2.2.1] at bestCount
  exact ⟨(ratio_reaches_iff (n := 7253) (by decide) (scan_correct 7253)).1 at7254.1,
    bestCount.symm, (scan_correct 7254).records_eq.symm.trans at7254.2.2.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem at10000 : (scan 10000).bestAt = 7254 := by decide +kernel

private theorem record_iff_registered (n : ℕ) :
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

open Finset

theorem OMA.solution : OMA.R_oeis_a342100_R2.H1 := by
  obtain ⟨hlast, _, hcard, hscan⟩ := AbundantRecords.bounded_registered_records
  refine ⟨hlast, ?_, fun n hn ↦ hscan n (by omega)⟩
  classical
  let rs := OMA.S_oeis_a342100.records
  let indices := (Finset.Icc 1 7254).filter (· ∈ rs)
  have heq : rs ∩ Set.Icc 1 7254 = (indices : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, indices, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hr, hlo, hhi⟩ ↦ ⟨⟨hlo, hhi⟩, hr⟩,
      fun ⟨⟨hlo, hhi⟩, hr⟩ ↦ ⟨hr, hlo, hhi⟩⟩
  change (rs ∩ Set.Icc 1 7254).ncard = 115
  rw [heq, Set.ncard_coe_finset]
  exact hcard

