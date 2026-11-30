import OMAStatements.S_mo_509100

open Filter Finset
open scoped Topology

namespace OMA.SignedRatios

/-!
Use four consecutive ratios with a common magnitude and signs `+,+,-,-`.
The squared magnitudes traverse increasingly fine grids. Within each group,
the one-step fractional parts are the square root and its reflection, each
with multiplicity two. The two-step products have magnitudes equal to the
squared magnitude except for the product crossing into the next group.
Within a grid, that exceptional magnitude lies between neighboring points.
This bounds the counting error per grid independently of its length.
-/

open Classical in
private noncomputable def weight (p : Prop) : ℝ := if p then 1 else 0

private theorem weight_nonneg (p : Prop) : 0 ≤ weight p := by
  classical
  unfold weight
  split <;> norm_num

private theorem weight_le_one (p : Prop) : weight p ≤ 1 := by
  classical
  unfold weight
  split <;> norm_num

private theorem weight_mono {p q : Prop} (h : p → q) : weight p ≤ weight q := by
  classical
  by_cases hp : p
  · simp [weight, hp, h hp]
  · simpa [weight, hp] using weight_nonneg q

private theorem real_count_range (n : ℕ) {p : ℕ → Prop} [DecidablePred p] :
    (∑ i ∈ range n, weight (p i)) = ↑((range n).filter p).card := by
  classical
  calc
    _ = ∑ i ∈ (range n).filter p, (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : p i <;> simp [weight, hi]
    _ = _ := by simp

private noncomputable def mesh (len j : ℕ) : ℝ := ((j : ℝ) + 1) / ((len : ℝ) + 1)

private theorem mesh_pos (len j : ℕ) : 0 < mesh len j := by
  unfold mesh
  positivity

private theorem mesh_lt_one {len j : ℕ} (h : j < len) : mesh len j < 1 := by
  have hj : (j : ℝ) < len := by exact_mod_cast h
  rw [mesh, div_lt_one (by positivity)]
  linarith

private theorem mesh_mono (len : ℕ) : StrictMono (mesh len) := by
  intro j k hj
  have hjr : (j : ℝ) < k := by exact_mod_cast hj
  unfold mesh
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)

private theorem mesh_left (len : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |(∑ j ∈ range len, weight (mesh len j < a)) - (len : ℝ) * a| ≤ 1 := by
  classical
  let t := ((len : ℝ) + 1) * a - 1
  have ht : t ≤ len := by
    dsimp [t]
    nlinarith
  have hceil : ⌈t⌉₊ ≤ len := Nat.ceil_le.mpr ht
  have hcount : (range len).filter (fun j => mesh len j < a) = range ⌈t⌉₊ := by
    ext j
    rw [mem_filter, mem_range, mem_range, Nat.lt_ceil]
    have hj : mesh len j < a ↔ (j : ℝ) < t := by
      rw [mesh, div_lt_iff₀ (by positivity)]
      dsimp [t]
      constructor <;> intro h <;> linarith
    rw [hj]
    exact and_iff_right_of_imp fun h => lt_of_lt_of_le (Nat.lt_ceil.mpr h) hceil
  rw [real_count_range, hcount, card_range, abs_le]
  have hlo : t ≤ (⌈t⌉₊ : ℕ) := Nat.le_ceil t
  by_cases htn : t < 0
  · have hzero : ⌈t⌉₊ = 0 := Nat.ceil_eq_zero.mpr htn.le
    dsimp [t] at htn
    simp only [hzero, Nat.cast_zero, zero_sub]
    constructor <;> nlinarith
  · have hup : (⌈t⌉₊ : ℕ) < t + 1 := Nat.ceil_lt_add_one (le_of_not_gt htn)
    dsimp [t] at hlo hup
    constructor <;> linarith

private theorem mesh_right (len : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |(∑ j ∈ range len, weight (a < mesh len j)) - (len : ℝ) * (1 - a)| ≤ 2 := by
  classical
  have heq : (∑ j ∈ range len, weight (mesh len j = a)) ≤ 1 := by
    rw [real_count_range]
    have hc : ((range len).filter (fun j => mesh len j = a)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have hi' : mesh len i = a := (mem_filter.mp hi).2
      have hj' : mesh len j = a := (mem_filter.mp hj).2
      exact (mesh_mono len).injective (hi'.trans hj'.symm)
    exact_mod_cast hc
  have hnon : 0 ≤ ∑ j ∈ range len, weight (mesh len j = a) :=
    sum_nonneg fun j _ => weight_nonneg _
  have hall : ∑ j ∈ range len, (weight (mesh len j < a) +
      weight (mesh len j = a) + weight (a < mesh len j)) = (len : ℝ) := by
    calc
      _ = ∑ j ∈ range len, (1 : ℝ) := by
        apply sum_congr rfl
        intro j _
        rcases lt_trichotomy (mesh len j) a with h | h | h
        · simp [weight, h, ne_of_lt h, lt_asymm h]
        · simp [weight, h]
        · simp [weight, h, ne_of_gt h, lt_asymm h]
      _ = _ := by simp
  simp only [sum_add_distrib] at hall
  have hleft := abs_le.mp (mesh_left len a ha ha')
  rw [abs_le]
  constructor <;> linarith

private theorem layer_average (h : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ h i) (h₁ : ∀ i, h i ≤ 1)
    {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hC : 0 ≤ C)
    (hlayer : ∀ k : ℕ,
      |(∑ j ∈ range (4 * (2 * k + 1)), h (4 * k ^ 2 + j)) -
        ((4 * (2 * k + 1) : ℕ) : ℝ) * a| ≤ C) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, h i) / N) atTop (𝓝 a) := by
  let E := fun N : ℕ => (∑ i ∈ range N, h i) - (N : ℝ) * a
  have hadd (m n : ℕ) : E (m + n) = E m + ((∑ j ∈ range n, h (m + j)) - (n : ℝ) * a) := by
    simp only [E, Finset.sum_range_add, Nat.cast_add]
    ring
  have hb (k : ℕ) : |E (4 * k ^ 2)| ≤ C * (k : ℝ) := by
    induction k with
    | zero => simp [E]
    | succ k ih =>
      have hstep : 4 * (k + 1) ^ 2 = 4 * k ^ 2 + 4 * (2 * k + 1) := by ring
      rw [hstep, hadd, Nat.cast_add, Nat.cast_one]
      have hh := (abs_add_le (E (4 * k ^ 2))
        ((∑ j ∈ range (4 * (2 * k + 1)), h (4 * k ^ 2 + j)) -
          ((4 * (2 * k + 1) : ℕ) : ℝ) * a)).trans (add_le_add ih (hlayer k))
      linarith
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((C + 12) / ε + 1)
  refine ⟨4 * K ^ 2, ?_⟩
  intro N hN
  let k := (N / 4).sqrt
  have hle : 4 * k ^ 2 ≤ N := by
    have h := Nat.sqrt_le' (N / 4)
    have hmul := Nat.mul_le_mul_left 4 h
    have hdiv : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
    exact hmul.trans hdiv
  have hlt : N < 4 * (k + 1) ^ 2 := by
    have h : N / 4 < (k + 1) ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have hKn : K ≤ k := by
    apply Nat.le_sqrt'.mpr
    omega
  have hK₀ : 0 < K := by
    have hx : 0 ≤ (C + 12) / ε := div_nonneg (by positivity) hε.le
    have hk : 0 < (K : ℝ) := by linarith
    exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hK₀.trans_le hKn
  have hN₀ : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by exact (by positivity : 0 < 4 * K ^ 2).trans_le hN)
  let d := N - 4 * k ^ 2
  have hd : 4 * k ^ 2 + d = N := Nat.add_sub_of_le hle
  have hdlen : d ≤ 4 * (2 * k + 1) := by
    have hh : 4 * (k + 1) ^ 2 = 4 * k ^ 2 + 4 * (2 * k + 1) := by ring
    omega
  have hd' : (d : ℝ) ≤ 12 * k := by
    have hd'' : (d : ℝ) ≤ (4 * (2 * k + 1) : ℕ) := by exact_mod_cast hdlen
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hK₀.trans_le hKn
    push_cast at hd''
    linarith
  have hrem : |(∑ j ∈ range d, h (4 * k ^ 2 + j)) - (d : ℝ) * a| ≤ (d : ℝ) := by
    have hlow : 0 ≤ ∑ j ∈ range d, h (4 * k ^ 2 + j) := sum_nonneg fun _ _ => h₀ _
    have hhigh : (∑ j ∈ range d, h (4 * k ^ 2 + j)) ≤ (d : ℝ) := by
      calc
        _ ≤ ∑ j ∈ range d, (1 : ℝ) := sum_le_sum fun _ _ => h₁ _
        _ = _ := by simp
    have hnon : 0 ≤ (d : ℝ) * a := by positivity
    have hau : (d : ℝ) * a ≤ d := mul_le_of_le_one_right (Nat.cast_nonneg _) ha'
    rw [abs_le]
    constructor <;> linarith
  have herr : |E N| ≤ (C + 12) * (k : ℝ) := by
    rw [← hd, hadd]
    -- The two pieces are a union of full layers and the remaining initial segment.
    have hh := (abs_add_le (E (4 * k ^ 2))
      ((∑ j ∈ range d, h (4 * k ^ 2 + j)) - (d : ℝ) * a)).trans
      (add_le_add (hb k) (hrem.trans hd'))
    linarith
  have hK' : (K : ℝ) ≤ k := by exact_mod_cast hKn
  have hsmall : C + 12 < ε * k := by
    have hh : (C + 12) / ε < (k : ℝ) := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hh
  have hnge : (k : ℝ) ^ 2 ≤ N := by
    have hh : (4 : ℝ) * (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hle
    linarith [sq_nonneg (k : ℝ)]
  have herr' : |E N| < ε * N :=
    herr.trans_lt ((mul_lt_mul_of_pos_right hsmall hk₀).trans_le (by
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_left hnge hε.le))
  rw [Real.dist_eq]
  change |(∑ i ∈ range N, h i) / (N : ℝ) - a| < ε
  have hquot : (∑ i ∈ range N, h i) / (N : ℝ) - a = E N / (N : ℝ) := by
    dsimp [E]
    field_simp
  rw [hquot, abs_div, abs_of_pos hN₀, div_lt_iff₀ hN₀]
  exact herr'

private noncomputable def sample (n : ℕ) : ℝ :=
  mesh (2 * n.sqrt + 1) (n - n.sqrt ^ 2)

private theorem sample_mesh {k j : ℕ} (hj : j < 2 * k + 1) :
    sample (k ^ 2 + j) = mesh (2 * k + 1) j := by
  have hroot : (k ^ 2 + j).sqrt = k := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.sqrt_lt'.mpr
      change k ^ 2 + j < (k + 1) ^ 2
      have hstep : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      omega
    · exact Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
  simp [sample, hroot]

private theorem sample_pos (n : ℕ) : 0 < sample n := mesh_pos ..

private theorem sample_lt_one (n : ℕ) : sample n < 1 := by
  apply mesh_lt_one
  have h := Nat.lt_succ_sqrt' n
  have hstep : (n.sqrt + 1) ^ 2 = n.sqrt ^ 2 + (2 * n.sqrt + 1) := by ring
  simp only [Nat.succ_eq_add_one, hstep] at h
  omega

private noncomputable def magnitude (k : ℕ) : ℝ := Real.sqrt (sample k)

private theorem magnitude_pos (n : ℕ) : 0 < magnitude n :=
  Real.sqrt_pos.2 (sample_pos n)

private theorem magnitude_lt_one (n : ℕ) : magnitude n < 1 := by
  simpa [magnitude] using Real.sqrt_lt_sqrt (sample_pos n).le (sample_lt_one n)

private theorem magnitude_sq (n : ℕ) : magnitude n ^ 2 = sample n :=
  Real.sq_sqrt (sample_pos n).le

private noncomputable def ratio (n : ℕ) : ℝ :=
  if n % 4 < 2 then magnitude (n / 4) else -magnitude (n / 4)

private theorem ratio_ne_zero (n : ℕ) : ratio n ≠ 0 := by
  by_cases h : n % 4 < 2
  · simp [ratio, h, (magnitude_pos _).ne']
  · simp [ratio, h, (magnitude_pos _).ne']

private theorem ratio_abs (n : ℕ) : |ratio n| ≤ 1 := by
  by_cases h : n % 4 < 2 <;>
    simpa [ratio, h, abs_of_pos (magnitude_pos _)] using (magnitude_lt_one (n / 4)).le

private theorem ratio_four (n r : ℕ) (hr : r < 4) :
    ratio (4 * n + r) = if r < 2 then magnitude n else -magnitude n := by
  have hd : (4 * n + r) / 4 = n := by omega
  have hm : (4 * n + r) % 4 = r := by omega
  rw [ratio, hm, hd]

private theorem fract_pos_lt_one {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    Int.fract z = z := by
  have hf : ⌊z⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using ⟨hz.le, hz'⟩)
  simp [Int.fract, hf]

private theorem fract_neg_pos_lt_one {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    Int.fract (-z) = 1 - z := by
  have hf : ⌊-z⌋ = -1 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  simp [Int.fract, hf]
  ring

private theorem sum_range_four (h : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ range (4 * m), h n) =
      ∑ j ∈ range m, (h (4 * j) + h (4 * j + 1) + h (4 * j + 2) + h (4 * j + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    norm_num [Finset.sum_range_succ]

private theorem magnitude_left (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    magnitude n < a ↔ sample n < a ^ 2 := by
  rw [← magnitude_sq]
  exact ⟨fun h => by nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (magnitude_pos n) ha)],
    fun h => by
      by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (magnitude_pos n).le ha)]⟩

private theorem magnitude_right (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a < magnitude n ↔ a ^ 2 < sample n := by
  rw [← magnitude_sq]
  exact ⟨fun h => by nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (magnitude_pos n) ha)],
    fun h => by
      by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (magnitude_pos n).le ha)]⟩

private theorem layer_four (f : ℕ → ℝ) (k L : ℕ) :
    (∑ j ∈ range (4 * L), f (4 * k ^ 2 + j)) =
      ∑ j ∈ range L, (f (4 * (k ^ 2 + j)) + f (4 * (k ^ 2 + j) + 1) +
        f (4 * (k ^ 2 + j) + 2) + f (4 * (k ^ 2 + j) + 3)) := by
  rw [sum_range_four]
  simp only [Nat.mul_add, Nat.add_assoc]

private theorem single_count (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let f := fun i => weight (Int.fract (ratio i) < a)
    f (4 * n) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3) =
      2 * weight (sample n < a ^ 2) + 2 * weight ((1 - a) ^ 2 < sample n) := by
  dsimp
  rw [show ratio (4 * n) = magnitude n by
        simpa using ratio_four n 0 (by decide),
      show ratio (4 * n + 1) = magnitude n by
        simpa using ratio_four n 1 (by decide),
      show ratio (4 * n + 2) = -magnitude n by
        simpa using ratio_four n 2 (by decide),
      show ratio (4 * n + 3) = -magnitude n by
        simpa using ratio_four n 3 (by decide)]
  rw [fract_pos_lt_one (magnitude_pos n) (magnitude_lt_one n),
    fract_neg_pos_lt_one (magnitude_pos n) (magnitude_lt_one n),
    magnitude_left n ha,
    show (1 - magnitude n < a) ↔ (1 - a < magnitude n) by constructor <;> intro h <;> linarith,
    magnitude_right n (sub_nonneg.mpr ha')]
  ring

private theorem ratio_single_uniform : OMA.S_mo_509100.uniformModOne ratio := by
  intro a ha ha'
  change Tendsto (fun N : ℕ => (∑ i ∈ range N, weight (Int.fract (ratio i) < a)) / N) atTop (𝓝 a)
  apply layer_average _ (fun _ => weight_nonneg _) (fun _ => weight_le_one _)
    ha ha' (C := 6) (by norm_num)
  intro k
  rw [layer_four (fun i => weight (Int.fract (ratio i) < a))]
  simp_rw [single_count _ ha ha']
  have hm : ∀ j ∈ range (2 * k + 1), sample (k ^ 2 + j) = mesh (2 * k + 1) j :=
    fun _ hj => sample_mesh (mem_range.mp hj)
  have hp : 0 ≤ a ^ 2 := sq_nonneg _
  have hp' : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hq : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
  have hq' : (1 - a) ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hleft := abs_le.mp (mesh_left (2 * k + 1) (a ^ 2) hp hp')
  have hright := abs_le.mp (mesh_right (2 * k + 1) ((1 - a) ^ 2) hq hq')
  have hs :
      (∑ j ∈ range (2 * k + 1), (2 * weight (sample (k ^ 2 + j) < a ^ 2) +
         2 * weight ((1 - a) ^ 2 < sample (k ^ 2 + j)))) =
       2 * (∑ j ∈ range (2 * k + 1), weight (mesh (2 * k + 1) j < a ^ 2)) +
       2 * (∑ j ∈ range (2 * k + 1), weight ((1 - a) ^ 2 < mesh (2 * k + 1) j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl (fun j hj => by rw [hm j hj])
  rw [hs, Nat.cast_mul, abs_le]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith [hleft.1, hleft.2, hright.1, hright.2,
    show (4 : ℝ) * (↑(2 * k + 1 : ℕ) : ℝ) * a =
      2 * ↑(2 * k + 1 : ℕ) * a ^ 2 +
        2 * ↑(2 * k + 1 : ℕ) * (1 - (1 - a) ^ 2) by ring]

private noncomputable def cross (n : ℕ) : ℝ := magnitude n * magnitude (n + 1)

private theorem cross_pos (n : ℕ) : 0 < cross n :=
  mul_pos (magnitude_pos n) (magnitude_pos (n + 1))

private theorem cross_lt_one (n : ℕ) : cross n < 1 := by
  unfold cross
  nlinarith [mul_pos (magnitude_pos n) (sub_pos.mpr (magnitude_lt_one (n + 1))),
    magnitude_lt_one n]

private theorem cross_between {m : ℕ} (hmono : sample m ≤ sample (m + 1)) :
    sample m ≤ cross m ∧ cross m ≤ sample (m + 1) := by
  have hle : magnitude m ≤ magnitude (m + 1) := Real.sqrt_le_sqrt hmono
  unfold cross
  rw [← magnitude_sq m, ← magnitude_sq (m + 1)]
  constructor
  · nlinarith [mul_nonneg (magnitude_pos m).le (sub_nonneg.mpr hle)]
  · nlinarith [mul_nonneg (magnitude_pos (m + 1)).le (sub_nonneg.mpr hle)]

private theorem double_count (n : ℕ) (a : ℝ) :
    let f := fun i => weight (Int.fract (ratio i * ratio (i + 1)) < a)
    f (4 * n) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3) =
      2 * weight (sample n < a) + weight (1 - a < sample n) + weight (1 - a < cross n) := by
  dsimp
  have hr0 : ratio (4 * n) = magnitude n := by
    simpa using ratio_four n 0 (by decide)
  have hr1 : ratio (4 * n + 1) = magnitude n := by
    simpa using ratio_four n 1 (by decide)
  have hr2 : ratio (4 * n + 2) = -magnitude n := by
    simpa using ratio_four n 2 (by decide)
  have hr3 : ratio (4 * n + 3) = -magnitude n := by
    simpa using ratio_four n 3 (by decide)
  have hr4 : ratio (4 * (n + 1)) = magnitude (n + 1) := by
    simpa using ratio_four (n + 1) 0 (by decide)
  have he1 : 4 * n + 1 + 1 = 4 * n + 2 := by omega
  have he2 : 4 * n + 2 + 1 = 4 * n + 3 := by omega
  have he3 : 4 * n + 3 + 1 = 4 * (n + 1) := by omega
  rw [he1, he2, he3, hr0, hr1, hr2, hr3, hr4, mul_neg, neg_mul_neg, neg_mul,
    ← pow_two, magnitude_sq n, ← cross]
  rw [fract_pos_lt_one (sample_pos n) (sample_lt_one n),
    fract_neg_pos_lt_one (sample_pos n) (sample_lt_one n),
    fract_neg_pos_lt_one (cross_pos n) (cross_lt_one n)]
  rw [show (1 - sample n < a) ↔ (1 - a < sample n) by constructor <;> intro h <;> linarith,
    show (1 - cross n < a) ↔ (1 - a < cross n) by constructor <;> intro h <;> linarith]
  ring

private theorem sum_shift_error (m : ℕ) (v w : ℕ → ℝ)
    (v₀ : ∀ j, 0 ≤ v j) (v₁ : ∀ j, v j ≤ 1)
    (w₀ : ∀ j, 0 ≤ w j) (w₁ : ∀ j, w j ≤ 1)
    (h : ∀ j < m, w j ≤ v j ∧ v j ≤ w (j + 1)) :
    |(∑ j ∈ range (m + 1), v j) - ∑ j ∈ range (m + 1), w j| ≤ 1 := by
  have hlo : (∑ j ∈ range m, w j) ≤ ∑ j ∈ range m, v j :=
    sum_le_sum fun j hj => (h j (mem_range.mp hj)).1
  have hup : (∑ j ∈ range m, v j) ≤ ∑ j ∈ range m, w (j + 1) :=
    sum_le_sum fun j hj => (h j (mem_range.mp hj)).2
  rw [abs_le]
  constructor
  · rw [Finset.sum_range_succ v, Finset.sum_range_succ w]
    linarith [v₀ m, w₁ m]
  · rw [Finset.sum_range_succ v, Finset.sum_range_succ' w]
    linarith [v₁ m, w₀ 0]

private theorem cross_mesh_error (k : ℕ) (a : ℝ) :
    |(∑ j ∈ range (2 * k + 1), weight (a < cross (k ^ 2 + j))) -
      (∑ j ∈ range (2 * k + 1), weight (a < mesh (2 * k + 1) j))| ≤ 1 := by
  apply sum_shift_error (2 * k) _ _ (fun _ => weight_nonneg _) (fun _ => weight_le_one _)
    (fun _ => weight_nonneg _) (fun _ => weight_le_one _)
  intro j hj
  have h₁ := sample_mesh (k := k) (j := j) (by omega)
  have h₂ := sample_mesh (k := k) (j := j + 1) (by omega)
  have hstep : k ^ 2 + j + 1 = k ^ 2 + (j + 1) := by omega
  have hs : sample (k ^ 2 + j) ≤ sample (k ^ 2 + j + 1) := by
    rw [hstep, h₁, h₂]
    exact ((mesh_mono _) (Nat.lt_succ_self j)).le
  obtain ⟨hlo, hup⟩ := cross_between hs
  rw [h₁] at hlo
  rw [hstep, h₂] at hup
  exact ⟨weight_mono (fun h => h.trans_le hlo), weight_mono (fun h => h.trans_le hup)⟩

private theorem ratio_double_uniform :
    OMA.S_mo_509100.uniformModOne (fun n => ratio n * ratio (n + 1)) := by
  intro a ha ha'
  let h := fun i => weight (Int.fract (ratio i * ratio (i + 1)) < a)
  change Tendsto (fun N : ℕ => (∑ i ∈ range N, h i) / N) atTop (𝓝 a)
  apply layer_average h (fun _ => weight_nonneg _) (fun _ => weight_le_one _)
    ha ha' (C := 7) (by norm_num)
  intro k
  rw [layer_four h]
  simp only [h]
  simp_rw [double_count]
  have hm : ∀ j ∈ range (2 * k + 1), sample (k ^ 2 + j) = mesh (2 * k + 1) j :=
    fun _ hj => sample_mesh (mem_range.mp hj)
  let L := 2 * k + 1
  have hleft := abs_le.mp (mesh_left L a ha ha')
  have hright := abs_le.mp (mesh_right L (1 - a) (by linarith) (by linarith))
  have hcross := abs_le.mp (cross_mesh_error k (1 - a))
  have hs :
      (∑ j ∈ range L, (2 * weight (sample (k ^ 2 + j) < a) +
         weight (1 - a < sample (k ^ 2 + j)) + weight (1 - a < cross (k ^ 2 + j)))) =
       2 * (∑ j ∈ range L, weight (mesh L j < a)) +
       (∑ j ∈ range L, weight (1 - a < mesh L j)) +
       (∑ j ∈ range L, weight (1 - a < cross (k ^ 2 + j))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl (fun j hj => by rw [hm j hj])
  change |(∑ j ∈ range L, _) - ((4 * L : ℕ) : ℝ) * a| ≤ 7
  rw [hs, Nat.cast_mul, abs_le]
  norm_num only [Nat.cast_ofNat]
  change _ ≤ _ ∧ _ ≤ _ at hcross
  simp only [sub_sub_cancel] at hright
  change -(1 : ℝ) ≤ ((∑ j ∈ range L, weight (1 - a < cross (k ^ 2 + j))) -
    ∑ j ∈ range L, weight (1 - a < mesh L j)) ∧ _ at hcross
  constructor <;> linarith [hleft.1, hleft.2, hright.1, hright.2, hcross.1, hcross.2]

private noncomputable def values : ℕ → ℝ
  | 0 => 1
  | n + 1 => ratio n * values n

private theorem values_ne_zero (n : ℕ) : values n ≠ 0 := by
  induction n with
  | zero => simp [values]
  | succ n ih => exact mul_ne_zero (ratio_ne_zero n) ih

private theorem values_ratio (n : ℕ) : values (n + 1) / values n = ratio n := by
  rw [values, mul_div_cancel_right₀ _ (values_ne_zero n)]

private theorem values_double (n : ℕ) : values (n + 2) / values n = ratio n * ratio (n + 1) := by
  change (ratio (n + 1) * (ratio n * values n)) / values n = _
  rw [← mul_assoc, mul_div_cancel_right₀ _ (values_ne_zero n), mul_comm]

theorem bounded_equidistribution :
    ∃ x : ℕ → ℝ, (∀ n, x n ≠ 0) ∧
      (∃ B : ℝ, ∀ n, |x (n + 1) / x n| ≤ B) ∧
      OMA.S_mo_509100.uniformModOne (fun n => x (n + 1) / x n) ∧
      OMA.S_mo_509100.uniformModOne (fun n => x (n + 2) / x n) := by
  refine ⟨values, values_ne_zero, ⟨1, fun n => values_ratio n ▸ ratio_abs n⟩, ?_, ?_⟩
  · simpa only [values_ratio] using ratio_single_uniform
  · simpa only [values_double] using ratio_double_uniform

end OMA.SignedRatios

theorem OMA.solution : type_of% @OMA.S_mo_509100.main :=
  OMA.SignedRatios.bounded_equidistribution
