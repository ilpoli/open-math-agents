import OMAStatements.S_oeis_a131450

/-!
# Odd and total first-arrival layers of the shortcut Collatz iteration
Credit: @ilpoli

The exponent formula counts odd first arrivals at clock n for n ≥ 3.
Doubling gives a bijection from the preceding layer to the even elements
of the next layer. The only remaining step is the independently registered
ratio conjecture for all first arrivals, OEIS A060322.
-/

namespace OMA.R_oeis_a131450_R1
open Filter
open scoped Topology

/-- The first difference of total layer sizes counts the odd starts. -/
def H1 : Prop :=
  let T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
  let b (n : ℕ) := ((Finset.Icc 1 (2^(n-1))).filter fun x =>
    T^[n-1] x=1 ∧ ∀ k<n-1, T^[k] x≠1).card
  ∀ n ≥ 3, b (n+1)=b n+OMA.S_oeis_a131450.a n

/-- The ratio conjecture for total layer sizes (OEIS A060322). -/
def H2 : Prop :=
  let T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
  let b (n : ℕ) := ((Finset.Icc 1 (2^(n-1))).filter fun x =>
    T^[n-1] x=1 ∧ ∀ k<n-1, T^[k] x≠1).card
  Tendsto (fun n : ℕ => (b (n+1) : ℝ)/b n) atTop (𝓝 (4/3))

theorem differences_ratio (a b : ℕ → ℕ)
    (diff : ∀ n ≥ 3, b (n+1)=b n+a n)
    (lim : Tendsto (fun n : ℕ => (b (n+1) : ℝ)/b n) atTop (𝓝 (4/3))) :
    Tendsto (fun n : ℕ => (a (n+1) : ℝ)/a n) atTop (𝓝 (4/3)) := by
  have pos := lim.eventually (eventually_gt_nhds (show (0:ℝ)<4/3 by norm_num))
  have bn : ∀ᶠ n in atTop, (b n : ℝ) ≠ 0 := by
    filter_upwards [pos] with n hn
    intro h; simp [h] at hn
  have ab : Tendsto (fun n : ℕ => (a n : ℝ)/b n) atTop (𝓝 (4/3-1)) := by
    apply (lim.sub (tendsto_const_nhds (x := (1:ℝ)))).congr'
    filter_upwards [eventually_ge_atTop 3,bn] with n hn hb
    rw [diff n hn,Nat.cast_add]; field_simp; ring
  have ab' := ab.comp (tendsto_add_atTop_nat 1)
  have bn' := (tendsto_add_atTop_nat 1).eventually bn
  have res := (ab'.mul lim).div ab (by norm_num)
  apply (show Tendsto _ _ (𝓝 (4/3 : ℝ)) from by convert res using 1; norm_num).congr'
  filter_upwards [bn,bn'] with n h h'
  change (a (n+1):ℝ)/b (n+1)*((b (n+1):ℝ)/b n)/((a n:ℝ)/b n) = _
  change (b (n+1):ℝ)≠0 at h'
  by_cases ha : (a n:ℝ)=0
  · simp [ha]
  · field_simp

/-- If the successive odd-layer ratios converge, summing the differences
gives the same total-layer ratio. The initial layers can be arbitrary. -/
theorem totals_ratio (a b : ℕ → ℕ)
    (diff : ∀ n ≥ 3, b (n+1)=b n+a n)
    (lim : Tendsto (fun n : ℕ => (a (n+1) : ℝ)/a n) atTop (𝓝 (4/3))) :
    Tendsto (fun n : ℕ => (b (n+1) : ℝ)/b n) atTop (𝓝 (4/3)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (min (ε/2) 1) (lt_min (by positivity) zero_lt_one)
  let K := max N 3
  let E (n : ℕ) : ℝ := b (n+1)-(4/3:ℝ)*b n
  have step (n : ℕ) (hn : K≤n) :
      0<a n ∧ |E (n+1)-E n| ≤ ε/2*(a n:ℝ) := by
    have hh := hN n ((le_max_left N 3).trans hn)
    rw [Real.dist_eq] at hh
    have small := hh.trans_le (min_le_left _ _)
    have one := hh.trans_le (min_le_right _ _)
    have ha : 0<a n := by
      by_contra! h
      have z : a n=0 := by omega
      simp [z] at one
      norm_num at one
    have hpos : (0:ℝ)<a n := by exact_mod_cast ha
    have bound := mul_le_mul_of_nonneg_right small.le hpos.le
    rw [←abs_of_pos hpos,←abs_mul,abs_of_pos hpos,sub_mul,div_mul_cancel₀ _ hpos.ne'] at bound
    have ge : 3≤n := (le_max_right N 3).trans hn
    refine ⟨ha,?_⟩
    have de (i : ℕ) (hi : 3 ≤ i) : (b (i+1):ℝ)=b i+(a i:ℝ) := by exact_mod_cast diff i hi
    have eq : E (n+1)-E n=(a (n+1):ℝ)-(4/3:ℝ)*a n := by
      dsimp [E]; rw [de (n+1) (by omega),de n ge]; ring
    rwa [eq]
  have acc (j : ℕ) : j≤b (K+j) ∧ |E (K+j)| ≤ |E K|+ε/2*(b (K+j):ℝ) := by
    induction j with
    | zero => simp; positivity
    | succ j ih =>
      have hs := step (K+j) (by omega)
      have hd := diff (K+j) (show 3 ≤ K+j from (le_max_right N 3).trans (Nat.le_add_right ..))
      change j+1≤b (K+j+1) ∧ |E (K+j+1)| ≤ _
      constructor
      · omega
      have tri := abs_add_le (E (K+j+1)-E (K+j)) (E (K+j))
      rw [sub_add_cancel] at tri
      change |E (K+j+1)| ≤ |E K|+ε/2*(b (K+j+1):ℝ)
      rw [hd,Nat.cast_add,mul_add]; linarith [ih.2,hs.2]
  obtain ⟨M,hM⟩ := exists_nat_gt (|E K|/(ε/2))
  refine ⟨K+M,fun n hn => ?_⟩
  let j := n-K
  have eq : K+j=n := by dsimp [j]; omega
  have hh := acc j
  rw [eq] at hh
  have ge : M≤j := by dsimp [j]; omega
  have bm : (M:ℝ)≤b n := by exact_mod_cast ge.trans hh.1
  have big := (div_lt_iff₀ (show 0<ε/2 by positivity)).mp (hM.trans_le bm)
  have bp : (0:ℝ)<b n := by
    by_contra! h; have z : (b n:ℝ)=0 := le_antisymm h (by positivity)
    rw [z,zero_mul] at big; exact (abs_nonneg _).not_gt big
  rw [Real.dist_eq,div_sub' bp.ne',abs_div,abs_of_pos bp,div_lt_iff₀ bp]
  rw [mul_comm (b n : ℝ) (4/3)]
  change |E n| < _
  nlinarith only [hh.2,big]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131450.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  extract_lets T b at h1
  exact differences_ratio _ b h1 h2

theorem converse : H1 → (type_of% @OMA.S_oeis_a131450.main) → H2 := by
  intro h1 h
  unfold H1 at h1
  extract_lets T b at h1
  exact totals_ratio _ b h1 h

end OMA.R_oeis_a131450_R1
