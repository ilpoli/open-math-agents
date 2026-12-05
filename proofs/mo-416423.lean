import OMAStatements.S_mo_416423

open OMA.S_mo_416423

-- Construction: m = 2, r = 1, R = 3. Two combs facing each other with tooth tips exactly 2 apart:
-- teeth at x in S = {0} ∪ {(1/2)^n}, 1 ≤ |y| ≤ 3, backs |y| = 3 for 0 ≤ x ≤ 3, bar x = 3.
-- Centres ctr n = (3/4 (1/2)^n, 0) lie in pairwise separated holes of {1 < d < 3}.

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def tS : Set ℝ := insert 0 (Set.range fun n : ℕ => ((1:ℝ)/2)^n)

private def tK : Set E2 :=
  {p | p 0 ∈ tS ∧ 1 ≤ |p 1| ∧ |p 1| ≤ 3} ∪ {p | 0 ≤ p 0 ∧ p 0 ≤ 3 ∧ |p 1| = 3} ∪
    {p | p 0 = 3 ∧ |p 1| ≤ 3}

private noncomputable def ctr (n : ℕ) : E2 := !₂[3/4 * ((1:ℝ)/2)^n, 0]


private lemma dist_two (x y : E2) : dist x y = Real.sqrt ((x 0 - y 0)^2 + (x 1 - y 1)^2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist_le_one (p q : E2) (h : (p 0 - q 0)^2 + (p 1 - q 1)^2 ≤ 1) : dist p q ≤ 1 := by
  rw [dist_two]
  calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
    _ = 1 := Real.sqrt_one

private lemma ctr0 (n : ℕ) : (ctr n) 0 = 3/4 * ((1:ℝ)/2)^n := by simp [ctr]
private lemma ctr1 (n : ℕ) : (ctr n) 1 = 0 := by simp [ctr]

private lemma v0 (x y : ℝ) : (!₂[x, y] : E2) 0 = x := by simp
private lemma v1 (x y : ℝ) : (!₂[x, y] : E2) 1 = y := by simp

private lemma tS_closed : IsClosed tS :=
  (Filter.Tendsto.isCompact_insert_range
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).isClosed

private lemma tS_bound (x : ℝ) (hx : x ∈ tS) : 0 ≤ x ∧ x ≤ 1 := by
  rcases hx with h | ⟨k, rfl⟩
  · rw [h]; norm_num
  · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma tK_box (p : E2) (hp : p ∈ tK) : |p 0| ≤ 3 ∧ |p 1| ≤ 3 := by
  rcases hp with (⟨h0, -, h1⟩ | ⟨h0, h0', h1⟩) | ⟨h0, h1⟩
  · have := tS_bound _ h0; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h1⟩
  · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h1.le⟩
  · exact ⟨by rw [h0]; norm_num, h1⟩

private lemma tK_compact : IsCompact tK := by
  have hc0 : Continuous fun p : E2 => p 0 := by fun_prop
  have hc1 : Continuous fun p : E2 => p 1 := by fun_prop
  have ha : Continuous fun p : E2 => |p 1| := continuous_abs.comp hc1
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((IsClosed.inter (tS_closed.preimage hc0) (IsClosed.inter
      (isClosed_le continuous_const ha) (isClosed_le ha continuous_const))).union
      (IsClosed.inter (isClosed_le continuous_const hc0) (IsClosed.inter
        (isClosed_le hc0 continuous_const) (isClosed_eq ha continuous_const)))).union
      (IsClosed.inter (isClosed_eq hc0 continuous_const) (isClosed_le ha continuous_const))
  · rw [Metric.isBounded_iff]
    refine ⟨9, fun p hp q hq => ?_⟩
    obtain ⟨hp0, hp1⟩ := tK_box p hp
    obtain ⟨hq0, hq1⟩ := tK_box q hq
    rw [abs_le] at hp0 hp1 hq0 hq1
    rw [dist_two]
    have h81 : (p 0 - q 0)^2 + (p 1 - q 1)^2 ≤ 81 := by nlinarith
    calc _ ≤ Real.sqrt 81 := Real.sqrt_le_sqrt h81
      _ = 9 := by rw [show (81:ℝ) = 9^2 by norm_num, Real.sqrt_sq (by norm_num)]

private def bx (a b c d : ℝ) : Set E2 := {p | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d}

private lemma bx_pre (a b c d : ℝ) : IsPreconnected (bx a b c d) := by
  apply Convex.isPreconnected
  intro x hx y hy α β hα hβ hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  obtain rfl : β = 1 - α := by linarith
  have e0 : (α • x + (1 - α) • y) 0 = α * x 0 + (1 - α) * y 0 := by simp
  have e1 : (α • x + (1 - α) • y) 1 = α * x 1 + (1 - α) * y 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; nlinarith [mul_nonneg hα (sub_nonneg.mpr h1), mul_nonneg hβ (sub_nonneg.mpr k1)]
  · rw [e0]; nlinarith [mul_nonneg hα (sub_nonneg.mpr h2), mul_nonneg hβ (sub_nonneg.mpr k2)]
  · rw [e1]; nlinarith [mul_nonneg hα (sub_nonneg.mpr h3), mul_nonneg hβ (sub_nonneg.mpr k3)]
  · rw [e1]; nlinarith [mul_nonneg hα (sub_nonneg.mpr h4), mul_nonneg hβ (sub_nonneg.mpr k4)]

private lemma tK_conn : IsConnected tK := by
  have hT : ∀ s ∈ tS, bx s s 1 3 ⊆ tK := by
    intro s hs p ⟨h1, h2, h3, h4⟩
    have : p 0 = s := le_antisymm h2 h1
    exact Or.inl (Or.inl ⟨by rw [this]; exact hs, by rw [abs_of_pos (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith⟩)
  have hT' : ∀ s ∈ tS, bx s s (-3) (-1) ⊆ tK := by
    intro s hs p ⟨h1, h2, h3, h4⟩
    have : p 0 = s := le_antisymm h2 h1
    exact Or.inl (Or.inl ⟨by rw [this]; exact hs, by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg (by linarith)]; linarith⟩)
  have hU : bx 0 3 3 3 ⊆ tK := fun p ⟨h1, h2, h3, h4⟩ =>
    Or.inl (Or.inr ⟨h1, h2, by rw [abs_of_pos (by linarith)]; linarith⟩)
  have hL : bx 0 3 (-3) (-3) ⊆ tK := fun p ⟨h1, h2, h3, h4⟩ =>
    Or.inl (Or.inr ⟨h1, h2, by rw [abs_of_neg (by linarith)]; linarith⟩)
  have hB : bx 3 3 (-3) 3 ⊆ tK := fun p ⟨h1, h2, h3, h4⟩ =>
    Or.inr ⟨le_antisymm h2 h1, abs_le.mpr ⟨h3, h4⟩⟩
  have mem : ∀ x y a b c d : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d →
      (!₂[x, y] : E2) ∈ bx a b c d := by
    intro x y a b c d h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa
  have memp : ∀ (p : E2) (a b c d : ℝ), a ≤ p 0 → p 0 ≤ b → c ≤ p 1 → p 1 ≤ d →
      p ∈ bx a b c d := fun p a b c d h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  have up : ∀ s : ℝ, 0 ≤ s → s ≤ 3 →
      IsPreconnected (bx s s 1 3 ∪ bx 0 3 3 3 ∪ bx 3 3 (-3) 3) := by
    intro s h0 h3
    refine ((bx_pre _ _ _ _).union' ?_ (bx_pre _ _ _ _)).union' ?_ (bx_pre _ _ _ _)
    · exact ⟨!₂[s, 3], mem _ _ _ _ _ _ le_rfl le_rfl (by norm_num) le_rfl,
        mem _ _ _ _ _ _ h0 h3 le_rfl le_rfl⟩
    · exact ⟨!₂[3, 3], Or.inr (mem _ _ _ _ _ _ (by norm_num) le_rfl le_rfl le_rfl),
        mem _ _ _ _ _ _ le_rfl le_rfl (by norm_num) le_rfl⟩
  have down : ∀ s : ℝ, 0 ≤ s → s ≤ 3 →
      IsPreconnected (bx s s (-3) (-1) ∪ bx 0 3 (-3) (-3) ∪ bx 3 3 (-3) 3) := by
    intro s h0 h3
    refine ((bx_pre _ _ _ _).union' ?_ (bx_pre _ _ _ _)).union' ?_ (bx_pre _ _ _ _)
    · exact ⟨!₂[s, -3], mem _ _ _ _ _ _ le_rfl le_rfl le_rfl (by norm_num),
        mem _ _ _ _ _ _ h0 h3 le_rfl le_rfl⟩
    · exact ⟨!₂[3, -3], Or.inr (mem _ _ _ _ _ _ (by norm_num) le_rfl le_rfl le_rfl),
        mem _ _ _ _ _ _ le_rfl le_rfl le_rfl (by norm_num)⟩
  have hbase : (!₂[(3:ℝ), 3] : E2) ∈ bx 3 3 (-3) 3 :=
    mem _ _ _ _ _ _ le_rfl le_rfl (by norm_num) le_rfl
  have h0S : (0:ℝ) ∈ tS := Set.mem_insert _ _
  refine ⟨⟨_, hB hbase⟩, ?_⟩
  apply isPreconnected_of_forall (!₂[(3:ℝ), 3] : E2)
  intro y hy
  rcases hy with (⟨h0, h1, h3⟩ | ⟨h0, h0', h1⟩) | ⟨h0, h1⟩
  · obtain ⟨s0, s1⟩ := tS_bound _ h0
    rcases le_or_gt 0 (y 1) with hs | hs
    · rw [abs_of_nonneg hs] at h1 h3
      exact ⟨_, Set.union_subset (Set.union_subset (hT _ h0) hU) hB, Or.inr hbase,
        Or.inl (Or.inl (memp _ _ _ _ _ le_rfl le_rfl h1 h3)), up _ s0 (by linarith)⟩
    · rw [abs_of_neg hs] at h1 h3
      exact ⟨_, Set.union_subset (Set.union_subset (hT' _ h0) hL) hB, Or.inr hbase,
        Or.inl (Or.inl (memp _ _ _ _ _ le_rfl le_rfl (by linarith) (by linarith))),
        down _ s0 (by linarith)⟩
  · rcases le_or_gt 0 (y 1) with hs | hs
    · rw [abs_of_nonneg hs] at h1
      exact ⟨_, Set.union_subset (Set.union_subset (hT _ h0S) hU) hB, Or.inr hbase,
        Or.inl (Or.inr (memp _ _ _ _ _ h0 h0' h1.ge h1.le)), up 0 le_rfl (by norm_num)⟩
    · rw [abs_of_neg hs] at h1
      exact ⟨_, Set.union_subset (Set.union_subset (hT' _ h0S) hL) hB, Or.inr hbase,
        Or.inl (Or.inr (memp _ _ _ _ _ h0 h0' (by linarith) (by linarith))),
        down 0 le_rfl (by norm_num)⟩
  · rw [abs_le] at h1
    exact ⟨_, hB, hbase, memp _ _ _ _ _ h0.ge h0.le h1.1 h1.2, bx_pre _ _ _ _⟩

private lemma pow_mem_tS (k : ℕ) : ((1:ℝ)/2)^k ∈ tS := by
  unfold tS; exact Set.mem_insert_of_mem _ ⟨k, rfl⟩

private lemma memK_tooth (x y : ℝ) (hx : x ∈ tS) (hy1 : 1 ≤ |y|) (hy3 : |y| ≤ 3) :
    (!₂[x, y] : E2) ∈ tK :=
  Or.inl (Or.inl ⟨by simpa using hx, by simpa using hy1, by simpa using hy3⟩)

private lemma near (p : E2) (n : ℕ) (h1 : ((1:ℝ)/2)^(n+1) ≤ p 0) (h2 : p 0 ≤ ((1:ℝ)/2)^n)
    (h3 : |p 1| ≤ 1)
    (h4 : p 0 = ((1:ℝ)/2)^(n+1) ∨ p 0 = ((1:ℝ)/2)^n ∨ |p 1| = 1) :
    Metric.infDist p tK ≤ 1 := by
  have hpos : (0:ℝ) < ((1:ℝ)/2)^(n+1) := by positivity
  have hle1 : ((1:ℝ)/2)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have key : ∀ q : E2, q ∈ tK → (p 0 - q 0)^2 + (p 1 - q 1)^2 ≤ 1 →
      Metric.infDist p tK ≤ 1 := by
    intro q hq hd
    exact (Metric.infDist_le_dist_of_mem hq).trans (dist_le_one p q hd)
  rw [abs_le] at h3
  have side : ∀ k : ℕ, p 0 = ((1:ℝ)/2)^k → Metric.infDist p tK ≤ 1 := by
    intro k hk
    rcases le_or_gt 0 (p 1) with hs | hs
    · refine key !₂[p 0, 1] (memK_tooth _ _ ?_ (by norm_num) (by norm_num)) ?_
      · rw [hk]; exact pow_mem_tS k
      · rw [v0, v1]; nlinarith [h3.1, h3.2]
    · refine key !₂[p 0, -1] (memK_tooth _ _ ?_ (by norm_num) (by norm_num)) ?_
      · rw [hk]; exact pow_mem_tS k
      · rw [v0, v1]; nlinarith [h3.1, h3.2]
  rcases h4 with h | h | h
  · exact side (n+1) h
  · exact side n h
  · refine key !₂[((1:ℝ)/2)^n, p 1] (memK_tooth _ _ (pow_mem_tS n) (by rw [h]) (by rw [h]; norm_num)) ?_
    rw [v0, v1]; nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0:ℝ) ≤ 1 - (((1:ℝ)/2)^n - p 0) by linarith)]

private lemma hin (n m : ℕ) (h1 : ((1:ℝ)/2)^(m+1) < 3/4 * ((1:ℝ)/2)^n)
    (h2 : 3/4 * ((1:ℝ)/2)^n < ((1:ℝ)/2)^m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exfalso
    have : ((1:ℝ)/2)^m ≤ ((1:ℝ)/2)^(n+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp : (0:ℝ) < ((1:ℝ)/2)^n := by positivity
    rw [pow_succ] at this
    linarith
  · exact h
  · exfalso
    have : ((1:ℝ)/2)^n ≤ ((1:ℝ)/2)^(m+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp : (0:ℝ) < ((1:ℝ)/2)^n := by positivity
    linarith

private lemma ne_pow (n k : ℕ) : 3/4 * ((1:ℝ)/2)^n ≠ ((1:ℝ)/2)^k := by
  intro h
  have hp : (0:ℝ) < ((1:ℝ)/2)^n := by positivity
  rcases le_or_gt k n with hk | hk
  · have : ((1:ℝ)/2)^n ≤ ((1:ℝ)/2)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  · have : ((1:ℝ)/2)^k ≤ ((1:ℝ)/2)^(n+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at this
    linarith

private lemma ctr_mem (n : ℕ) : 1 < Metric.infDist (ctr n) tK ∧ Metric.infDist (ctr n) tK < 3 := by
  have hp : (0:ℝ) < ((1:ℝ)/2)^n := by positivity
  have hle1 : ((1:ℝ)/2)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : (!₂[((1:ℝ)/2)^n, 1] : E2) ∈ tK :=
    memK_tooth _ _ (pow_mem_tS n) (by norm_num) (by norm_num)
  constructor
  · obtain ⟨y, hy, he⟩ := tK_compact.exists_infDist_eq_dist ⟨_, hq⟩ (ctr n)
    rw [he, dist_two, ctr0, ctr1, Real.lt_sqrt (by norm_num)]
    rcases hy with (⟨hy0, hy1, -⟩ | ⟨-, -, hy1⟩) | ⟨hy0, -⟩
    · have hsq : 1 ≤ (y 1)^2 := by
        have := sq_abs (y 1); nlinarith [abs_nonneg (y 1)]
      have hne : 3/4 * ((1:ℝ)/2)^n - y 0 ≠ 0 := by
        rcases hy0 with h0 | ⟨k, hk⟩
        · rw [h0]; intro h; linarith
        · rw [← hk]; exact sub_ne_zero.mpr (ne_pow n k)
      have := pow_pos (abs_pos.mpr hne) 2
      rw [sq_abs] at this
      nlinarith
    · have hsq : (y 1)^2 = 9 := by rw [← sq_abs, hy1]; norm_num
      nlinarith [sq_nonneg (3/4 * ((1:ℝ)/2)^n - y 0)]
    · rw [hy0]; nlinarith [sq_nonneg (y 1)]
  · calc Metric.infDist (ctr n) tK ≤ dist (ctr n) !₂[((1:ℝ)/2)^n, 1] :=
          Metric.infDist_le_dist_of_mem hq
      _ < 3 := by
          rw [dist_two, ctr0, ctr1, Real.sqrt_lt' (by norm_num)]
          rw [v0, v1]; nlinarith

private def cs (s t : Set ℝ) : Set E2 := {p | p 0 ∈ s ∧ p 1 ∈ t}

private lemma cs_pre (s t : Set ℝ) (hs : Convex ℝ s) (ht : Convex ℝ t) :
    IsPreconnected (cs s t) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  have e0 : (a • x + b • y) 0 = a • x 0 + b • y 0 := by simp
  have e1 : (a • x + b • y) 1 = a • x 1 + b • y 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [e0]; exact hs hx.1 hy.1 ha hb hab
  · rw [e1]; exact ht hx.2 hy.2 ha hb hab

private lemma tK_nonneg (p : E2) (hp : p ∈ tK) : 0 ≤ p 0 := by
  rcases hp with (⟨h0, -, -⟩ | ⟨h0, -, -⟩) | ⟨h0, -⟩
  · exact (tS_bound _ h0).1
  · exact h0
  · rw [h0]; norm_num

private lemma tKc_conn : IsConnected tKᶜ := by
  have mem : ∀ x y : ℝ, ∀ s t : Set ℝ, x ∈ s → y ∈ t → (!₂[x, y] : E2) ∈ cs s t := by
    intro x y s t hx hy; exact ⟨by simpa using hx, by simpa using hy⟩
  have hL : cs (Set.Iio 0) Set.univ ⊆ tKᶜ := fun p hp hK =>
    absurd (tK_nonneg p hK) (not_le.mpr hp.1)
  have hR : cs (Set.Ioi 3) Set.univ ⊆ tKᶜ := fun p hp hK => by
    have := (abs_le.mp (tK_box p hK).1).2; exact absurd hp.1 (not_lt.mpr this)
  have hTop : cs Set.univ (Set.Ioi 3) ⊆ tKᶜ := fun p hp hK => by
    have := (abs_le.mp (tK_box p hK).2).2; exact absurd hp.2 (not_lt.mpr this)
  have hBot : cs Set.univ (Set.Iio (-3)) ⊆ tKᶜ := fun p hp hK => by
    have := (abs_le.mp (tK_box p hK).2).1; exact absurd hp.2 (not_lt.mpr this)
  have hC : cs (Set.Iio 3) (Set.Ioo (-1) 1) ⊆ tKᶜ := by
    intro p ⟨h0, h1⟩ hK
    have ha : |p 1| < 1 := abs_lt.mpr h1
    rcases hK with (⟨-, k1, -⟩ | ⟨-, -, k1⟩) | ⟨k0, -⟩
    · linarith
    · linarith
    · exact absurd k0 (ne_of_lt h0)
  have hV : ∀ z : ℝ, z ∉ tS → z ≠ 3 → cs {z} (Set.Ioo (-3) 3) ⊆ tKᶜ := by
    intro z hz hz3 p ⟨h0, h1⟩ hK
    have h0' : p 0 = z := h0
    have ha : |p 1| < 3 := abs_lt.mpr h1
    rcases hK with (⟨k0, -, -⟩ | ⟨-, -, k1⟩) | ⟨k0, -⟩
    · exact hz (h0' ▸ k0)
    · linarith
    · exact hz3 (h0' ▸ k0)
  have pL := cs_pre _ _ (convex_Iio (0:ℝ)) convex_univ
  have pR := cs_pre _ _ (convex_Ioi (3:ℝ)) convex_univ
  have pT := cs_pre _ _ convex_univ (convex_Ioi (3:ℝ))
  have pB := cs_pre _ _ convex_univ (convex_Iio (-3:ℝ))
  have pC := cs_pre _ _ (convex_Iio (3:ℝ)) (convex_Ioo (-1:ℝ) 1)
  have base : (!₂[(-1:ℝ), 0] : E2) ∈ cs (Set.Iio 0) Set.univ :=
    mem _ _ _ _ (by norm_num) trivial
  have baseC : (!₂[(-1:ℝ), 0] : E2) ∈ cs (Set.Iio 3) (Set.Ioo (-1) 1) :=
    mem _ _ _ _ (by norm_num) (by norm_num)
  refine ⟨⟨_, hL base⟩, ?_⟩
  apply isPreconnected_of_forall (!₂[(-1:ℝ), 0] : E2)
  intro y hy
  by_cases a0 : y 0 < 0
  · exact ⟨_, hL, base, ⟨a0, trivial⟩, pL⟩
  by_cases a1 : 3 < y 1
  · exact ⟨_, Set.union_subset hL hTop, Or.inl base, Or.inr ⟨trivial, a1⟩,
      pL.union' ⟨!₂[-1, 4], mem _ _ _ _ (by norm_num) trivial,
        mem _ _ _ _ trivial (by norm_num)⟩ pT⟩
  by_cases a2 : y 1 < -3
  · exact ⟨_, Set.union_subset hL hBot, Or.inl base, Or.inr ⟨trivial, a2⟩,
      pL.union' ⟨!₂[-1, -4], mem _ _ _ _ (by norm_num) trivial,
        mem _ _ _ _ trivial (by norm_num)⟩ pB⟩
  by_cases a3 : 3 < y 0
  · exact ⟨_, Set.union_subset (Set.union_subset hL hTop) hR, Or.inl (Or.inl base),
      Or.inr ⟨a3, trivial⟩,
      (pL.union' ⟨!₂[-1, 4], mem _ _ (Set.Iio 0) Set.univ (by norm_num) trivial,
        mem _ _ Set.univ (Set.Ioi 3) trivial (by norm_num)⟩ pT).union'
        ⟨!₂[4, 4], Or.inr (mem _ _ _ _ trivial (by norm_num)),
          mem _ _ _ _ (by norm_num) trivial⟩ pR⟩
  have b0 : 0 ≤ y 0 := not_lt.mp a0
  have b1 : y 1 ≤ 3 := not_lt.mp a1
  have b2 : -3 ≤ y 1 := not_lt.mp a2
  have b3 : y 0 ≤ 3 := not_lt.mp a3
  have y3 : y 0 ≠ 3 := fun h => hy (Or.inr ⟨h, abs_le.mpr ⟨b2, b1⟩⟩)
  have yb : |y 1| ≠ 3 := fun h => hy (Or.inl (Or.inr ⟨b0, b3, h⟩))
  have ylt : y 0 < 3 := lt_of_le_of_ne b3 y3
  by_cases a4 : |y 1| < 1
  · exact ⟨_, hC, baseC, ⟨ylt, abs_lt.mp a4⟩, pC⟩
  · have a4' : 1 ≤ |y 1| := not_lt.mp a4
    have hz : y 0 ∉ tS := fun h => hy (Or.inl (Or.inl ⟨h, a4', abs_le.mpr ⟨b2, b1⟩⟩))
    have ylt3 : |y 1| < 3 := lt_of_le_of_ne (abs_le.mpr ⟨b2, b1⟩) yb
    exact ⟨_, Set.union_subset hC (hV _ hz y3), Or.inl baseC, Or.inr ⟨rfl, abs_lt.mp ylt3⟩,
      pC.union' ⟨!₂[y 0, 0], mem _ _ _ _ ylt (by norm_num), mem _ _ _ _ rfl (by norm_num)⟩
        (cs_pre _ _ (convex_singleton _) (convex_Ioo _ _))⟩

theorem OMA.solution : type_of% @OMA.S_mo_416423.main := by
  refine ⟨2, tK, 1, 3, by norm_num, tK_compact, tK_conn, tKc_conn, by norm_num, by norm_num, ?_⟩
  set A := {x : E2 | 1 < Metric.infDist x tK ∧ Metric.infDist x tK < 3} with hA
  let box : ℕ → Set A := fun n =>
    {x | ((1:ℝ)/2)^(n+1) < (x : E2) 0 ∧ (x : E2) 0 < ((1:ℝ)/2)^n ∧ |(x : E2) 1| < 1}
  have hc0 : Continuous fun p : E2 => p 0 := by fun_prop
  have hc1 : Continuous fun p : E2 => p 1 := by fun_prop
  have hclopen : ∀ n, IsClopen (box n) := by
    intro n
    constructor
    · have hb : box n = Subtype.val ⁻¹'
          {p : E2 | ((1:ℝ)/2)^(n+1) ≤ p 0 ∧ p 0 ≤ ((1:ℝ)/2)^n ∧ |p 1| ≤ 1} := by
        ext x
        simp only [box, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨a.le, b.le, c.le⟩
        · rintro ⟨a, b, c⟩
          by_contra hne
          have hd : Metric.infDist (x : E2) tK ≤ 1 := by
            apply near (x : E2) n a b c
            by_contra h5
            push_neg at h5
            exact hne ⟨lt_of_le_of_ne a (Ne.symm h5.1), lt_of_le_of_ne b h5.2.1,
              lt_of_le_of_ne c h5.2.2⟩
          exact absurd x.2.1 (not_lt.mpr hd)
      rw [hb]
      exact IsClosed.preimage continuous_subtype_val
        ((isClosed_le continuous_const hc0).inter ((isClosed_le hc0 continuous_const).inter
          (isClosed_le (continuous_abs.comp hc1) continuous_const)))
    · exact IsOpen.preimage continuous_subtype_val
        ((isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
          (isOpen_lt (continuous_abs.comp hc1) continuous_const)))
  refine Infinite.of_injective (fun n => ConnectedComponents.mk (⟨ctr n, ctr_mem n⟩ : A)) ?_
  intro n m h
  have h' := ConnectedComponents.coe_eq_coe'.mp h
  have hm : (⟨ctr m, ctr_mem m⟩ : A) ∈ box m := by
    have hp : (0:ℝ) < ((1:ℝ)/2)^m := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp only [ctr0]; rw [pow_succ]; linarith
    · simp only [ctr0]; linarith
    · simp only [ctr1, abs_zero]; norm_num
  have := (hclopen m).connectedComponent_subset hm h'
  simp only [box, Set.mem_setOf_eq, ctr0] at this
  exact hin n m this.1 this.2.1
