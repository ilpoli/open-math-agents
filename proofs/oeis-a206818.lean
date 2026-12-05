import OMAStatements.S_oeis_a206818

open OMA.S_oeis_a206818

open Real

private noncomputable def gg (x : ℝ) : ℝ := x / Real.log x

private lemma f2_eq (k : ℕ) : f2 k = (k : ℝ) + gg ((k : ℝ) + 1) := rfl

private lemma gg_one : gg 1 = 0 := by simp [gg]

private lemma gg_pos {x : ℝ} (hx : 1 < x) : 0 < gg x :=
  div_pos (by linarith) (Real.log_pos hx)

private lemma gg_mono {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x ≤ y) : gg x ≤ gg y := by
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr (hx.trans hxy)) hxy
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
  have hpy : 0 < Real.log y / y := div_pos (Real.log_pos hy1) (by linarith)
  have h2 := one_div_le_one_div_of_le hpy h
  simp only [gg]
  rw [one_div_div, one_div_div] at h2
  exact h2

private lemma gg_ge_e {x : ℝ} (hx : 1 < x) : exp 1 ≤ gg x := by
  have hl : Real.log x ≤ x / exp 1 := by
    have := Real.log_le_sub_one_of_pos (x := x / exp 1) (by positivity)
    rw [Real.log_div (by linarith) (Real.exp_ne_zero 1), Real.log_exp] at this
    linarith
  have hlp : 0 < Real.log x := Real.log_pos hx
  simp only [gg]
  rw [le_div_iff₀ hlp]
  have := (le_div_iff₀' (Real.exp_pos 1)).mp hl
  linarith

private lemma gg_two_lt : gg 2 < exp 1 + 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.exp_one_gt_d9
  simp only [gg]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma gg_two_ge : 2 ≤ gg 2 := by
  have h1 := Real.log_two_lt_d9
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [gg]
  rw [le_div_iff₀ h0]
  linarith

private lemma gg_three_le : gg 3 ≤ 3 := by
  have h2 := Real.exp_one_lt_d9
  have h1 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  simp only [gg]
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma gg_four : gg 4 = gg 2 := by
  simp only [gg]
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]
  have h0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

private lemma gg_succ_le {x : ℝ} (hx : exp 1 ≤ x) : gg (x + 1) ≤ gg x + 1 := by
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL2 : Real.log x ≤ Real.log (x + 1) := Real.log_le_log (by linarith) (by linarith)
  simp only [gg]
  have hlp : 0 < Real.log x := by linarith
  have h1 : (x + 1) / Real.log (x + 1) ≤ (x + 1) / Real.log x :=
    div_le_div_of_nonneg_left (by linarith) hlp hL2
  have h2 : (x + 1) / Real.log x = x / Real.log x + 1 / Real.log x := by ring
  have h3 : 1 / Real.log x ≤ 1 := by rw [div_le_one hlp]; exact hL
  linarith

private lemma e_le_of_two_le {k : ℕ} (hk : 2 ≤ k) : exp 1 ≤ (k : ℝ) + 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [Real.exp_one_lt_d9]

private lemma f2_lt (k : ℕ) : f2 k < f2 (k + 1) := by
  rw [f2_eq, f2_eq]
  push_cast
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · norm_num [gg_one]; linarith [gg_pos (x := 2) (by norm_num)]
    · norm_num
      have := gg_ge_e (x := 3) (by norm_num)
      linarith [gg_two_lt]
  · have := gg_mono (e_le_of_two_le hk) (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + 1)
    linarith

private lemma f2_two (k : ℕ) : f2 k + 2 ≤ f2 (k + 2) := by
  rw [f2_eq, f2_eq]
  push_cast
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · norm_num [gg_one]; linarith [gg_pos (x := 3) (by norm_num)]
    · norm_num [gg_four] <;> linarith
  · have := gg_mono (e_le_of_two_le hk) (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2 + 1)
    linarith

private lemma f2_gap (k : ℕ) (hk1 : 1 ≤ k) : f2 (k + 1) ≤ f2 k + 2 := by
  rw [f2_eq, f2_eq]
  push_cast
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    norm_num
    linarith [gg_three_le, gg_two_ge]
  · have := gg_succ_le (e_le_of_two_le hk)
    linarith

private lemma f2_ge (k : ℕ) : (k : ℝ) ≤ f2 k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : 0 ≤ ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) :=
    div_nonneg (by linarith) (Real.log_nonneg (by linarith))
  simp only [f2]
  linarith

private lemma pc_succ (j : ℕ) : (Nat.primeCounting j : ℝ) ≤ Nat.primeCounting (j + 1) ∧
    (Nat.primeCounting (j + 1) : ℝ) ≤ Nat.primeCounting j + 1 := by
  have h : Nat.primeCounting (j + 1) =
      Nat.primeCounting j + if Nat.Prime (j + 1) then 1 else 0 := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  rw [h]
  split_ifs <;> push_cast <;> constructor <;> linarith

private lemma f1_succ (j : ℕ) : f1 j + 1 ≤ f1 (j + 1) ∧ f1 (j + 1) ≤ f1 j + 2 := by
  obtain ⟨h1, h2⟩ := pc_succ j
  simp only [f1]
  push_cast
  constructor <;> linarith

private lemma f1_ge (j : ℕ) : (j : ℝ) ≤ f1 j := by
  have : (0 : ℝ) ≤ Nat.primeCounting j := Nat.cast_nonneg _
  simp only [f1]
  linarith

private lemma f1_mono : StrictMono f1 :=
  strictMono_nat_of_lt_succ (fun j => by linarith [(f1_succ j).1])

private lemma f2_mono : StrictMono f2 := strictMono_nat_of_lt_succ f2_lt

private lemma f1_two (j : ℕ) : f1 j + 2 ≤ f1 (j + 2) := by
  linarith [(f1_succ j).1, (f1_succ (j + 1)).1]

private lemma U_fin (v : ℝ) : {x ∈ U | x ≤ v}.Finite := by
  apply Set.Finite.subset (((Set.finite_Iic ⌈v⌉₊).image f1).union ((Set.finite_Iic ⌈v⌉₊).image f2))
  rintro x ⟨⟨j, -, rfl⟩ | ⟨k, -, rfl⟩, hx⟩
  · left
    refine ⟨j, Set.mem_Iic.mpr ?_, rfl⟩
    have : (j : ℝ) ≤ ⌈v⌉₊ := ((f1_ge j).trans hx).trans (Nat.le_ceil v)
    exact_mod_cast this
  · right
    refine ⟨k, Set.mem_Iic.mpr ?_, rfl⟩
    have : (k : ℝ) ≤ ⌈v⌉₊ := ((f2_ge k).trans hx).trans (Nat.le_ceil v)
    exact_mod_cast this

private lemma pos_sub {v w : ℝ} (hvw : v ≤ w) :
    (pos w : ℤ) - (pos v : ℤ) = ({x ∈ U | v < x ∧ x ≤ w}.ncard : ℤ) := by
  have hfinT : {x ∈ U | v < x ∧ x ≤ w}.Finite :=
    (U_fin w).subset (fun x hx => ⟨hx.1, hx.2.2⟩)
  have hunion : {x ∈ U | x ≤ w} = {x ∈ U | x ≤ v} ∪ {x ∈ U | v < x ∧ x ≤ w} := by
    ext x
    constructor
    · rintro ⟨hU, hx⟩
      rcases le_or_gt x v with h | h
      · exact Or.inl ⟨hU, h⟩
      · exact Or.inr ⟨hU, h, hx⟩
    · rintro (⟨hU, h⟩ | ⟨hU, _, h⟩)
      · exact ⟨hU, h.trans hvw⟩
      · exact ⟨hU, h⟩
  have hdisj : Disjoint {x ∈ U | x ≤ v} {x ∈ U | v < x ∧ x ≤ w} :=
    Set.disjoint_left.mpr (fun x hx hT => (not_lt.mpr hx.2) hT.2.1)
  unfold pos
  rw [hunion, Set.ncard_union_eq hdisj (U_fin v) hfinT]
  push_cast
  ring

private lemma count13 (a b : ℕ → ℝ) (ha : StrictMono a) (hb : StrictMono b)
    (hb2 : ∀ k, b k + 2 ≤ b (k + 2)) (hbu : ∀ v : ℝ, ∃ k, v < b k) (n : ℕ)
    (hgap : a (n + 1) ≤ a n + 2) (T : Set ℝ)
    (hT : ∀ x ∈ T, a n < x ∧ x ≤ a (n + 1) ∧ ((∃ j, a j = x) ∨ (∃ k, b k = x)))
    (hmem : a (n + 1) ∈ T) : 1 ≤ T.ncard ∧ T.ncard ≤ 3 := by
  classical
  have hex := hbu (a n)
  have hk0 := Nat.find_spec hex
  have hmin : ∀ k, a n < b k → Nat.find hex ≤ k := fun k hk => Nat.find_min' hex hk
  have hsub : T ⊆ {a (n + 1), b (Nat.find hex), b (Nat.find hex + 1)} := by
    intro x hx
    obtain ⟨h1, h2, h3 | h3⟩ := hT x hx
    · obtain ⟨j, rfl⟩ := h3
      have hj1 : n < j := ha.lt_iff_lt.mp h1
      have hj2 : j ≤ n + 1 := ha.le_iff_le.mp h2
      have : j = n + 1 := by omega
      subst this
      exact Or.inl rfl
    · obtain ⟨k, rfl⟩ := h3
      have hk := hmin k h1
      by_contra hne
      have hne1 : k ≠ Nat.find hex := fun h => hne (Or.inr (Or.inl (by rw [h])))
      have hne2 : k ≠ Nat.find hex + 1 := fun h => hne (Or.inr (Or.inr (by rw [h]; exact Set.mem_singleton _)))
      have hk2 : Nat.find hex + 2 ≤ k := by omega
      have := hb.monotone hk2
      have := hb2 (Nat.find hex)
      linarith
  have hfin : ({a (n + 1), b (Nat.find hex), b (Nat.find hex + 1)} : Set ℝ).Finite :=
    Set.toFinite _
  constructor
  · have hne : T.Nonempty := ⟨_, hmem⟩
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (hfin.subset hsub)).mpr hne).ne'
  · calc T.ncard ≤ ({a (n + 1), b (Nat.find hex), b (Nat.find hex + 1)} : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ ({b (Nat.find hex), b (Nat.find hex + 1)} : Set ℝ).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (({b (Nat.find hex + 1)} : Set ℝ).ncard + 1) + 1 := by
          gcongr; exact Set.ncard_insert_le _ _
      _ = 3 := by rw [Set.ncard_singleton]

theorem OMA.solution : type_of% @OMA.S_oeis_a206818.main := by
  constructor
  · intro n hn
    have hvw : f1 n ≤ f1 (n + 1) := f1_mono.monotone (Nat.le_succ n)
    have hd : d1 n = ({x ∈ U | f1 n < x ∧ x ≤ f1 (n + 1)}.ncard : ℤ) := pos_sub hvw
    obtain ⟨h1, h3⟩ := count13 f1 f2 f1_mono f2_mono f2_two
      (fun v => ⟨⌈v⌉₊ + 1, by
        have := f2_ge (⌈v⌉₊ + 1); push_cast at this; linarith [Nat.le_ceil v]⟩)
      n (f1_succ n).2 {x ∈ U | f1 n < x ∧ x ≤ f1 (n + 1)}
      (fun x hx => by
        obtain ⟨hU, h1, h2⟩ := hx
        refine ⟨h1, h2, ?_⟩
        rcases hU with ⟨j, -, hj⟩ | ⟨k, -, hk⟩
        · exact Or.inl ⟨j, hj⟩
        · exact Or.inr ⟨k, hk⟩)
      ⟨Or.inl ⟨n + 1, by omega, rfl⟩, f1_mono (Nat.lt_succ_self n), le_refl _⟩
    rw [hd]
    omega
  · intro n hn
    have hvw : f2 n ≤ f2 (n + 1) := f2_mono.monotone (Nat.le_succ n)
    have hd : d2 n = ({x ∈ U | f2 n < x ∧ x ≤ f2 (n + 1)}.ncard : ℤ) := pos_sub hvw
    obtain ⟨h1, h3⟩ := count13 f2 f1 f2_mono f1_mono f1_two
      (fun v => ⟨⌈v⌉₊ + 1, by
        have := f1_ge (⌈v⌉₊ + 1); push_cast at this; linarith [Nat.le_ceil v]⟩)
      n (f2_gap n hn) {x ∈ U | f2 n < x ∧ x ≤ f2 (n + 1)}
      (fun x hx => by
        obtain ⟨hU, h1, h2⟩ := hx
        refine ⟨h1, h2, ?_⟩
        rcases hU with ⟨j, -, hj⟩ | ⟨k, -, hk⟩
        · exact Or.inr ⟨j, hj⟩
        · exact Or.inl ⟨k, hk⟩)
      ⟨Or.inr ⟨n + 1, by omega, rfl⟩, f2_mono (Nat.lt_succ_self n), le_refl _⟩
    rw [hd]
    omega
