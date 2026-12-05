import OMAStatements.S_mo_401213

/-!
# Proof of MathOverflow 401213 (signed column interpretation of the Weyl dimension numerator)

We prove both conclusions of `@strickvl`’s statement:

1. **Multichain count equals the Weyl dimension formula (`Nat.card (Multichain (supports (r+1)) color m) = FlagWeyl.weyl m`):**
   - `Before` is a partial order on `Column n`. A chain `C ∈ supports (r + 1)` equipped with
     positive multiplicities summing to `m i` on height `i + 1` bijects with `MonotoneColumns (r+1) m`,
     the families of columns `col : (i : Fin r) → Fin (m i) → Column (r+1)` monotone within each
     height and ordered taller-before-shorter across heights.
   - Peeling off the largest letter `Fin.last r` from each column gives a Gelfand–Tsetlin
     bijection `MonotoneColumns (r+1) m ≃ Σ k : (∀ i, Fin (m i + 1)), MonotoneColumns r (nextM m k)`.
   - Expressing `FlagWeyl.weyl m` as a ratio of Vandermonde determinants in `μ_a = ∑_{i ≥ a} m_i + (r - a)`,
     Faulhaber polynomials and multilinearity of `Matrix.det` prove the exact same branching
     recurrence for `FlagWeyl.weyl`, settling Part 1 by induction on `r`.

2. **Cleared formal power series identity (`(FlagAnswer.cleared r).coeff d = ...`):**
   - Part 1 shows `FlagWeyl.weyl m` is a nonnegative integer equal to `Nat.card (Multichain ...)`,
     so `FlagAnswer.series r = ∑ C ∈ supports (r+1), ∏ i, (X i * geomSeries i)^(profile color C i)`.
   - The entry-sum injection bounds `profile color C i ≤ (i + 1) * (r - i) + 1 = FlagAnswer.power i`.
   - Clearing `(1 - X i)^(power i)` cancels `(geomSeries i)^(profile color C i)` and leaves
     `∏ i, X i^(profile color C i) * (1 - X i)^(power i - profile color C i)`, whose binomial
     expansion over subsets `A i : Finset (Fin (power i - profile color C i))` yields Part 2.
-/

open scoped BigOperators
open Finset
open OMA.S_mo_401213 OMA.S_mo_401213.FlagColumns OMA.S_mo_401213.FlagChains
  OMA.S_mo_401213.FlagWeyl OMA.S_mo_401213.FlagAnswer

namespace MO401213Proof

/-! ### Section 1: Partial order on `Column n` and chain-length bound -/

lemma entries_eq_iff {n : ℕ} {a b : Column n} (hcard : a.val.card = b.val.card) :
    (∀ j : Fin a.val.card, entries a j = entries b (Fin.cast hcard j)) ↔ a = b := by
  constructor
  · intro h
    apply Subtype.ext
    have ha : a.val = Finset.univ.image (entries a) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem : x ∈ Set.range (entries a) := by
          simpa [entries, Finset.range_orderEmbOfFin] using hx
        exact hmem
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem a.val rfl j
    have hb : b.val = Finset.univ.image (entries b) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem : x ∈ Set.range (entries b) := by
          simpa [entries, Finset.range_orderEmbOfFin] using hx
        exact hmem
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem b.val rfl j
    rw [ha, hb]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hcard j, (h j).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨Fin.cast hcard.symm j, ?_⟩
      simpa using h (Fin.cast hcard.symm j)
  · rintro rfl j
    rfl

lemma before_refl {n : ℕ} (a : Column n) : Before a a :=
  ⟨le_rfl, fun _ => le_rfl⟩

lemma before_trans {n : ℕ} {a b c : Column n} (hab : Before a b) (hbc : Before b c) :
    Before a c := by
  obtain ⟨h1, f1⟩ := hab
  obtain ⟨h2, f2⟩ := hbc
  refine ⟨h2.trans h1, fun j => ?_⟩
  exact (f1 (Fin.castLE h2 j)).trans (f2 j)

lemma before_antisymm {n : ℕ} {a b : Column n} (hab : Before a b) (hba : Before b a) :
    a = b := by
  obtain ⟨h1, f1⟩ := hab
  obtain ⟨h2, f2⟩ := hba
  have hcard : a.val.card = b.val.card := le_antisymm h2 h1
  rw [← entries_eq_iff hcard]
  intro j
  have h1j : Fin.castLE h1 (Fin.cast hcard j) = j := Fin.ext rfl
  have h2j : Fin.castLE h2 j = Fin.cast hcard j := Fin.ext rfl
  exact le_antisymm (h1j ▸ f1 (Fin.cast hcard j)) (h2j ▸ f2 j)

/-- Sum of entries of a column, used to bound chains of equal-height columns. -/
def colWeight {n : ℕ} (c : Column n) : ℕ :=
  ∑ j : Fin c.val.card, (entries c j).val

lemma entries_ge_idx {n : ℕ} (c : Column n) (j : Fin c.val.card) :
    j.val ≤ (entries c j).val := by
  induction hj : j.val generalizing j with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < c.val.card := by omega
    have hlt : entries c ⟨k, hk⟩ < entries c j :=
      (entries c).strictMono (show (⟨k, hk⟩ : Fin c.val.card) < j by simp [Fin.lt_def, hj])
    have ihk := ih ⟨k, hk⟩ rfl
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ihk hlt)

lemma entries_le_top_sub {n : ℕ} (c : Column n) (j : Fin c.val.card) :
    (entries c j).val + (c.val.card - 1 - j.val) ≤ n - 1 := by
  induction hd : c.val.card - 1 - j.val generalizing j with
  | zero =>
    have hlt := (entries c j).isLt
    omega
  | succ d ih =>
    have hj1 : j.val + 1 < c.val.card := by omega
    have hlt : entries c j < entries c ⟨j.val + 1, hj1⟩ :=
      (entries c).strictMono (by simp [Fin.lt_def])
    have ih1 := ih ⟨j.val + 1, hj1⟩ (by simp; omega)
    have hltv : (entries c j).val < (entries c ⟨j.val + 1, hj1⟩).val := hlt
    omega

lemma colWeight_bounds {r : ℕ} (c : Column (r + 1)) (i : Fin r) (hc : color c = i) :
    (∑ j : Fin (i.val + 1), j.val) ≤ colWeight c ∧
      colWeight c ≤ (∑ j : Fin (i.val + 1), j.val) + (i.val + 1) * (r - i.val) := by
  have hcard : c.val.card = i.val + 1 := by
    have h1 := congrArg Fin.val hc
    have hpos := c.property.1
    dsimp [color] at h1
    omega
  unfold colWeight
  have hcast :
      (∑ j : Fin c.val.card, (entries c j).val) =
        ∑ j : Fin (i.val + 1), (entries c (Fin.cast hcard.symm j)).val := by
    refine Fintype.sum_equiv (finCongr hcard) _ _ ?_
    intro j
    congr 1
  rw [hcast]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    simpa using entries_ge_idx c (Fin.cast hcard.symm j)
  · calc
      ∑ j : Fin (i.val + 1), (entries c (Fin.cast hcard.symm j)).val
          ≤ ∑ j : Fin (i.val + 1), (j.val + (r - i.val)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h := entries_le_top_sub c (Fin.cast hcard.symm j)
            simp only [Fin.val_cast, hcard] at h
            omega
      _ = (∑ j : Fin (i.val + 1), j.val) + (i.val + 1) * (r - i.val) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]

lemma colWeight_lt_of_before_ne {n : ℕ} {a b : Column n}
    (hcard : a.val.card = b.val.card) (hab : Before a b) (hne : a ≠ b) :
    colWeight a < colWeight b := by
  obtain ⟨hba_le, hle⟩ := hab
  have hsum_b :
      colWeight b = ∑ j : Fin a.val.card, (entries b (Fin.cast hcard j)).val := by
    unfold colWeight
    refine (Fintype.sum_equiv (finCongr hcard) _ _ fun j => rfl).symm
  rw [hsum_b]
  unfold colWeight
  have hne_exists : ∃ j : Fin a.val.card, entries a j ≠ entries b (Fin.cast hcard j) := by
    by_contra hall
    push Not at hall
    exact hne ((entries_eq_iff hcard).mp hall)
  obtain ⟨j₀, hj₀⟩ := hne_exists
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have h := hle (Fin.cast hcard j)
    simpa [Fin.castLE] using h
  · have h := hle (Fin.cast hcard j₀)
    have hle' : entries a j₀ ≤ entries b (Fin.cast hcard j₀) := by simpa [Fin.castLE] using h
    exact lt_of_le_of_ne hle' (fun hne' => hj₀ (Fin.ext hne'))

lemma profile_le_power {r : ℕ} {C : Finset (Column (r + 1))} (hC : C ∈ supports (r + 1))
    (i : Fin r) : profile color C i ≤ FlagAnswer.power i := by
  classical
  have hchain : ∀ a ∈ C, ∀ b ∈ C, Before a b ∨ Before b a := (Finset.mem_filter.mp hC).2
  let minW : ℕ := ∑ j : Fin (i.val + 1), j.val
  let f : Column (r + 1) → ℕ := fun c => colWeight c - minW
  have hmaps : Set.MapsTo f (fiber color C i : Set (Column (r + 1)))
      (Finset.range (FlagAnswer.power i) : Set ℕ) := by
    intro c hc
    have hc_col : color c = i := (Finset.mem_filter.mp hc).2
    have hb := colWeight_bounds c i hc_col
    simp only [Finset.mem_coe, Finset.mem_range, FlagAnswer.power, f]
    omega
  have hinj : Set.InjOn f (fiber color C i : Set (Column (r + 1))) := by
    intro a ha b hb hfab
    by_contra hne
    have haC : a ∈ C := (Finset.mem_filter.mp ha).1
    have hbC : b ∈ C := (Finset.mem_filter.mp hb).1
    have ha_col : color a = i := (Finset.mem_filter.mp ha).2
    have hb_col : color b = i := (Finset.mem_filter.mp hb).2
    have hcard : a.val.card = b.val.card := by
      have ha' := congrArg Fin.val ha_col
      have hb' := congrArg Fin.val hb_col
      have hap := a.property.1
      have hbp := b.property.1
      dsimp [color] at ha' hb'
      omega
    have hba := colWeight_bounds a i ha_col
    have hbb := colWeight_bounds b i hb_col
    rcases hchain a haC b hbC with hab | hba'
    · have hlt := colWeight_lt_of_before_ne hcard hab hne
      dsimp [f] at hfab
      omega
    · have hlt := colWeight_lt_of_before_ne hcard.symm hba' (Ne.symm hne)
      dsimp [f] at hfab
      omega
  unfold profile
  calc
    (fiber color C i).card
        ≤ (Finset.range (FlagAnswer.power i)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = FlagAnswer.power i := Finset.card_range _

/-! ### Section 2: Monotone column families and equivalence with `Multichain` -/

/-- A family of columns of prescribed height multiplicities `m : Fin r → ℕ`, weakly increasing
in `Before` within each height and ordered taller-before-shorter across heights. -/
structure MonotoneColumns (r : ℕ) (m : Fin r → ℕ) where
  col : (i : Fin r) → Fin (m i) → Column (r + 1)
  col_color : ∀ i t, color (col i t) = i
  mono_same : ∀ i t₁ t₂, t₁ ≤ t₂ → Before (col i t₁) (col i t₂)
  before_cross : ∀ i₁ i₂, i₁ < i₂ → ∀ t₁ t₂, Before (col i₂ t₂) (col i₁ t₁)

lemma monotoneColumns_ext {r : ℕ} {m : Fin r → ℕ} {x y : MonotoneColumns r m}
    (h : x.col = y.col) : x = y := by
  cases x; cases y; cases h; rfl

lemma list_sum_map_sort {α : Type*} [LinearOrder α] (s : Finset α) (F : α → ℕ) :
    ((s.sort (· ≤ ·)).map F).sum = ∑ a ∈ s, F a := by
  have hcoe : ((s.sort (· ≤ ·) : List α) : Multiset α) = s.val := Finset.sort_eq s (· ≤ ·)
  calc
    ((s.sort (· ≤ ·)).map F).sum
        = (((s.sort (· ≤ ·)).map F : List ℕ) : Multiset ℕ).sum := (Multiset.sum_coe _).symm
    _ = (((s.sort (· ≤ ·) : List α) : Multiset α).map F).sum := by rw [Multiset.map_coe]
    _ = (s.val.map F).sum := by rw [hcoe]
    _ = ∑ a ∈ s, F a := rfl

lemma card_fin_get_eq_count {α : Type*} [DecidableEq α] (L : List α) (a : α) :
    (Finset.univ.filter fun t : Fin L.length => L.get t = a).card = L.count a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    have h1 : (∑ t : Fin (x :: xs).length, if (x :: xs).get t = a then 1 else 0) =
        (if x = a then 1 else 0) + ∑ t : Fin xs.length, if xs.get t = a then 1 else 0 :=
      Fin.sum_univ_succ (fun t : Fin (xs.length + 1) => if (x :: xs).get t = a then 1 else 0)
    rw [h1, ← Finset.card_filter, ih]
    simp only [List.count_cons, beq_iff_eq]
    split_ifs <;> omega

/-- Helper: given a finite linear order on `α` (via `Before`) and counts `c : α → ℕ` summing to `M`,
there is a unique monotone function `Fin M → α` whose fibers have cardinalities `c`. -/
def sortByCard {α : Type*} [LinearOrder α] (s : Finset α) (f : ↥s → ℕ) {M : ℕ}
    (hsum : ∑ a : ↥s, (f a + 1) = M) :
    {g : Fin M → α // Monotone g ∧ (∀ t, g t ∈ s) ∧
      ∀ a : ↥s, (Finset.univ.filter fun t : Fin M => g t = a.val).card = f a + 1} := by
  classical
  let L : List α := (s.sort (· ≤ ·)).flatMap fun a =>
    if ha : a ∈ s then List.replicate (f ⟨a, ha⟩ + 1) a else []
  have hL_len : L.length = M := by
    have h1 : L.length = ∑ a ∈ s, (if ha : a ∈ s then f ⟨a, ha⟩ + 1 else 0) := by
      simp only [L, List.length_flatMap]
      rw [list_sum_map_sort]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [ha]
    rw [h1, ← hsum, ← Finset.sum_coe_sort s (fun a => if ha : a ∈ s then f ⟨a, ha⟩ + 1 else 0)]
    refine Finset.sum_congr rfl fun a _ => by simp [a.property]
  let g : Fin M → α := fun t => L.get (Fin.cast hL_len.symm t)
  have hL_sorted : L.Pairwise (· ≤ ·) := by
    have hsort : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      split_ifs
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · exact List.Pairwise.nil
    · refine hsort.imp_of_mem ?_
      intro a b _ _ hab x hx y hy
      split_ifs at hx hy
      · rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
        exact hab
      · simp at hy
      · simp at hx
      · simp at hx
  have hg_mono : Monotone g := by
    intro t₁ t₂ ht
    by_cases heq : t₁ = t₂
    · subst heq; exact le_rfl
    · have hlt : (Fin.cast hL_len.symm t₁).val < (Fin.cast hL_len.symm t₂).val :=
        lt_of_le_of_ne ht (by intro h; exact heq (Fin.ext h))
      exact List.pairwise_iff_get.mp hL_sorted _ _ hlt
  have hg_mem : ∀ t, g t ∈ s := by
    intro t
    have hmem : g t ∈ L := List.get_mem L _
    rw [List.mem_flatMap] at hmem
    obtain ⟨a, ha_sort, ha_rep⟩ := hmem
    have has : a ∈ s := (Finset.mem_sort (· ≤ ·)).mp ha_sort
    simp only [has, ↓reduceDIte, List.mem_replicate] at ha_rep
    rwa [ha_rep.2]
  have hg_card : ∀ a : ↥s, (Finset.univ.filter fun t : Fin M => g t = a.val).card = f a + 1 := by
    intro a
    have hcount : (Finset.univ.filter fun t : Fin M => g t = a.val).card = L.count a.val := by
      have h1 : (Finset.univ.filter fun t : Fin M => g t = a.val).card =
          (Finset.univ.filter fun t : Fin L.length => L.get t = a.val).card := by
        refine Finset.card_bij (fun t _ => Fin.cast hL_len.symm t) ?_ ?_ ?_
        · intro t ht; simpa [g] using ht
        · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro t ht; exact ⟨Fin.cast hL_len t, by simpa [g] using ht, by ext; simp⟩
      rw [h1]
      exact card_fin_get_eq_count L a.val
    rw [hcount]
    simp only [L, List.count_flatMap]
    have hsum_list :
        ((s.sort (· ≤ ·)).map (List.count a.val ∘ fun b =>
          if hb : b ∈ s then List.replicate (f ⟨b, hb⟩ + 1) b else [])).sum =
        ∑ b ∈ s, List.count a.val (if hb : b ∈ s then List.replicate (f ⟨b, hb⟩ + 1) b else []) :=
      list_sum_map_sort s (fun b => List.count a.val (if hb : b ∈ s then List.replicate (f ⟨b, hb⟩ + 1) b else []))
    rw [hsum_list, Finset.sum_eq_single a.val]
    · simp [a.property]
    · intro b hb hba
      simp [hb, List.count_replicate, hba]
    · intro hnot; exact absurd a.property hnot
  exact ⟨g, hg_mono, hg_mem, hg_card⟩

lemma monotone_eq_of_card_eq {α : Type*} [LinearOrder α] {M : ℕ} {g₁ g₂ : Fin M → α}
    (h₁ : Monotone g₁) (h₂ : Monotone g₂)
    (hcard : ∀ a : α, (Finset.univ.filter fun t => g₁ t = a).card =
      (Finset.univ.filter fun t => g₂ t = a).card) :
    g₁ = g₂ := by
  classical
  ext t
  by_contra hne
  have hlt_or : g₁ t < g₂ t ∨ g₂ t < g₁ t := lt_or_gt_of_ne hne
  have step : ∀ {f₁ f₂ : Fin M → α}, Monotone f₁ → Monotone f₂ →
      (∀ a, (Finset.univ.filter fun s => f₁ s = a).card =
        (Finset.univ.filter fun s => f₂ s = a).card) →
      ∀ s : Fin M, ¬ f₁ s < f₂ s := by
    intro f₁ f₂ hf₁ hf₂ hc s hlt
    let a := f₁ s
    have hle_eq : (Finset.univ.filter fun u => f₁ u ≤ a).card =
        (Finset.univ.filter fun u => f₂ u ≤ a).card := by
      let S := (Finset.univ.image f₁ ∪ Finset.univ.image f₂).filter (· ≤ a)
      have hA : (Finset.univ.filter fun u => f₁ u ≤ a).card =
          ∑ x ∈ S, (Finset.univ.filter fun u => f₁ u = x).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            S, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hu; exact ⟨f₁ u, ⟨Or.inl ⟨u, rfl⟩, hu⟩, rfl⟩
          · rintro ⟨x, ⟨_, hxa⟩, rfl⟩; exact hxa
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          exact hxy (hu1.2.symm.trans hu2.2)
      have hB : (Finset.univ.filter fun u => f₂ u ≤ a).card =
          ∑ x ∈ S, (Finset.univ.filter fun u => f₂ u = x).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            S, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hu; exact ⟨f₂ u, ⟨Or.inr ⟨u, rfl⟩, hu⟩, rfl⟩
          · rintro ⟨x, ⟨_, hxa⟩, rfl⟩; exact hxa
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          exact hxy (hu1.2.symm.trans hu2.2)
      rw [hA, hB]
      exact Finset.sum_congr rfl fun x _ => hc x
    have h1 : s.val + 1 ≤ (Finset.univ.filter fun u => f₁ u ≤ a).card := by
      have hsub : Finset.Iic s ⊆ Finset.univ.filter fun u => f₁ u ≤ a := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf₁ (Finset.mem_Iic.mp hu)
      have hcardIic : (Finset.Iic s).card = s.val + 1 := by
        rw [Fin.card_Iic]
      rw [← hcardIic]
      exact Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun u => f₂ u ≤ a).card ≤ s.val := by
      have hsub : Finset.univ.filter (fun u => f₂ u ≤ a) ⊆ Finset.Iio s := by
        intro u hu
        rw [Finset.mem_Iio]
        by_contra hge
        have hle' : s ≤ u := not_lt.mp hge
        have : a < f₂ u := lt_of_lt_of_le hlt (hf₂ hle')
        have hu' : f₂ u ≤ a := (Finset.mem_filter.mp hu).2
        exact not_lt_of_ge hu' this
      have hcardIio : (Finset.Iio s).card = s.val := by
        rw [Fin.card_Iio]
      rw [← hcardIio]
      exact Finset.card_le_card hsub
    omega
  rcases hlt_or with h | h
  · exact step h₁ h₂ hcard t h
  · exact step h₂ h₁ (fun a => (hcard a).symm) t h

/-- Wrapper around elements of a chain `C` so `LinearOrder` via `Before` never clashes with `Subtype.preorder`. -/
structure ChainElem {n : ℕ} (C : Finset (Column n)) where
  val : Column n
  mem : val ∈ C

lemma ChainElem.ext {n : ℕ} {C : Finset (Column n)} {a b : ChainElem C} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

lemma ChainElem.ext_iff {n : ℕ} {C : Finset (Column n)} {a b : ChainElem C} : a = b ↔ a.val = b.val :=
  ⟨congrArg ChainElem.val, ChainElem.ext⟩

instance {n : ℕ} (C : Finset (Column n)) : DecidableEq (ChainElem C) := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp [ChainElem.ext_iff])

instance {n : ℕ} (C : Finset (Column n)) : Fintype (ChainElem C) :=
  Fintype.ofEquiv ↥C
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.mem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable abbrev chainLinearOrder {n : ℕ} {C : Finset (Column n)}
    (hchain : ∀ a ∈ C, ∀ b ∈ C, Before a b ∨ Before b a) : LinearOrder (ChainElem C) where
  le := fun a b => Before a.val b.val
  lt := fun a b => Before a.val b.val ∧ ¬ Before b.val a.val
  le_refl := fun a => before_refl a.val
  le_trans := fun _ _ _ h1 h2 => before_trans h1 h2
  le_antisymm := fun _ _ h1 h2 => ChainElem.ext (before_antisymm h1 h2)
  le_total := fun a b => hchain a.val a.mem b.val b.mem
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := inferInstance

/-- On a chain `C ∈ supports n`, `Before` restricts to a linear order on each fiber `fiber color C i`. -/
noncomputable def multichainEquivMonotoneColumns (r : ℕ) (m : Fin r → ℕ) :
    Multichain (supports (r + 1)) color m ≃ MonotoneColumns r m := by
  classical
  -- Map `MonotoneColumns → Multichain`
  let toMC : MonotoneColumns r m → Multichain (supports (r + 1)) color m := fun mc =>
    let C : Finset (Column (r + 1)) := Finset.univ.biUnion fun i => Finset.univ.image (mc.col i)
    have hC_mem : C ∈ supports (r + 1) := by
      unfold supports
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro a ha b hb
      simp only [C, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at ha hb
      obtain ⟨i₁, t₁, rfl⟩ := ha
      obtain ⟨i₂, t₂, rfl⟩ := hb
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact Or.inr (mc.before_cross i₁ i₂ hlt t₁ t₂)
      · rcases le_total t₁ t₂ with hle | hle
        · exact Or.inl (mc.mono_same i₁ t₁ t₂ hle)
        · exact Or.inr (mc.mono_same i₁ t₂ t₁ hle)
      · exact Or.inl (mc.before_cross i₂ i₁ hgt t₂ t₁)
    have hfib : ∀ i : Fin r, fiber color C i = Finset.univ.image (mc.col i) := by
      intro i
      ext c
      simp only [fiber, C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, true_and]
      constructor
      · rintro ⟨⟨j, t, rfl⟩, hcol⟩
        have hji : j = i := (mc.col_color j t).symm.trans hcol
        subst hji
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟨i, t, rfl⟩, mc.col_color i t⟩
    let f : (i : Fin r) → Repeats (↥(fiber color C i)) (m i) := fun i =>
      ⟨fun c => (Finset.univ.filter fun t : Fin (m i) => mc.col i t = c.val).card - 1, by
        have hpos : ∀ c : ↥(fiber color C i),
            1 ≤ (Finset.univ.filter fun t : Fin (m i) => mc.col i t = c.val).card := by
          intro c
          have hc : c.val ∈ Finset.univ.image (mc.col i) := by rw [← hfib i]; exact c.property
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hc
          exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
        have hsub : ∑ c : ↥(fiber color C i),
            ((Finset.univ.filter fun t : Fin (m i) => mc.col i t = c.val).card - 1 + 1) =
            ∑ c ∈ fiber color C i,
              (Finset.univ.filter fun t : Fin (m i) => mc.col i t = c).card := by
          rw [← Finset.sum_coe_sort (fiber color C i)]
          refine Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hpos c)
        rw [hsub, hfib i, ← Finset.card_biUnion]
        · have huniv : (Finset.univ.image (mc.col i)).biUnion
              (fun c => Finset.univ.filter fun t : Fin (m i) => mc.col i t = c) = Finset.univ := by
            ext t; simp
          rw [huniv, Finset.card_fin]
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_filter] at ht1 ht2
          exact hab (ht1.2.symm.trans ht2.2)⟩
    ⟨⟨C, hC_mem⟩, f⟩
  let mkSorted : ∀ {C : Finset (Column (r + 1))} (hC : C ∈ supports (r + 1))
      (f : (i : Fin r) → Repeats (↥(fiber color C i)) (m i)) (i : Fin r),
      @Subtype (Fin (m i) → ChainElem C) (fun g =>
        letI : LinearOrder (ChainElem C) := chainLinearOrder (Finset.mem_filter.mp hC).2
        Monotone g ∧ (∀ t, g t ∈ (Finset.univ : Finset (ChainElem C)).filter fun c => @color (r + 1) c.val = i) ∧
        ∀ a : ↥((Finset.univ : Finset (ChainElem C)).filter fun c => @color (r + 1) c.val = i),
          (Finset.univ.filter fun t => g t = a.val).card =
            (f i).val ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.mem, (Finset.mem_filter.mp a.property).2⟩⟩ + 1) :=
    fun {C} hC f i =>
      letI : LinearOrder (ChainElem C) := chainLinearOrder (Finset.mem_filter.mp hC).2
      let sFib : Finset (ChainElem C) :=
        (Finset.univ : Finset (ChainElem C)).filter fun c => @color (r + 1) c.val = i
      let e : ↥sFib ≃ ↥(fiber color C i) :=
        { toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.mem, (Finset.mem_filter.mp x.property).2⟩⟩
          invFun := fun y => ⟨⟨y.val, (Finset.mem_filter.mp y.property).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.property).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      sortByCard sFib (fun a => (f i).val (e a)) ((Fintype.sum_equiv e _ _ fun _ => rfl).trans (f i).property)
  let fromMC : Multichain (supports (r + 1)) color m → MonotoneColumns r m := fun ⟨⟨C, hC⟩, f⟩ =>
    let hchain : ∀ a ∈ C, ∀ b ∈ C, Before a b ∨ Before b a := (Finset.mem_filter.mp hC).2
    { col := fun i t => ((mkSorted hC f i).val t).val
      col_color := fun i t => (Finset.mem_filter.mp ((mkSorted hC f i).property.2.1 t)).2
      mono_same := fun i t₁ t₂ ht => (mkSorted hC f i).property.1 ht
      before_cross := fun i₁ i₂ hlt t₁ t₂ => by
        have h1mem : ((mkSorted hC f i₁).val t₁).val ∈ C := ((mkSorted hC f i₁).val t₁).mem
        have h2mem : ((mkSorted hC f i₂).val t₂).val ∈ C := ((mkSorted hC f i₂).val t₂).mem
        rcases hchain _ h2mem _ h1mem with h | h
        · exact h
        · exfalso
          have hc1 : color ((mkSorted hC f i₁).val t₁).val = i₁ :=
            (Finset.mem_filter.mp ((mkSorted hC f i₁).property.2.1 t₁)).2
          have hc2 : color ((mkSorted hC f i₂).val t₂).val = i₂ :=
            (Finset.mem_filter.mp ((mkSorted hC f i₂).property.2.1 t₂)).2
          have hcard1 : ((mkSorted hC f i₁).val t₁).val.val.card = i₁.val + 1 := by
            have := congrArg Fin.val hc1
            have hp := ((mkSorted hC f i₁).val t₁).val.property.1
            dsimp [color] at this; omega
          have hcard2 : ((mkSorted hC f i₂).val t₂).val.val.card = i₂.val + 1 := by
            have := congrArg Fin.val hc2
            have hp := ((mkSorted hC f i₂).val t₂).val.property.1
            dsimp [color] at this; omega
          have hle := h.1
          have hltv : i₁.val < i₂.val := hlt
          omega }
  refine
    { toFun := fromMC
      invFun := toMC
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨C, hC⟩, f⟩
    have hC_eq : (toMC (fromMC ⟨⟨C, hC⟩, f⟩)).1.val = C := by
      ext c
      simp only [toMC, fromMC, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
      constructor
      · rintro ⟨i, t, rfl⟩
        exact ((mkSorted hC f i).val t).mem
      · intro hc
        let i := color c
        have hmem_s : (⟨c, hc⟩ : ChainElem C) ∈
            (Finset.univ : Finset (ChainElem C)).filter fun x => @color (r + 1) x.val = i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hcard_pos : 0 < (Finset.univ.filter fun t => (mkSorted hC f i).val t = ⟨c, hc⟩).card := by
          rw [(mkSorted hC f i).property.2.2 ⟨⟨c, hc⟩, hmem_s⟩]
          exact Nat.succ_pos _
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
        exact ⟨i, t, congrArg ChainElem.val (Finset.mem_filter.mp ht).2⟩
    have hheq_mc : ∀ {S₁ S₂ : {C // C ∈ supports (r + 1)}} (hS : S₁ = S₂)
        (g₁ : (i : Fin r) → Repeats (↥(fiber (@color (r + 1)) S₁.val i)) (m i))
        (g₂ : (i : Fin r) → Repeats (↥(fiber (@color (r + 1)) S₂.val i)) (m i)),
        (∀ (i : Fin r) (c : Column (r + 1))
          (hc₁ : c ∈ fiber (@color (r + 1)) S₁.val i) (hc₂ : c ∈ fiber (@color (r + 1)) S₂.val i),
          (g₁ i).val ⟨c, hc₁⟩ = (g₂ i).val ⟨c, hc₂⟩) →
        HEq g₁ g₂ := by
      rintro S₁ _ rfl g₁ g₂ h
      exact heq_of_eq (funext fun i => Subtype.ext (funext fun ⟨c, hc⟩ => h i c hc hc))
    refine Sigma.ext (Subtype.ext hC_eq) (hheq_mc (Subtype.ext hC_eq) _ _ fun i c hc₁ hc₂ => ?_)
    have hcC : c ∈ C := (Finset.mem_filter.mp hc₂).1
    have hci : color c = i := (Finset.mem_filter.mp hc₂).2
    have hmem_s : (⟨c, hcC⟩ : ChainElem C) ∈
        (Finset.univ : Finset (ChainElem C)).filter fun x => @color (r + 1) x.val = i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
    have hcard_eq :
        (Finset.univ.filter fun t : Fin (m i) => (fromMC ⟨⟨C, hC⟩, f⟩).col i t = c).card =
          (f i).val ⟨c, hc₂⟩ + 1 := by
      have hfilt : (Finset.univ.filter fun t : Fin (m i) => ((mkSorted hC f i).val t).val = c) =
          (Finset.univ.filter fun t : Fin (m i) => (mkSorted hC f i).val t = ⟨c, hcC⟩) := by
        ext t; simp [ChainElem.ext_iff]
      change (Finset.univ.filter fun t : Fin (m i) => ((mkSorted hC f i).val t).val = c).card = _
      rw [hfilt, (mkSorted hC f i).property.2.2 ⟨⟨c, hcC⟩, hmem_s⟩]
    change (Finset.univ.filter fun t : Fin (m i) => (fromMC ⟨⟨C, hC⟩, f⟩).col i t = c).card - 1 =
      (f i).val ⟨c, hc₂⟩
    rw [hcard_eq]
    omega
  · intro mc
    apply monotoneColumns_ext
    funext i
    let C := (toMC mc).1.val
    have hC := (toMC mc).1.property
    let _instLO : LinearOrder (ChainElem C) := chainLinearOrder (Finset.mem_filter.mp hC).2
    let g₁ : Fin (m i) → ChainElem C := (mkSorted hC (toMC mc).2 i).val
    let g₂ : Fin (m i) → ChainElem C := fun t =>
      ⟨mc.col i t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩⟩
    have hg₁_mono : Monotone g₁ := (mkSorted hC (toMC mc).2 i).property.1
    have hg₂_mono : Monotone g₂ := fun t₁ t₂ ht => mc.mono_same i t₁ t₂ ht
    have hcard_eq : ∀ a : ChainElem C,
        (Finset.univ.filter fun t => g₁ t = a).card =
        (Finset.univ.filter fun t => g₂ t = a).card := by
      intro a
      by_cases ha : @color (r + 1) a.val = i
      · have ha_fib : a.val ∈ fiber color C i := Finset.mem_filter.mpr ⟨a.mem, ha⟩
        have hpos : 1 ≤ (Finset.univ.filter fun t : Fin (m i) => mc.col i t = a.val).card := by
          have ha_img : a.val ∈ Finset.univ.image (mc.col i) := by
            have hbi := Finset.mem_biUnion.mp a.mem
            obtain ⟨j, _, hj⟩ := hbi
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hj
            have hji : j = i := by rw [← ha, ← ht, mc.col_color]
            subst hji
            exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ha_img
          exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
        have ha_s : a ∈ (Finset.univ : Finset (ChainElem C)).filter fun x => @color (r + 1) x.val = i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        have h1 : (Finset.univ.filter fun t => g₁ t = a).card =
            ((toMC mc).2 i).val ⟨a.val, ha_fib⟩ + 1 :=
          (mkSorted hC (toMC mc).2 i).property.2.2 ⟨a, ha_s⟩
        have h2 : (Finset.univ.filter fun t => g₂ t = a).card =
            (Finset.univ.filter fun t : Fin (m i) => mc.col i t = a.val).card := by
          congr 1; ext t; simp [g₂, ChainElem.ext_iff]
        rw [h1, h2]
        change ((Finset.univ.filter fun t : Fin (m i) => mc.col i t = a.val).card - 1) + 1 = _
        exact Nat.sub_add_cancel hpos
      · have h1 : (Finset.univ.filter fun t => g₁ t = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _ hEq
          have hcol : @color (r + 1) (g₁ t).val = i :=
            (Finset.mem_filter.mp ((mkSorted hC (toMC mc).2 i).property.2.1 t)).2
          rw [hEq] at hcol
          exact ha hcol
        have h2 : (Finset.univ.filter fun t => g₂ t = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _ hEq
          have hcol := mc.col_color i t
          have hval : mc.col i t = a.val := congrArg ChainElem.val hEq
          rw [hval] at hcol
          exact ha hcol
        rw [h1, h2]
    have hg_eq : g₁ = g₂ := monotone_eq_of_card_eq hg₁_mono hg₂_mono hcard_eq
    funext t
    exact congrArg ChainElem.val (congrFun hg_eq t)

/-! ### Section 3: Gelfand–Tsetlin column-peeling bijection -/

/-- Next height multiplicity vector after peeling `k i` copies of `Fin.last r` from height `i + 1`. -/
def nextM {r : ℕ} (m : Fin (r + 1) → ℕ) (k : (i : Fin (r + 1)) → Fin (m i + 1)) : Fin r → ℕ :=
  fun j => (k j.succ).val + (m j.castSucc - (k j.castSucc).val)

lemma last_mem_of_before {n : ℕ} {a b : Column (n + 1)} (hcard : a.val.card = b.val.card)
    (hab : Before a b) (hmem : Fin.last n ∈ a.val) : Fin.last n ∈ b.val := by
  have hpos : 0 < a.val.card := a.property.1
  let lastIdx : Fin a.val.card := ⟨a.val.card - 1, by omega⟩
  have ha_last : entries a lastIdx = Fin.last n := by
    have hmem_range : Fin.last n ∈ Set.range (entries a) := by
      simpa [entries, Finset.range_orderEmbOfFin] using hmem
    obtain ⟨j, hj⟩ := hmem_range
    have hj_le : j ≤ lastIdx := by
      change j.val ≤ a.val.card - 1; omega
    have hle : entries a j ≤ entries a lastIdx := (entries a).monotone hj_le
    rw [hj] at hle
    exact le_antisymm (Fin.le_last _) hle
  obtain ⟨_, hle⟩ := hab
  have hb_ge : entries a lastIdx ≤ entries b (Fin.cast hcard lastIdx) := by
    have h := hle (Fin.cast hcard lastIdx)
    simpa [Fin.castLE] using h
  rw [ha_last] at hb_ge
  have hb_eq : entries b (Fin.cast hcard lastIdx) = Fin.last n :=
    le_antisymm (Fin.le_last _) hb_ge
  rw [← hb_eq]
  exact Finset.orderEmbOfFin_mem b.val rfl _

/-- Cast a column of `Fin r` into `Fin (r + 1)` via `Fin.castSucc`. -/
def embedCol {r : ℕ} (c : Column r) : Column (r + 1) :=
  ⟨c.val.map Fin.castSuccEmb, by
    rw [Finset.card_map]
    exact ⟨c.property.1, lt_trans c.property.2 (Nat.lt_succ_self r)⟩⟩

lemma card_embedCol {r : ℕ} (c : Column r) : (embedCol c).val.card = c.val.card :=
  Finset.card_map _

lemma entries_embedCol {r : ℕ} (c : Column r) (j : Fin (embedCol c).val.card) :
    entries (embedCol c) j =
      (entries c (Fin.cast (card_embedCol c) j)).castSucc := by
  have hcard : (embedCol c).val.card = c.val.card := card_embedCol c
  let e : Fin c.val.card ↪o Fin (r + 1) :=
    OrderEmbedding.ofStrictMono (fun k => (entries c k).castSucc)
      (fun a b hab => Fin.castSucc_lt_castSucc_iff.mpr ((entries c).strictMono hab))
  have heq : (embedCol c).val.orderEmbOfFin hcard = e :=
    (Finset.orderEmbOfFin_unique' hcard (f := e) (fun k =>
      Finset.mem_map.mpr ⟨entries c k, Finset.orderEmbOfFin_mem c.val rfl k, rfl⟩)).symm
  have h1 : entries (embedCol c) j =
      (embedCol c).val.orderEmbOfFin hcard (Fin.cast hcard j) := by
    unfold entries
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  rw [h1, heq]
  rfl

/-- Cast a column of `Fin r` into `Fin (r + 1)` and adjoin `Fin.last r`. -/
def liftCol {r : ℕ} (c : Column r) : Column (r + 1) :=
  ⟨insert (Fin.last r) (c.val.map Fin.castSuccEmb), by
    have hnot : Fin.last r ∉ c.val.map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    exact ⟨Nat.succ_pos _, Nat.add_lt_add_right c.property.2 1⟩⟩

lemma card_liftCol {r : ℕ} (c : Column r) : (liftCol c).val.card = c.val.card + 1 := by
  have hnot : Fin.last r ∉ c.val.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  simp [liftCol, Finset.card_insert_of_notMem hnot]

lemma entries_liftCol_castSucc {r : ℕ} (c : Column r) (j : Fin c.val.card) :
    entries (liftCol c) (Fin.cast (card_liftCol c).symm j.castSucc) = (entries c j).castSucc := by
  have hcard := card_liftCol c
  let e : Fin (c.val.card + 1) ↪o Fin (r + 1) :=
    OrderEmbedding.ofStrictMono
      (fun k : Fin (c.val.card + 1) =>
        if hk : k.val < c.val.card then (entries c ⟨k.val, hk⟩).castSucc else Fin.last r)
      (by
        intro a b hab
        change a.val < b.val at hab
        dsimp only
        split_ifs with ha hb hb
        · exact Fin.castSucc_lt_castSucc_iff.mpr ((entries c).strictMono (by exact hab))
        · exact Fin.castSucc_lt_last _
        · omega
        · omega)
  have hrange : ∀ k, e k ∈ (liftCol c).val := by
    intro k
    change (if hk : k.val < c.val.card then (entries c ⟨k.val, hk⟩).castSucc else Fin.last r) ∈ _
    split_ifs with hk
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem c.val rfl _, rfl⟩)
    · exact Finset.mem_insert_self _ _
  have heq : (liftCol c).val.orderEmbOfFin hcard = e :=
    (Finset.orderEmbOfFin_unique' hcard (f := e) hrange).symm
  have h1 : entries (liftCol c) (Fin.cast hcard.symm j.castSucc) =
      (liftCol c).val.orderEmbOfFin hcard j.castSucc := by
    unfold entries
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
  rw [h1, heq]
  change (if hk : j.castSucc.val < c.val.card then _ else _) = _
  simp [j.isLt]

lemma entries_liftCol_last {r : ℕ} (c : Column r) :
    entries (liftCol c) (Fin.cast (card_liftCol c).symm (Fin.last c.val.card)) = Fin.last r := by
  have hcard := card_liftCol c
  have hmem : Fin.last r ∈ (liftCol c).val := Finset.mem_insert_self _ _
  have hrange : Fin.last r ∈ Set.range (entries (liftCol c)) := by
    simpa [entries, Finset.range_orderEmbOfFin] using hmem
  obtain ⟨j, hj⟩ := hrange
  have hj_le : j ≤ Fin.cast hcard.symm (Fin.last c.val.card) := by
    change j.val ≤ c.val.card
    have := j.isLt; omega
  have hle := (entries (liftCol c)).monotone hj_le
  rw [hj] at hle
  exact le_antisymm (Fin.le_last _) hle

/-- The full column `{0, ..., r - 1}` inside `Fin (r + 1)` (height `r`, no `Fin.last r`). -/
def fullCol (r : ℕ) (hr : 0 < r) : Column (r + 1) :=
  ⟨Finset.univ.map Fin.castSuccEmb, by
    rw [Finset.card_map, Finset.card_fin]
    exact ⟨hr, Nat.lt_succ_self r⟩⟩

lemma entries_fullCol {r : ℕ} (hr : 0 < r) (j : Fin (fullCol r hr).val.card) :
    (entries (fullCol r hr) j).val = j.val := by
  have hcard : (fullCol r hr).val.card = r := by simp [fullCol]
  let e : Fin r ↪o Fin (r + 1) :=
    OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h)
  have heq : (fullCol r hr).val.orderEmbOfFin hcard = e :=
    (Finset.orderEmbOfFin_unique' hcard (f := e)
      (fun k => Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)).symm
  have h1 : entries (fullCol r hr) j =
      (fullCol r hr).val.orderEmbOfFin hcard (Fin.cast hcard j) := by
    unfold entries
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  rw [h1, heq]
  rfl

/-- The singleton column `{Fin.last r}` inside `Fin (r + 1)` (height `1`). -/
def topSingletonCol (r : ℕ) (hr : 0 < r) : Column (r + 1) :=
  ⟨{Fin.last r}, by simp; omega⟩

lemma before_fullCol {r : ℕ} (hr : 0 < r) (b : Column (r + 1)) : Before (fullCol r hr) b := by
  have hcard : (fullCol r hr).val.card = r := by simp [fullCol]
  have hle : b.val.card ≤ (fullCol r hr).val.card := by
    have := b.property.2; omega
  refine ⟨hle, fun j => ?_⟩
  change (entries (fullCol r hr) (Fin.castLE hle j)).val ≤ (entries b j).val
  rw [entries_fullCol hr]
  exact entries_ge_idx b j

lemma before_topSingletonCol {r : ℕ} (hr : 0 < r) (a : Column (r + 1)) :
    Before a (topSingletonCol r hr) := by
  have hcard : (topSingletonCol r hr).val.card = 1 := by simp [topSingletonCol]
  have hle : (topSingletonCol r hr).val.card ≤ a.val.card := by
    have := a.property.1; omega
  refine ⟨hle, fun j => ?_⟩
  have hj : entries (topSingletonCol r hr) j = Fin.last r := by
    have hmem := Finset.orderEmbOfFin_mem (topSingletonCol r hr).val rfl j
    unfold entries
    simpa [topSingletonCol] using hmem
  rw [hj]
  exact Fin.le_last _

/-- Strip `Fin.last r` (if absent, just uncast) from a column of `Fin (r + 1)` to get a column of `Fin r`. -/
def unembedCol {r : ℕ} (c : Column (r + 1)) (hnot : Fin.last r ∉ c.val) (hlt : c.val.card < r) :
    Column r :=
  ⟨Finset.univ.filter (fun y : Fin r => y.castSucc ∈ c.val), by
    have himg : (Finset.univ.filter (fun y : Fin r => y.castSucc ∈ c.val)).map
        Fin.castSuccEmb = c.val := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hne : x ≠ Fin.last r := fun h => hnot (h ▸ hx)
        exact ⟨x.castPred hne, by simpa using hx, by simp⟩
    have hcard : (Finset.univ.filter (fun y : Fin r => y.castSucc ∈ c.val)).card = c.val.card := by
      rw [← Finset.card_map Fin.castSuccEmb, himg]
    rw [hcard]
    exact ⟨c.property.1, hlt⟩⟩

lemma embed_unembedCol {r : ℕ} (c : Column (r + 1)) (hnot : Fin.last r ∉ c.val)
    (hlt : c.val.card < r) : embedCol (unembedCol c hnot hlt) = c := by
  apply Subtype.ext
  ext x
  simp only [embedCol, unembedCol, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    have hne : x ≠ Fin.last r := fun h => hnot (h ▸ hx)
    exact ⟨x.castPred hne, by simpa using hx, by simp⟩

lemma unembed_embedCol {r : ℕ} (c : Column r) :
    unembedCol (embedCol c) (by simp [embedCol, Fin.castSucc_ne_last])
      (by simpa [embedCol] using c.property.2) = c := by
  apply Subtype.ext
  ext x
  simp [embedCol, unembedCol]

def unliftCol {r : ℕ} (c : Column (r + 1)) (hmem : Fin.last r ∈ c.val) (hgt : 1 < c.val.card) :
    Column r :=
  ⟨Finset.univ.filter (fun y : Fin r => y.castSucc ∈ c.val), by
    have himg : (Finset.univ.filter (fun y : Fin r => y.castSucc ∈ c.val)).map
        Fin.castSuccEmb = c.val.erase (Fin.last r) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨Fin.castSucc_ne_last y, hy⟩
      · rintro ⟨hne, hx⟩
        exact ⟨x.castPred hne, by simpa using hx, by simp⟩
    have hcard : (Finset.univ.filter (fun y : Fin r => y.castSucc ∈ c.val)).card = c.val.card - 1 := by
      rw [← Finset.card_map Fin.castSuccEmb, himg, Finset.card_erase_of_mem hmem]
    rw [hcard]
    have hlt := c.property.2
    omega⟩

lemma lift_unliftCol {r : ℕ} (c : Column (r + 1)) (hmem : Fin.last r ∈ c.val)
    (hgt : 1 < c.val.card) : liftCol (unliftCol c hmem hgt) = c := by
  apply Subtype.ext
  ext x
  simp only [liftCol, unliftCol, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
  constructor
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact hmem
    · exact hy
  · intro hx
    by_cases hlast : x = Fin.last r
    · exact Or.inl hlast
    · exact Or.inr ⟨x.castPred hlast, by simpa using hx, by simp⟩

lemma unlift_liftCol {r : ℕ} (c : Column r) :
    unliftCol (liftCol c) (Finset.mem_insert_self _ _)
      (by rw [card_liftCol]; have := c.property.1; omega) = c := by
  apply Subtype.ext
  ext x
  simp [liftCol, unliftCol, Fin.castSucc_ne_last]

lemma before_of_embed_embed {r : ℕ} {a b : Column r} :
    Before (embedCol a) (embedCol b) ↔ Before a b := by
  have ha := card_embedCol a
  have hb := card_embedCol b
  constructor
  · rintro ⟨hle, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    have h := hf (Fin.cast hb.symm j)
    rw [entries_embedCol, entries_embedCol] at h
    have hle' := Fin.castSucc_le_castSucc_iff.mp h
    have ha_idx : Fin.cast (card_embedCol a) (Fin.castLE hle (Fin.cast hb.symm j)) = Fin.castLE (by omega) j := by
      ext; simp
    have hb_idx : Fin.cast (card_embedCol b) (Fin.cast hb.symm j) = j := by ext; simp
    rwa [ha_idx, hb_idx] at hle'
  · rintro ⟨hle, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    rw [entries_embedCol, entries_embedCol]
    have ha_idx : Fin.cast (card_embedCol a) (Fin.castLE (by omega : (embedCol b).val.card ≤ (embedCol a).val.card) j) =
        Fin.castLE hle (Fin.cast (card_embedCol b) j) := by ext; simp
    rw [ha_idx]
    exact Fin.castSucc_le_castSucc_iff.mpr (hf (Fin.cast (card_embedCol b) j))

lemma before_of_lift_lift {r : ℕ} {a b : Column r} :
    Before (liftCol a) (liftCol b) ↔ Before a b := by
  have ha := card_liftCol a
  have hb := card_liftCol b
  constructor
  · rintro ⟨hle, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    have h := hf (Fin.cast hb.symm j.castSucc)
    have hleft : Fin.castLE hle (Fin.cast hb.symm j.castSucc) =
        Fin.cast ha.symm (Fin.castLE (by omega) j).castSucc := by ext; simp
    rw [hleft, entries_liftCol_castSucc, entries_liftCol_castSucc] at h
    exact Fin.castSucc_le_castSucc_iff.mp h
  · rintro ⟨hle, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    by_cases hj : j.val < b.val.card
    · have hjb : j = Fin.cast hb.symm (⟨j.val, hj⟩ : Fin b.val.card).castSucc := by ext; simp
      have hja : Fin.castLE (by omega : (liftCol b).val.card ≤ (liftCol a).val.card) j =
          Fin.cast ha.symm (Fin.castLE (by omega : b.val.card ≤ a.val.card) ⟨j.val, hj⟩).castSucc := by
        ext; simp
      have hR : entries (liftCol b) j = (entries b ⟨j.val, hj⟩).castSucc := by
        conv_lhs => rw [hjb]
        exact entries_liftCol_castSucc b ⟨j.val, hj⟩
      rw [hja, entries_liftCol_castSucc, hR]
      exact Fin.castSucc_le_castSucc_iff.mpr (hf ⟨j.val, hj⟩)
    · have hj_last : j = Fin.cast hb.symm (Fin.last b.val.card) := by
        ext; have := j.isLt; simp; omega
      rw [hj_last, entries_liftCol_last]
      exact Fin.le_last _

lemma before_of_lift_embed {r : ℕ} {a b : Column r} (hle : b.val.card ≤ a.val.card) :
    Before (liftCol a) (embedCol b) ↔ Before a b := by
  have ha := card_liftCol a
  have hb := card_embedCol b
  constructor
  · rintro ⟨_, hf⟩
    refine ⟨hle, fun j => ?_⟩
    have h := hf (Fin.cast hb.symm j)
    have hja : Fin.castLE (by omega : (embedCol b).val.card ≤ (liftCol a).val.card)
        (Fin.cast hb.symm j) = Fin.cast ha.symm (Fin.castLE hle j).castSucc := by ext; simp
    have hjb : Fin.cast (card_embedCol b) (Fin.cast hb.symm j) = j := by ext; simp
    rw [hja, entries_liftCol_castSucc, entries_embedCol, hjb] at h
    exact Fin.castSucc_le_castSucc_iff.mp h
  · rintro ⟨_, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    have hja : Fin.castLE (by omega : (embedCol b).val.card ≤ (liftCol a).val.card) j =
        Fin.cast ha.symm (Fin.castLE hle (Fin.cast (card_embedCol b) j)).castSucc := by ext; simp
    rw [hja, entries_liftCol_castSucc, entries_embedCol]
    exact Fin.castSucc_le_castSucc_iff.mpr (hf (Fin.cast (card_embedCol b) j))

lemma before_of_embed_lift {r : ℕ} {a b : Column r} (hle : b.val.card + 1 ≤ a.val.card) :
    Before (embedCol a) (liftCol b) ↔ Before a b := by
  have ha := card_embedCol a
  have hb := card_liftCol b
  constructor
  · rintro ⟨_, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    have h := hf (Fin.cast hb.symm j.castSucc)
    rw [entries_embedCol, entries_liftCol_castSucc] at h
    have hle' := Fin.castSucc_le_castSucc_iff.mp h
    have ha_idx : Fin.cast (card_embedCol a) (Fin.castLE (by omega : (liftCol b).val.card ≤ (embedCol a).val.card)
        (Fin.cast hb.symm j.castSucc)) = Fin.castLE (by omega) j := by ext; simp
    rwa [ha_idx] at hle'
  · rintro ⟨_, hf⟩
    refine ⟨by omega, fun j => ?_⟩
    by_cases hj : j.val < b.val.card
    · have hjb : j = Fin.cast hb.symm (⟨j.val, hj⟩ : Fin b.val.card).castSucc := by ext; simp
      have ha_idx : Fin.cast (card_embedCol a) (Fin.castLE (by omega : (liftCol b).val.card ≤ (embedCol a).val.card) j) =
          Fin.castLE (by omega : b.val.card ≤ a.val.card) ⟨j.val, hj⟩ := by ext; simp
      have hR : entries (liftCol b) j = (entries b ⟨j.val, hj⟩).castSucc := by
        conv_lhs => rw [hjb]
        exact entries_liftCol_castSucc b ⟨j.val, hj⟩
      rw [entries_embedCol, ha_idx, hR]
      exact Fin.castSucc_le_castSucc_iff.mpr (hf ⟨j.val, hj⟩)
    · have hj_last : j = Fin.cast hb.symm (Fin.last b.val.card) := by
        ext; have := j.isLt; simp; omega
      rw [hj_last, entries_liftCol_last]
      exact Fin.le_last _

/-- Count of columns of color `i` that contain the top element `Fin.last (r + 1)`. -/
def gtK {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m) :
    (i : Fin (r + 1)) → Fin (m i + 1) := fun i =>
  ⟨(Finset.univ.filter fun t : Fin (m i) => Fin.last (r + 1) ∈ (mc.col i t).val).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin (m i)))⟩

lemma gt_col_card {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m)
    (i : Fin (r + 1)) (t : Fin (m i)) : (mc.col i t).val.card = i.val + 1 := by
  have h := congrArg Fin.val (mc.col_color i t)
  have hp := (mc.col i t).property.1
  dsimp [color] at h
  omega

lemma gt_mem_last_iff {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m)
    (i : Fin (r + 1)) (t : Fin (m i)) :
    Fin.last (r + 1) ∈ (mc.col i t).val ↔ m i - (gtK mc i).val ≤ t.val := by
  have hup : ∀ t₁ t₂ : Fin (m i), t₁ ≤ t₂ →
      Fin.last (r + 1) ∈ (mc.col i t₁).val → Fin.last (r + 1) ∈ (mc.col i t₂).val := fun t₁ t₂ hle h1 =>
    last_mem_of_before ((gt_col_card mc i t₁).trans (gt_col_card mc i t₂).symm)
      (mc.mono_same i t₁ t₂ hle) h1
  let S := Finset.univ.filter fun u : Fin (m i) => Fin.last (r + 1) ∈ (mc.col i u).val
  have hScard : S.card = (gtK mc i).val := rfl
  have hSeq : S = Finset.univ.filter fun u : Fin (m i) => m i - (gtK mc i).val ≤ u.val := by
    by_cases hSne : S.Nonempty
    · let u₀ := S.min' hSne
      have hu₀ : u₀ ∈ S := S.min'_mem hSne
      have hS_Ici : S = Finset.Ici u₀ := by
        ext u
        simp only [Finset.mem_Ici]
        exact ⟨S.min'_le u, fun hle =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup u₀ u hle (Finset.mem_filter.mp hu₀).2⟩⟩
      have hu₀_val : u₀.val = m i - (gtK mc i).val := by
        have := u₀.isLt
        rw [hS_Ici, Fin.card_Ici] at hScard
        omega
      rw [hS_Ici]
      ext u
      simp [Finset.mem_Ici, Fin.le_def, hu₀_val]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hk0 : (gtK mc i).val = 0 := by rw [← hScard, hSne, Finset.card_empty]
      rw [hSne, hk0]
      ext u
      simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.sub_zero, false_iff, not_le]
      exact u.isLt
  simpa [S] using Finset.ext_iff.mp hSeq t

def gtToCol {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m)
    (j : Fin r) (t : Fin (nextM m (gtK mc) j)) : Column (r + 1) :=
  if ht : t.val < (gtK mc j.succ).val then
    let idx : Fin (m j.succ) := ⟨m j.succ - (gtK mc j.succ).val + t.val, by
      have hk := (gtK mc j.succ).isLt; omega⟩
    unliftCol (mc.col j.succ idx)
      ((gt_mem_last_iff mc j.succ idx).mpr (by simp [idx]))
      (by rw [gt_col_card]; simp)
  else
    let idx : Fin (m j.castSucc) := ⟨t.val - (gtK mc j.succ).val, by
      have htl := t.isLt; dsimp [nextM] at htl; omega⟩
    unembedCol (mc.col j.castSucc idx)
      (by
        rw [gt_mem_last_iff]
        have htl := t.isLt; dsimp [nextM] at htl; simp [idx]; omega)
      (by rw [gt_col_card]; exact Nat.add_lt_add_right j.isLt 1)

lemma gtToCol_card {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m)
    (j : Fin r) (t : Fin (nextM m (gtK mc) j)) : (gtToCol mc j t).val.card = j.val + 1 := by
  by_cases ht : t.val < (gtK mc j.succ).val
  · have h := card_liftCol (gtToCol mc j t)
    unfold gtToCol at h ⊢
    rw [dif_pos ht] at h ⊢
    dsimp only at h ⊢
    rw [lift_unliftCol, gt_col_card] at h
    simp at h; omega
  · have h := card_embedCol (gtToCol mc j t)
    unfold gtToCol at h ⊢
    rw [dif_neg ht] at h ⊢
    dsimp only at h ⊢
    rw [embed_unembedCol, gt_col_card] at h
    simpa using h.symm

lemma unembedCol_eq_of_eq {r : ℕ} {c₁ c₂ : Column (r + 1)} (h : c₁ = c₂)
    (h1 : Fin.last r ∉ c₁.val) (h2 : c₁.val.card < r)
    (h3 : Fin.last r ∉ c₂.val) (h4 : c₂.val.card < r) :
    unembedCol c₁ h1 h2 = unembedCol c₂ h3 h4 := by cases h; rfl

lemma unliftCol_eq_of_eq {r : ℕ} {c₁ c₂ : Column (r + 1)} (h : c₁ = c₂)
    (h1 : Fin.last r ∈ c₁.val) (h2 : 1 < c₁.val.card)
    (h3 : Fin.last r ∈ c₂.val) (h4 : 1 < c₂.val.card) :
    unliftCol c₁ h1 h2 = unliftCol c₂ h3 h4 := by cases h; rfl

lemma card_unembedCol {r : ℕ} (c : Column (r + 1)) (hnot : Fin.last r ∉ c.val) (hlt : c.val.card < r) :
    (unembedCol c hnot hlt).val.card = c.val.card := by
  have h := card_embedCol (unembedCol c hnot hlt)
  rw [embed_unembedCol] at h
  exact h.symm

lemma card_unliftCol {r : ℕ} (c : Column (r + 1)) (hmem : Fin.last r ∈ c.val) (hgt : 1 < c.val.card) :
    (unliftCol c hmem hgt).val.card = c.val.card - 1 := by
  have h := card_liftCol (unliftCol c hmem hgt)
  rw [lift_unliftCol] at h
  omega

def gtTo {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m) :
    (k : (i : Fin (r + 1)) → Fin (m i + 1)) × MonotoneColumns r (nextM m k) :=
  ⟨gtK mc,
    { col := gtToCol mc
      col_color := fun j t => by ext; simp only [color, gtToCol_card]; omega
      mono_same := fun j t₁ t₂ hle => by
        have hlev : t₁.val ≤ t₂.val := hle
        unfold gtToCol
        by_cases h1 : t₁.val < (gtK mc j.succ).val
        · rw [dif_pos h1]
          by_cases h2 : t₂.val < (gtK mc j.succ).val
          · rw [dif_pos h2, ← before_of_lift_lift, lift_unliftCol, lift_unliftCol]
            exact mc.mono_same j.succ _ _ (Fin.mk_le_mk.mpr (by omega))
          · rw [dif_neg h2]
            rw [← before_of_lift_embed (by rw [card_unembedCol, card_unliftCol, gt_col_card, gt_col_card]; simp),
              lift_unliftCol, embed_unembedCol]
            exact mc.before_cross j.castSucc j.succ Fin.castSucc_lt_succ _ _
        · have h2 : ¬ t₂.val < (gtK mc j.succ).val := by omega
          rw [dif_neg h1, dif_neg h2, ← before_of_embed_embed, embed_unembedCol, embed_unembedCol]
          exact mc.mono_same j.castSucc _ _ (Fin.mk_le_mk.mpr (by omega))
      before_cross := fun j₁ j₂ hlt t₁ t₂ => by
        have hltv : j₁.val < j₂.val := hlt
        unfold gtToCol
        by_cases h2 : t₂.val < (gtK mc j₂.succ).val
        · rw [dif_pos h2]
          by_cases h1 : t₁.val < (gtK mc j₁.succ).val
          · rw [dif_pos h1, ← before_of_lift_lift, lift_unliftCol, lift_unliftCol]
            exact mc.before_cross j₁.succ j₂.succ (Fin.succ_lt_succ_iff.mpr hlt) _ _
          · rw [dif_neg h1]
            rw [← before_of_lift_embed (by rw [card_unembedCol, card_unliftCol, gt_col_card, gt_col_card]; simp; omega),
              lift_unliftCol, embed_unembedCol]
            exact mc.before_cross j₁.castSucc j₂.succ
              (lt_trans Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr hlt)) _ _
        · rw [dif_neg h2]
          by_cases h1 : t₁.val < (gtK mc j₁.succ).val
          · rw [dif_pos h1]
            rw [← before_of_embed_lift (by rw [card_unembedCol, card_unliftCol, gt_col_card, gt_col_card]; simp; omega),
              embed_unembedCol, lift_unliftCol]
            by_cases heq : j₁.succ = j₂.castSucc
            · have hgen : ∀ (a b : Fin (r + 1)) (hab : a = b) (x : Fin (m a)) (y : Fin (m b)),
                  x.val ≤ y.val → Before (mc.col a x) (mc.col b y) := by
                rintro a _ rfl x y hxy; exact mc.mono_same a x y hxy
              refine hgen _ _ heq.symm _ _ ?_
              have htl := t₂.isLt; dsimp [nextM] at htl
              have hmeq : m j₂.castSucc = m j₁.succ := congrArg m heq.symm
              have hkeq : (gtK mc j₂.castSucc).val = (gtK mc j₁.succ).val :=
                congrArg (fun x => (gtK mc x).val) heq.symm
              dsimp only
              omega
            · have hlt2 : j₁.succ < j₂.castSucc := by
                change j₁.val + 1 < j₂.val
                have hne : j₁.val + 1 ≠ j₂.val := fun h => heq (Fin.ext h)
                omega
              exact mc.before_cross j₁.succ j₂.castSucc hlt2 _ _
          · rw [dif_neg h1, ← before_of_embed_embed, embed_unembedCol, embed_unembedCol]
            exact mc.before_cross j₁.castSucc j₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt) _ _ }⟩

def gtFromCol {r : ℕ} {m : Fin (r + 1) → ℕ}
    (k : (i : Fin (r + 1)) → Fin (m i + 1)) (mc' : MonotoneColumns r (nextM m k))
    (i : Fin (r + 1)) (t : Fin (m i)) : Column (r + 2) :=
  if ht : t.val < m i - (k i).val then
    if hi : i.val < r then
      let j : Fin r := ⟨i.val, hi⟩
      let idx : Fin (nextM m k j) := ⟨(k j.succ).val + t.val, by
        dsimp [nextM]; have hji : j.castSucc = i := Fin.ext rfl; rw [hji]; omega⟩
      embedCol (mc'.col j idx)
    else
      fullCol (r + 1) (Nat.succ_pos r)
  else
    if hi : 0 < i.val then
      let j : Fin r := ⟨i.val - 1, by omega⟩
      let idx : Fin (nextM m k j) := ⟨t.val - (m i - (k i).val), by
        dsimp [nextM]; have hji : j.succ = i := Fin.ext (by simp [j]; omega); rw [hji]
        have := t.isLt; omega⟩
      liftCol (mc'.col j idx)
    else
      topSingletonCol (r + 1) (Nat.succ_pos r)

lemma gtFrom_mc'_card {r : ℕ} {m : Fin (r + 1) → ℕ}
    (k : (i : Fin (r + 1)) → Fin (m i + 1)) (mc' : MonotoneColumns r (nextM m k))
    (j : Fin r) (t : Fin (nextM m k j)) : (mc'.col j t).val.card = j.val + 1 := by
  have h := congrArg Fin.val (mc'.col_color j t)
  have hp := (mc'.col j t).property.1
  dsimp [color] at h
  omega

lemma gtFromCol_card {r : ℕ} {m : Fin (r + 1) → ℕ}
    (k : (i : Fin (r + 1)) → Fin (m i + 1)) (mc' : MonotoneColumns r (nextM m k))
    (i : Fin (r + 1)) (t : Fin (m i)) : (gtFromCol k mc' i t).val.card = i.val + 1 := by
  unfold gtFromCol
  by_cases ht : t.val < m i - (k i).val
  · rw [dif_pos ht]
    by_cases hi : i.val < r
    · rw [dif_pos hi]; simp [embedCol, gtFrom_mc'_card]
    · rw [dif_neg hi]; simp [fullCol]; have := i.isLt; omega
  · rw [dif_neg ht]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi, card_liftCol, gtFrom_mc'_card]; simp; omega
    · rw [dif_neg hi]; simp only [topSingletonCol, Finset.card_singleton]; omega

lemma gtFromCol_mono_same {r : ℕ} {m : Fin (r + 1) → ℕ}
    (k : (i : Fin (r + 1)) → Fin (m i + 1)) (mc' : MonotoneColumns r (nextM m k))
    (i : Fin (r + 1)) (t₁ t₂ : Fin (m i)) (hle : t₁ ≤ t₂) :
    Before (gtFromCol k mc' i t₁) (gtFromCol k mc' i t₂) := by
  have hlev : t₁.val ≤ t₂.val := hle
  unfold gtFromCol
  by_cases ht1 : t₁.val < m i - (k i).val
  · rw [dif_pos ht1]
    by_cases ht2 : t₂.val < m i - (k i).val
    · rw [dif_pos ht2]
      by_cases hi : i.val < r
      · rw [dif_pos hi, dif_pos hi, before_of_embed_embed]
        exact mc'.mono_same ⟨i.val, hi⟩ _ _ (Fin.mk_le_mk.mpr (by omega))
      · rw [dif_neg hi, dif_neg hi]; exact before_refl _
    · rw [dif_neg ht2]
      by_cases hi1 : i.val < r
      · rw [dif_pos hi1]
        by_cases hi2 : 0 < i.val
        · rw [dif_pos hi2]
          have hle_card : ∀ (t' : Fin (nextM m k ⟨i.val - 1, by omega⟩)) (t'' : Fin (nextM m k ⟨i.val, hi1⟩)),
              (mc'.col ⟨i.val - 1, by omega⟩ t').val.card + 1 ≤
              (mc'.col ⟨i.val, hi1⟩ t'').val.card := fun _ _ => by
            rw [gtFrom_mc'_card, gtFrom_mc'_card]; dsimp only; omega
          rw [before_of_embed_lift (hle_card _ _)]
          exact mc'.before_cross ⟨i.val - 1, by omega⟩ ⟨i.val, hi1⟩ (Fin.mk_lt_mk.mpr (by omega)) _ _
        · rw [dif_neg hi2]; exact before_topSingletonCol (Nat.succ_pos r) _
      · rw [dif_neg hi1]; exact before_fullCol (Nat.succ_pos r) _
  · have ht2 : ¬ t₂.val < m i - (k i).val := by omega
    rw [dif_neg ht1, dif_neg ht2]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi, dif_pos hi, before_of_lift_lift]
      exact mc'.mono_same ⟨i.val - 1, by omega⟩ _ _ (Fin.mk_le_mk.mpr (by omega))
    · rw [dif_neg hi, dif_neg hi]; exact before_refl _

lemma gtFromCol_before_cross {r : ℕ} {m : Fin (r + 1) → ℕ}
    (k : (i : Fin (r + 1)) → Fin (m i + 1)) (mc' : MonotoneColumns r (nextM m k))
    (i₁ i₂ : Fin (r + 1)) (hlt : i₁ < i₂) (t₁ : Fin (m i₁)) (t₂ : Fin (m i₂)) :
    Before (gtFromCol k mc' i₂ t₂) (gtFromCol k mc' i₁ t₁) := by
  have hltv : i₁.val < i₂.val := hlt
  have hi1_lt : i₁.val < r := by have := i₂.isLt; omega
  have hi2_pos : 0 < i₂.val := by omega
  unfold gtFromCol
  by_cases ht2 : t₂.val < m i₂ - (k i₂).val
  · rw [dif_pos ht2]
    by_cases hi2 : i₂.val < r
    · rw [dif_pos hi2]
      by_cases ht1 : t₁.val < m i₁ - (k i₁).val
      · rw [dif_pos ht1, dif_pos hi1_lt, before_of_embed_embed]
        exact mc'.before_cross ⟨i₁.val, hi1_lt⟩ ⟨i₂.val, hi2⟩ (by exact hltv) _ _
      · rw [dif_neg ht1]
        by_cases hi1 : 0 < i₁.val
        · rw [dif_pos hi1]
          have hle_card : ∀ (t' : Fin (nextM m k ⟨i₁.val - 1, by omega⟩)) (t'' : Fin (nextM m k ⟨i₂.val, hi2⟩)),
              (mc'.col ⟨i₁.val - 1, by omega⟩ t').val.card + 1 ≤
              (mc'.col ⟨i₂.val, hi2⟩ t'').val.card := fun _ _ => by
            rw [gtFrom_mc'_card, gtFrom_mc'_card]; simp; omega
          rw [before_of_embed_lift (hle_card _ _)]
          exact mc'.before_cross ⟨i₁.val - 1, by omega⟩ ⟨i₂.val, hi2⟩ (by simp [Fin.lt_def]; omega) _ _
        · rw [dif_neg hi1]; exact before_topSingletonCol (Nat.succ_pos r) _
    · rw [dif_neg hi2]; exact before_fullCol (Nat.succ_pos r) _
  · rw [dif_neg ht2, dif_pos hi2_pos]
    by_cases ht1 : t₁.val < m i₁ - (k i₁).val
    · rw [dif_pos ht1, dif_pos hi1_lt]
      have hle_card : ∀ (t' : Fin (nextM m k ⟨i₁.val, hi1_lt⟩)) (t'' : Fin (nextM m k ⟨i₂.val - 1, by omega⟩)),
          (mc'.col ⟨i₁.val, hi1_lt⟩ t').val.card ≤
          (mc'.col ⟨i₂.val - 1, by omega⟩ t'').val.card := fun _ _ => by
        rw [gtFrom_mc'_card, gtFrom_mc'_card]; simp; omega
      rw [before_of_lift_embed (hle_card _ _)]
      by_cases heq : i₁.val = i₂.val - 1
      · have hfin : (⟨i₂.val - 1, by omega⟩ : Fin r) = ⟨i₁.val, hi1_lt⟩ := Fin.ext heq.symm
        have hj_succ : (⟨i₁.val, hi1_lt⟩ : Fin r).succ = i₂ := Fin.ext (by simp; omega)
        have hle_idx : t₂.val - (m i₂ - (k i₂).val) ≤ (k (⟨i₁.val, hi1_lt⟩ : Fin r).succ).val + t₁.val := by
          rw [hj_succ]; have := t₂.isLt; omega
        have hlt_a : t₂.val - (m i₂ - (k i₂).val) < nextM m k ⟨i₁.val, hi1_lt⟩ := by
          unfold nextM; rw [hj_succ]; have := t₂.isLt; omega
        have hlt_b : (k (⟨i₁.val, hi1_lt⟩ : Fin r).succ).val + t₁.val < nextM m k ⟨i₁.val, hi1_lt⟩ := by
          unfold nextM
          have hcs : (⟨i₁.val, hi1_lt⟩ : Fin r).castSucc = i₁ := Fin.ext rfl
          rw [hcs]; omega
        have hmono := mc'.mono_same ⟨i₁.val, hi1_lt⟩
          ⟨t₂.val - (m i₂ - (k i₂).val), hlt_a⟩
          ⟨(k (⟨i₁.val, hi1_lt⟩ : Fin r).succ).val + t₁.val, hlt_b⟩
          (Fin.mk_le_mk.mpr hle_idx)
        have hlt_c : t₂.val - (m i₂ - (k i₂).val) < nextM m k ⟨i₂.val - 1, by omega⟩ := by
          unfold nextM
          have hji : (⟨i₂.val - 1, by omega⟩ : Fin r).succ = i₂ := Fin.ext (by simp; omega)
          rw [hji]; have := t₂.isLt; omega
        have harg : mc'.col ⟨i₂.val - 1, by omega⟩ ⟨t₂.val - (m i₂ - (k i₂).val), hlt_c⟩ =
            mc'.col ⟨i₁.val, hi1_lt⟩ ⟨t₂.val - (m i₂ - (k i₂).val), hlt_a⟩ := by
          have hgen : ∀ (a b : Fin r) (hab : a = b) (x : Fin (nextM m k a)) (y : Fin (nextM m k b)),
              x.val = y.val → mc'.col a x = mc'.col b y := by
            rintro a _ rfl x y hxy; rw [Fin.ext hxy]
          exact hgen _ _ hfin _ _ rfl
        rw [harg]
        exact hmono
      · exact mc'.before_cross ⟨i₁.val, hi1_lt⟩ ⟨i₂.val - 1, by omega⟩
          (by simp [Fin.lt_def]; omega) _ _
    · rw [dif_neg ht1]
      by_cases hi1 : 0 < i₁.val
      · rw [dif_pos hi1, before_of_lift_lift]
        exact mc'.before_cross ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩
          (by simp [Fin.lt_def]; omega) _ _
      · rw [dif_neg hi1]; exact before_topSingletonCol (Nat.succ_pos r) _

def gtFrom {r : ℕ} {m : Fin (r + 1) → ℕ}
    (p : (k : (i : Fin (r + 1)) → Fin (m i + 1)) × MonotoneColumns r (nextM m k)) :
    MonotoneColumns (r + 1) m where
  col := gtFromCol p.1 p.2
  col_color := fun i t => by ext; simp [color, gtFromCol_card]
  mono_same := gtFromCol_mono_same p.1 p.2
  before_cross := gtFromCol_before_cross p.1 p.2

lemma gtFrom_gtTo {r : ℕ} {m : Fin (r + 1) → ℕ} (mc : MonotoneColumns (r + 1) m) :
    gtFrom (gtTo mc) = mc := by
  apply monotoneColumns_ext
  funext i t
  change gtFromCol (gtK mc) (gtTo mc).2 i t = mc.col i t
  unfold gtFromCol
  by_cases ht : t.val < m i - (gtK mc i).val
  · rw [dif_pos ht]
    by_cases hi : i.val < r
    · rw [dif_pos hi]
      change embedCol (gtToCol mc ⟨i.val, hi⟩ _) = mc.col i t
      unfold gtToCol
      have hnot_lt : ¬ ((gtK mc (⟨i.val, hi⟩ : Fin r).succ).val + t.val < (gtK mc (⟨i.val, hi⟩ : Fin r).succ).val) := by omega
      rw [dif_neg hnot_lt, embed_unembedCol]
      have hcast : (⟨i.val, hi⟩ : Fin r).castSucc = i := Fin.ext rfl
      have hgen : ∀ (a b : Fin (r + 1)) (hab : a = b) (x : Fin (m a)) (y : Fin (m b)),
          x.val = y.val → mc.col a x = mc.col b y := by
        rintro a _ rfl x y hxy; rw [Fin.ext hxy]
      exact hgen _ _ hcast _ t (by simp)
    · rw [dif_neg hi]
      have hnot : Fin.last (r + 1) ∉ (mc.col i t).val := by rw [gt_mem_last_iff]; omega
      have hcard_r1 : (mc.col i t).val.card = r + 1 := by
        rw [gt_col_card]; have := i.isLt; omega
      apply Subtype.ext
      apply (Finset.eq_of_subset_of_card_le _ (by simp [fullCol, hcard_r1])).symm
      intro x hx
      have hne : x ≠ Fin.last (r + 1) := fun h => hnot (h ▸ hx)
      simp only [fullCol, Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
      exact ⟨x.castPred hne, by simp⟩
  · rw [dif_neg ht]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]
      change liftCol (gtToCol mc ⟨i.val - 1, by omega⟩ _) = mc.col i t
      unfold gtToCol
      have hsucc : (⟨i.val - 1, by omega⟩ : Fin r).succ = i := Fin.ext (by simp; omega)
      have hlt_k : t.val - (m i - (gtK mc i).val) < (gtK mc (⟨i.val - 1, by omega⟩ : Fin r).succ).val := by
        rw [hsucc]; have := t.isLt; omega
      rw [dif_pos hlt_k, lift_unliftCol]
      have hgen : ∀ (a b : Fin (r + 1)) (hab : a = b) (x : Fin (m a)) (y : Fin (m b)),
          x.val = y.val → mc.col a x = mc.col b y := by
        rintro a _ rfl x y hxy; rw [Fin.ext hxy]
      refine hgen _ _ hsucc _ t ?_
      dsimp only
      rw [hsucc]
      omega
    · rw [dif_neg hi]
      have hmem : Fin.last (r + 1) ∈ (mc.col i t).val := (gt_mem_last_iff mc i t).mpr (by omega)
      have hcard_1 : (mc.col i t).val.card = 1 := by rw [gt_col_card]; omega
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by simp [topSingletonCol, hcard_1])
      exact Finset.singleton_subset_iff.mpr hmem

lemma gtTo_gtFrom {r : ℕ} {m : Fin (r + 1) → ℕ}
    (p : (k : (i : Fin (r + 1)) → Fin (m i + 1)) × MonotoneColumns r (nextM m k)) :
    gtTo (gtFrom p) = p := by
  rcases p with ⟨k, mc'⟩
  have hmem_from : ∀ (i : Fin (r + 1)) (t : Fin (m i)),
      Fin.last (r + 1) ∈ (gtFromCol k mc' i t).val ↔ m i - (k i).val ≤ t.val := by
    intro i t
    unfold gtFromCol
    by_cases ht : t.val < m i - (k i).val
    · rw [dif_pos ht]
      by_cases hi : i.val < r
      · rw [dif_pos hi]; simp [embedCol, Fin.castSucc_ne_last]; omega
      · rw [dif_neg hi]; simp [fullCol, Fin.castSucc_ne_last]; omega
    · rw [dif_neg ht]
      by_cases hi : 0 < i.val
      · rw [dif_pos hi]; simp [liftCol]; omega
      · rw [dif_neg hi]; simp [topSingletonCol]; omega
  have hk_eq : gtK (gtFrom ⟨k, mc'⟩) = k := by
    funext i
    apply Fin.ext
    change (Finset.univ.filter fun t : Fin (m i) =>
      Fin.last (r + 1) ∈ (gtFromCol k mc' i t).val).card = (k i).val
    have hfilt : (Finset.univ.filter fun t : Fin (m i) =>
        Fin.last (r + 1) ∈ (gtFromCol k mc' i t).val) =
        Finset.univ.filter fun t : Fin (m i) => m i - (k i).val ≤ t.val := by
      ext t; simp [hmem_from]
    rw [hfilt]
    by_cases hk0 : (k i).val = 0
    · rw [hk0]
      have hemp : (Finset.univ.filter fun t : Fin (m i) => m i - 0 ≤ t.val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t _; have := t.isLt; omega
      rw [hemp, Finset.card_empty]
    · let u₀ : Fin (m i) := ⟨m i - (k i).val, by have := (k i).isLt; omega⟩
      have hIci : (Finset.univ.filter fun t : Fin (m i) => m i - (k i).val ≤ t.val) =
          Finset.Ici u₀ := by
        ext t; simp [Finset.mem_Ici, Fin.le_def, u₀]
      rw [hIci, Fin.card_Ici]
      have := (k i).isLt
      dsimp [u₀]; omega
  have hheq_helper : ∀ (k₁ : (i : Fin (r + 1)) → Fin (m i + 1)) (hk : k₁ = k)
      (y : MonotoneColumns r (nextM m k₁)),
      (∀ (j : Fin r) (t : Fin (nextM m k j)), y.col j (Fin.cast (by rw [hk]) t) = mc'.col j t) →
      HEq y mc' := by
    rintro _ rfl y hy
    exact heq_of_eq (monotoneColumns_ext (funext fun j => funext fun t => hy j t))
  refine Sigma.ext hk_eq (hheq_helper _ hk_eq (gtTo (gtFrom ⟨k, mc'⟩)).2 fun j t => ?_)
  have hcast_n : nextM m k j = nextM m (gtK (gtFrom ⟨k, mc'⟩)) j := by rw [hk_eq]
  change gtToCol (gtFrom ⟨k, mc'⟩) j (Fin.cast hcast_n t) = mc'.col j t
  unfold gtToCol
  by_cases ht : t.val < (k j.succ).val
  · have ht_cast : (Fin.cast hcast_n t).val < (gtK (gtFrom ⟨k, mc'⟩) j.succ).val := by
      simpa [hk_eq] using ht
    rw [dif_pos ht_cast]
    have hnot : ¬ (m j.succ - (gtK (gtFrom ⟨k, mc'⟩) j.succ).val + (Fin.cast hcast_n t).val <
        m j.succ - (k j.succ).val) := by simp [hk_eq]
    have hpos : 0 < j.succ.val := Nat.succ_pos _
    let idx₁ : Fin (m j.succ) :=
      ⟨m j.succ - (gtK (gtFrom ⟨k, mc'⟩) j.succ).val + (Fin.cast hcast_n t).val, by
        have hk := (gtK (gtFrom ⟨k, mc'⟩) j.succ).isLt; omega⟩
    let idx₂ : Fin (nextM m k ⟨j.succ.val - 1, by simp [j.isLt]⟩) :=
      ⟨idx₁.val - (m j.succ - (k j.succ).val), by
        unfold nextM
        have hji : (⟨j.succ.val - 1, by simp [j.isLt]⟩ : Fin r).succ = j.succ :=
          Fin.ext (by simp)
        rw [hji]; have := idx₁.isLt; omega⟩
    have hcol_eq : (gtFrom ⟨k, mc'⟩).col j.succ idx₁ = liftCol (mc'.col ⟨j.succ.val - 1, by simp [j.isLt]⟩ idx₂) := by
      change gtFromCol k mc' j.succ idx₁ = _
      unfold gtFromCol
      rw [dif_neg hnot, dif_pos hpos]
    rw [unliftCol_eq_of_eq hcol_eq _ _ (Finset.mem_insert_self _ _)
      (by rw [card_liftCol]; have := (mc'.col _ idx₂).property.1; omega), unlift_liftCol]
    have hgen : ∀ (a b : Fin r) (hab : a = b) (x : Fin (nextM m k a)) (y : Fin (nextM m k b)),
        x.val = y.val → mc'.col a x = mc'.col b y := by
      rintro a _ rfl x y hxy; rw [Fin.ext hxy]
    exact hgen _ j (Fin.ext (by simp)) idx₂ t (by simp [idx₂, idx₁, hk_eq])
  · have ht_cast : ¬ (Fin.cast hcast_n t).val < (gtK (gtFrom ⟨k, mc'⟩) j.succ).val := by
      simpa [hk_eq] using ht
    rw [dif_neg ht_cast]
    have hlt : (Fin.cast hcast_n t).val - (gtK (gtFrom ⟨k, mc'⟩) j.succ).val <
        m j.castSucc - (k j.castSucc).val := by
      have htl := t.isLt; dsimp [nextM] at htl; simp [hk_eq]; omega
    have hjr : j.castSucc.val < r := j.isLt
    let idx₁ : Fin (m j.castSucc) :=
      ⟨(Fin.cast hcast_n t).val - (gtK (gtFrom ⟨k, mc'⟩) j.succ).val, by
        have htl := (Fin.cast hcast_n t).isLt; dsimp [nextM] at htl; omega⟩
    let idx₂ : Fin (nextM m k ⟨j.castSucc.val, hjr⟩) :=
      ⟨(k (⟨j.castSucc.val, hjr⟩ : Fin r).succ).val + idx₁.val, by
        unfold nextM
        have hji : (⟨j.castSucc.val, hjr⟩ : Fin r).castSucc = j.castSucc := Fin.ext rfl
        rw [hji]; exact Nat.add_lt_add_left hlt _⟩
    have hcol_eq : (gtFrom ⟨k, mc'⟩).col j.castSucc idx₁ = embedCol (mc'.col ⟨j.castSucc.val, hjr⟩ idx₂) := by
      change gtFromCol k mc' j.castSucc idx₁ = _
      unfold gtFromCol
      rw [dif_pos hlt, dif_pos hjr]
    rw [unembedCol_eq_of_eq hcol_eq _ _ (by simp [embedCol, Fin.castSucc_ne_last])
      (by simpa [embedCol] using (mc'.col _ idx₂).property.2), unembed_embedCol]
    have hgen : ∀ (a b : Fin r) (hab : a = b) (x : Fin (nextM m k a)) (y : Fin (nextM m k b)),
        x.val = y.val → mc'.col a x = mc'.col b y := by
      rintro a _ rfl x y hxy; rw [Fin.ext hxy]
    exact hgen _ j (Fin.ext rfl) idx₂ t (by
      have hs : (⟨j.castSucc.val, hjr⟩ : Fin r).succ = j.succ := Fin.ext rfl
      change (k (⟨j.castSucc.val, hjr⟩ : Fin r).succ).val +
          ((Fin.cast hcast_n t).val - (gtK (gtFrom ⟨k, mc'⟩) j.succ).val) = t.val
      rw [hs, Fin.val_cast, hk_eq]
      omega)

/-- Core Gelfand–Tsetlin branching equivalence for `MonotoneColumns (r + 1) m`. -/
def monotoneColumnsBranch (r : ℕ) (m : Fin (r + 1) → ℕ) :
    MonotoneColumns (r + 1) m ≃
      (k : (i : Fin (r + 1)) → Fin (m i + 1)) × MonotoneColumns r (nextM m k) where
  toFun := gtTo
  invFun := gtFrom
  left_inv := gtFrom_gtTo
  right_inv := gtTo_gtFrom

/-! ### Section 4: Faulhaber polynomials and Vandermonde branching for `FlagWeyl.weyl` -/

/-- Rational power sum `∑_{x=0}^{M-1} x^k`. -/
def powerSum (k M : ℕ) : ℚ :=
  ∑ x ∈ Finset.range M, (x : ℚ) ^ k

lemma powerSum_Ico (k a b : ℕ) (hab : a ≤ b) :
    ∑ x ∈ Finset.Ico a b, (x : ℚ) ^ k = powerSum k b - powerSum k a := by
  unfold powerSum
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

lemma exists_faulhaber_poly (k : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree = k + 1 ∧ P.leadingCoeff = ((k + 1 : ℚ))⁻¹ ∧
      ∀ M : ℕ, P.eval (M : ℚ) = powerSum k M := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    choose Q hQdeg hQlc hQeval using fun j (hj : j < k) => ih j hj
    let lower : Polynomial ℚ :=
      ∑ j ∈ Finset.range k,
        if hj : j < k then Polynomial.C (((k + 1).choose j : ℚ)) * Q j hj else 0
    have hlower_deg : lower.natDegree ≤ k := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le k, fun j hj => ?_⟩
      have hjk : j < k := Finset.mem_range.mp hj
      change (if hj : j < k then Polynomial.C (((k + 1).choose j : ℚ)) * Q j hj else 0).natDegree ≤ k
      rw [dif_pos hjk]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hQdeg j hjk]; omega)
    let P : Polynomial ℚ :=
      Polynomial.C (((k + 1 : ℚ))⁻¹) * (Polynomial.X ^ (k + 1) - lower)
    have hsub_deg : (Polynomial.X ^ (k + 1) - lower).natDegree = k + 1 := by
      have hlt : lower.natDegree < (Polynomial.X ^ (k + 1) : Polynomial ℚ).natDegree := by
        rw [Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hsub_lc : (Polynomial.X ^ (k + 1) - lower).leadingCoeff = 1 := by
      have hlt : lower.natDegree < (Polynomial.X ^ (k + 1) : Polynomial ℚ).natDegree := by
        rw [Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt)]
      simp
    have hc_ne : ((k + 1 : ℚ))⁻¹ ≠ 0 := by positivity
    refine ⟨P, ?_, ?_, ?_⟩
    · dsimp only [P]
      rw [Polynomial.natDegree_C_mul hc_ne, hsub_deg]
    · dsimp only [P]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hsub_lc, mul_one]
    · intro M
      have htelesc : (M : ℚ) ^ (k + 1) =
          ∑ x ∈ Finset.range M, (((x + 1 : ℕ) : ℚ) ^ (k + 1) - (x : ℚ) ^ (k + 1)) := by
        have h := Finset.sum_range_sub (fun x : ℕ => (x : ℚ) ^ (k + 1)) M
        simpa using h.symm
      have hbinom : (M : ℚ) ^ (k + 1) =
          ∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : ℚ) * powerSum j M := by
        rw [htelesc]
        have hterm : ∀ x : ℕ, (((x + 1 : ℕ) : ℚ) ^ (k + 1) - (x : ℚ) ^ (k + 1)) =
            ∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : ℚ) * (x : ℚ) ^ j := by
          intro x
          have hb := add_pow (x : ℚ) (1 : ℚ) (k + 1)
          rw [Finset.sum_range_succ] at hb
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hb
          have hcomm : (∑ j ∈ Finset.range (k + 1), (x : ℚ) ^ j * ((k + 1).choose j : ℚ)) =
              ∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : ℚ) * (x : ℚ) ^ j :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hcomm] at hb
          push_cast
          linarith
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        rfl
      rw [Finset.sum_range_succ] at hbinom
      have hchoose : ((k + 1).choose k : ℚ) = (k + 1 : ℚ) := by
        rw [Nat.choose_succ_self_right]; push_cast; rfl
      rw [hchoose] at hbinom
      have hlow_eval : lower.eval (M : ℚ) =
          ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * powerSum j M := by
        simp only [lower, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        simp [hjk, hQeval j hjk]
      dsimp only [P]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, hlow_eval]
      have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
      field_simp [hk1]
      linarith

/-- Determinant of a row-differenced `r × r` matrix equals `(-1)^r` times the bordered `(r+1) × (r+1)` determinant. -/
lemma det_row_diff {r : ℕ} (f : Fin (r + 1) → Fin r → ℚ) :
    (Matrix.of fun a b : Fin r => f a.castSucc b - f a.succ b).det =
      (-1 : ℚ) ^ r *
        (Matrix.of fun a b : Fin (r + 1) =>
          if hb : b.val = 0 then (1 : ℚ) else f a ⟨b.val - 1, by omega⟩).det := by
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun a b => if hb : b.val = 0 then (1 : ℚ) else f a ⟨b.val - 1, by omega⟩
  let L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun a c =>
      if a = c then 1 else if c.val = a.val + 1 then -1 else 0
  have hL_tri : L.BlockTriangular id := by
    intro a c hlt
    change c.val < a.val at hlt
    dsimp [L]
    split_ifs with h1 h2
    · subst h1; omega
    · omega
    · rfl
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    simp [L]
  have hLB_det : (L * B).det = B.det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  have hLB_entry : ∀ a b : Fin (r + 1),
      (L * B) a b =
        if ha : a.val < r then
          if hb : b.val = 0 then 0 else f a ⟨b.val - 1, by omega⟩ - f ⟨a.val + 1, by omega⟩ ⟨b.val - 1, by omega⟩
        else
          B a b := by
    intro a b
    rw [Matrix.mul_apply]
    by_cases ha : a.val < r
    · let a1 : Fin (r + 1) := ⟨a.val + 1, by omega⟩
      have hne : a ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a1] at this
      have hsupp : ∀ c : Fin (r + 1), c ∉ ({a, a1} : Finset (Fin (r + 1))) → L a c * B c b = 0 := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        have hc1 : a ≠ c := Ne.symm hc.1
        have hc2 : c.val ≠ a.val + 1 := fun h => hc.2 (Fin.ext h)
        simp [L, hc1, hc2]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, a1} : Finset (Fin (r + 1))))
        (fun c _ hc => hsupp c hc)]
      rw [Finset.sum_pair hne]
      have hLa : L a a = 1 := by simp [L]
      have hLa1 : L a a1 = -1 := by simp [L, hne, a1]
      rw [hLa, hLa1]
      simp only [ha, ↓reduceDIte, one_mul, neg_mul, B, Matrix.of_apply]
      split_ifs with hb <;> ring
    · have ha_last : a.val = r := by have := a.isLt; omega
      rw [Finset.sum_eq_single a]
      · simp [L, ha]
      · intro c _ hca
        have hc2 : c.val ≠ a.val + 1 := by have := c.isLt; omega
        simp [L, Ne.symm hca, hc2]
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
  have hexp : (L * B).det =
      (-1 : ℚ) ^ r * (Matrix.of fun a b : Fin r => f a.castSucc b - f a.succ b).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last r)]
    · have hval : (L * B) (Fin.last r) 0 = 1 := by
        rw [hLB_entry]; simp [B]
      rw [hval, Fin.val_last, mul_one]
      congr 2
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]
      rw [hLB_entry]
      have ha : a.castSucc.val < r := a.isLt
      have hb : b.succ.val ≠ 0 := Nat.succ_ne_zero _
      simp [Fin.succ]
    · intro a _ ha_ne
      have halt : a.val < r := by
        have := a.isLt
        have hne : a.val ≠ r := fun h => ha_ne (Fin.ext h)
        omega
      rw [hLB_entry]
      simp [halt]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [← hLB_det, hexp, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Determinant of a matrix of polynomials of exact degrees `0, 1, ..., r` evaluated at `v`. -/
lemma det_eval_polys {r : ℕ} (Q : Fin (r + 1) → Polynomial ℚ)
    (hdeg : ∀ b, (Q b).natDegree = b.val) (v : Fin (r + 1) → ℚ) :
    (Matrix.of fun a b : Fin (r + 1) => (Q b).eval (v a)).det =
      (∏ b : Fin (r + 1), (Q b).leadingCoeff) * (Matrix.vandermonde v).det := by
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun k b => (Q b).coeff k.val
  have hmul : (Matrix.of fun a b : Fin (r + 1) => (Q b).eval (v a)) =
      Matrix.vandermonde v * U := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    rw [Polynomial.eval_eq_sum_range' (n := r + 1) (by rw [hdeg b]; exact b.isLt)]
    simp only [Matrix.vandermonde_apply, U, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => v a ^ k * (Q b).coeff k)]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hU_tri : U.BlockTriangular id := by
    intro k b hlt
    change b.val < k.val at hlt
    dsimp [U]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg b]; exact hlt)
  rw [hmul, Matrix.det_mul, Matrix.det_of_isUpperTriangular hU_tri, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [U, Polynomial.leadingCoeff, hdeg b]

/-- Vandermonde ratio `∏_{a < b} (μ a - μ b) / (b - a)` for `μ : Fin (r + 1) → ℕ`. -/
def weylMu (r : ℕ) (μ : Fin (r + 1) → ℕ) : ℚ :=
  (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, ((μ a : ℚ) - (μ b : ℚ))) /
    (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ)))

lemma prod_denom_ne_zero (r : ℕ) :
    (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
  have hlt : a < b := Finset.mem_Ioi.mp hb
  have hltv : a.val < b.val := hlt
  have hltq : (a.val : ℚ) < (b.val : ℚ) := Nat.cast_lt.mpr hltv
  linarith

lemma prod_denom_succ (r : ℕ) :
    (∏ a : Fin (r + 2), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ))) =
      ((r + 1).factorial : ℚ) *
        (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ))) := by
  rw [Fin.prod_univ_succ]
  have h0 : ∏ b ∈ Finset.Ioi (0 : Fin (r + 2)), ((b.val : ℚ) - ((0 : Fin (r + 2)).val : ℚ)) =
      ((r + 1).factorial : ℚ) := by
    have hbij : ∏ b ∈ Finset.Ioi (0 : Fin (r + 2)), ((b.val : ℚ) - 0) =
        ∏ i : Fin (r + 1), ((i.val + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun b hb => ⟨b.val - 1, by
          have h1 : (0 : Fin (r + 2)) < b := Finset.mem_Ioi.mp hb
          have h1v : 0 < b.val := h1; have := b.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro b₁ hb₁ b₂ hb₂ h
        have h1 : (0 : Fin (r + 2)) < b₁ := Finset.mem_Ioi.mp hb₁
        have h2 : (0 : Fin (r + 2)) < b₂ := Finset.mem_Ioi.mp hb₂
        have h1v : 0 < b₁.val := h1; have h2v : 0 < b₂.val := h2
        have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega)
      · intro i _
        refine ⟨i.succ, Finset.mem_Ioi.mpr (Fin.succ_pos i), by ext; simp⟩
      · intro b hb
        have h1 : (0 : Fin (r + 2)) < b := Finset.mem_Ioi.mp hb
        have h1v : 0 < b.val := h1
        simp; exact_mod_cast (Nat.sub_add_cancel h1v).symm
    have hnat : (∏ i : Fin (r + 1), (i.val + 1)) = (r + 1).factorial := by
      rw [Fin.prod_univ_eq_prod_range (fun k => k + 1), Finset.prod_range_add_one_eq_factorial]
    have hq : (∏ i : Fin (r + 1), ((i.val + 1 : ℕ) : ℚ)) = ((r + 1).factorial : ℚ) := by
      rw [← Nat.cast_prod, hnat]
    simpa only [Fin.val_zero, Nat.cast_zero] using hbij.trans hq
  rw [h0]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  refine Finset.prod_bij (fun b hb => ⟨b.val - 1, by
      have h1 : a.succ < b := Finset.mem_Ioi.mp hb; have := b.isLt; change a.val + 1 < b.val at h1; omega⟩)
    ?_ ?_ ?_ ?_
  · intro b hb
    have h1 : a.succ < b := Finset.mem_Ioi.mp hb
    change a.val + 1 < b.val at h1
    exact Finset.mem_Ioi.mpr (by simp [Fin.lt_def]; omega)
  · intro b₁ hb₁ b₂ hb₂ h
    have h1 : a.succ < b₁ := Finset.mem_Ioi.mp hb₁
    have h2 : a.succ < b₂ := Finset.mem_Ioi.mp hb₂
    change a.val + 1 < b₁.val at h1; change a.val + 1 < b₂.val at h2
    have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega)
  · intro b hb
    have h1 : a < b := Finset.mem_Ioi.mp hb
    refine ⟨b.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr h1), by ext; simp⟩
  · intro b hb
    have h1 : a.succ < b := Finset.mem_Ioi.mp hb
    change a.val + 1 < b.val at h1
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsub : ((b.val - 1 : ℕ) : ℚ) = (b.val : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    ring

lemma det_vandermonde_eq_sign_mul (n : ℕ) (v : Fin n → ℚ) :
    (Matrix.vandermonde v).det =
      (-1 : ℚ) ^ (n * (n - 1) / 2) *
        ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (v a - v b) := by
  rw [Matrix.det_vandermonde]
  have hflip : ∀ a : Fin n, ∏ b ∈ Finset.Ioi a, (v b - v a) =
      (-1 : ℚ) ^ (Finset.Ioi a).card * ∏ b ∈ Finset.Ioi a, (v a - v b) := by
    intro a
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => by ring
  simp_rw [hflip]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum_card : (∑ a : Fin n, (Finset.Ioi a).card) = n * (n - 1) / 2 := by
    have h1 : ∀ a : Fin n, (Finset.Ioi a).card = n - 1 - a.val := by
      intro a
      rw [Fin.card_Ioi]
    simp_rw [h1]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Fin.sum_univ_eq_sum_range (fun k => m - k)]
      have hrev : ∑ k ∈ Finset.range (m + 1), (m - k) = ∑ k ∈ Finset.range (m + 1), k := by
        simpa using Finset.sum_range_reflect (fun k => k) (m + 1)
      rw [hrev, Finset.sum_range_id]
      simp [Nat.mul_comm]
  rw [hsum_card]

/-- Vandermonde–Faulhaber branching identity for `weylMu`. -/
lemma sum_weylMu_branch {r : ℕ} (μ : Fin (r + 2) → ℕ)
    (hmono : ∀ i : Fin (r + 1), μ i.succ ≤ μ i.castSucc) :
    (∑ η : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
      weylMu r (fun i => (η i).val)) = weylMu (r + 1) μ := by
  have hlhs_det :
      (∑ η : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
        (Matrix.vandermonde (fun i => ((η i).val : ℚ))).det) =
      (Matrix.of fun a b : Fin (r + 1) =>
        powerSum b.val (μ a.castSucc) - powerSum b.val (μ a.succ)).det := by
    simp_rw [Matrix.det_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    simp only [Matrix.vandermonde_apply, Matrix.of_apply]
    have hreidx : ∀ x : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
        (∏ i : Fin (r + 1), ((x (σ i)).val : ℚ) ^ i.val) =
          ∏ a : Fin (r + 1), ((x a).val : ℚ) ^ (σ.symm a).val := fun x =>
      Fintype.prod_equiv σ _ _ fun i => by simp
    have hreidx_rhs :
        (∏ i : Fin (r + 1), (powerSum i.val (μ (σ i).castSucc) - powerSum i.val (μ (σ i).succ))) =
          ∏ a : Fin (r + 1), (powerSum (σ.symm a).val (μ a.castSucc) - powerSum (σ.symm a).val (μ a.succ)) :=
      Fintype.prod_equiv σ _ _ fun i => by simp
    simp_rw [hreidx]
    rw [hreidx_rhs]
    refine (Fintype.prod_sum (fun (a : Fin (r + 1))
      (x : ↥(Finset.Ico (μ a.succ) (μ a.castSucc))) => (x.val : ℚ) ^ (σ.symm a).val)).symm.trans ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.sum_coe_sort (Finset.Ico (μ a.succ) (μ a.castSucc))
      (fun x => (x : ℚ) ^ (σ.symm a).val)]
    exact powerSum_Ico (σ.symm a).val (μ a.succ) (μ a.castSucc) (hmono a)
  choose P hPdeg hPlc hPeval using exists_faulhaber_poly
  let Q : Fin (r + 2) → Polynomial ℚ := fun b =>
    if hb : b.val = 0 then 1 else P (b.val - 1)
  have hQdeg : ∀ b : Fin (r + 2), (Q b).natDegree = b.val := by
    intro b
    dsimp only [Q]
    split_ifs with hb
    · rw [hb]; simp
    · rw [hPdeg]; omega
  have hdiff_eq :
      (Matrix.of fun a b : Fin (r + 1) =>
        powerSum b.val (μ a.castSucc) - powerSum b.val (μ a.succ)).det =
      (-1 : ℚ) ^ (r + 1) *
        (Matrix.of fun a b : Fin (r + 2) => (Q b).eval (μ a : ℚ)).det := by
    have h1 := det_row_diff (fun (a : Fin (r + 2)) (b : Fin (r + 1)) => powerSum b.val (μ a))
    rw [h1]
    congr 2
    ext a b
    dsimp only [Q, Matrix.of_apply]
    split_ifs with hb
    · simp
    · exact (hPeval (b.val - 1) (μ a)).symm
  have hprod_lc : (∏ b : Fin (r + 2), (Q b).leadingCoeff) = (((r + 1).factorial : ℚ))⁻¹ := by
    rw [Fin.prod_univ_succ]
    have h0 : (Q 0).leadingCoeff = 1 := by simp [Q]
    rw [h0, one_mul]
    have hsucc : ∀ b : Fin (r + 1), (Q b.succ).leadingCoeff = ((b.val + 1 : ℚ))⁻¹ := by
      intro b; simp [Q, hPlc]
    simp_rw [hsucc, Finset.prod_inv_distrib]
    congr 1
    have hnat : (∏ b : Fin (r + 1), (b.val + 1)) = (r + 1).factorial := by
      rw [Fin.prod_univ_eq_prod_range (fun k => k + 1), Finset.prod_range_add_one_eq_factorial]
    have hq : (∏ b : Fin (r + 1), ((b.val + 1 : ℕ) : ℚ)) = ((r + 1).factorial : ℚ) := by
      rw [← Nat.cast_prod, hnat]
    simpa [Nat.cast_add, Nat.cast_one] using hq
  have hdet_rel :
      (∑ η : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
        (Matrix.vandermonde (fun i => ((η i).val : ℚ))).det) =
      (-1 : ℚ) ^ (r + 1) * (((r + 1).factorial : ℚ))⁻¹ *
        (Matrix.vandermonde (fun a => (μ a : ℚ))).det := by
    rw [hlhs_det, hdiff_eq, det_eval_polys Q hQdeg, hprod_lc]
    ring
  have hsign_cancel :
      (-1 : ℚ) ^ ((r + 1) * r / 2) * (-1 : ℚ) ^ (r + 1) =
        (-1 : ℚ) ^ ((r + 2) * (r + 1) / 2) := by
    rw [← pow_add]
    congr 1
    have htri : (r + 1) * r / 2 + (r + 1) = (r + 2) * (r + 1) / 2 := by
      have h2 : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    exact htri
  have hprod_rel :
      (∑ η : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
        ∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, (((η a).val : ℚ) - ((η b).val : ℚ))) =
      (((r + 1).factorial : ℚ))⁻¹ *
        (∏ a : Fin (r + 2), ∏ b ∈ Finset.Ioi a, ((μ a : ℚ) - (μ b : ℚ))) := by
    simp_rw [det_vandermonde_eq_sign_mul] at hdet_rel
    rw [← Finset.mul_sum] at hdet_rel
    have hsne : (-1 : ℚ) ^ ((r + 1) * r / 2) ≠ 0 := by positivity
    have h1 :
        (-1 : ℚ) ^ ((r + 1) * r / 2) *
          (∑ η : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
            ∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, (((η a).val : ℚ) - ((η b).val : ℚ))) =
        (-1 : ℚ) ^ ((r + 1) * r / 2) *
          ((((r + 1).factorial : ℚ))⁻¹ *
            (∏ a : Fin (r + 2), ∏ b ∈ Finset.Ioi a, ((μ a : ℚ) - (μ b : ℚ)))) := by
      calc
        _ = (-1 : ℚ) ^ (r + 1) * (((r + 1).factorial : ℚ))⁻¹ *
              ((-1 : ℚ) ^ ((r + 2) * (r + 1) / 2) *
                ∏ a : Fin (r + 2), ∏ b ∈ Finset.Ioi a, ((μ a : ℚ) - (μ b : ℚ))) := by
              simpa using hdet_rel
        _ = (-1 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ ((r + 2) * (r + 1) / 2) *
              ((((r + 1).factorial : ℚ))⁻¹ *
                ∏ a : Fin (r + 2), ∏ b ∈ Finset.Ioi a, ((μ a : ℚ) - (μ b : ℚ))) := by ring
        _ = (-1 : ℚ) ^ ((r + 1) * r / 2) *
              ((((r + 1).factorial : ℚ))⁻¹ *
                ∏ a : Fin (r + 2), ∏ b ∈ Finset.Ioi a, ((μ a : ℚ) - (μ b : ℚ))) := by
              rw [← hsign_cancel]
              have hsq : (-1 : ℚ) ^ (r + 1) * ((-1 : ℚ) ^ ((r + 1) * r / 2) * (-1 : ℚ) ^ (r + 1)) =
                  (-1 : ℚ) ^ ((r + 1) * r / 2) := by
                have h2 : (-1 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ (r + 1) = 1 := by
                  rw [← pow_add, ← two_mul, pow_mul]; norm_num
                calc
                  _ = (-1 : ℚ) ^ ((r + 1) * r / 2) * ((-1 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ (r + 1)) := by ring
                  _ = (-1 : ℚ) ^ ((r + 1) * r / 2) := by rw [h2, mul_one]
              rw [hsq]
    exact mul_left_cancel₀ hsne h1
  unfold weylMu
  rw [← Finset.sum_div, hprod_rel, prod_denom_succ r]
  have hdne := prod_denom_ne_zero r
  have hfne : ((r + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hdne, hfne]

/-- Convert `m : Fin r → ℕ` to strictly decreasing `μ : Fin (r + 1) → ℕ`. -/
def muOfM {r : ℕ} (m : Fin r → ℕ) : Fin (r + 1) → ℕ :=
  fun a => (∑ i ∈ Finset.univ.filter fun i : Fin r => a.val ≤ i.val, m i) + (r - a.val)

lemma weyl_eq_weylMu {r : ℕ} (m : Fin r → ℕ) :
    FlagWeyl.weyl m = weylMu r (muOfM m) := by
  unfold FlagWeyl.weyl weylMu
  have hnum_sig :
      (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, ((muOfM m a : ℚ) - (muOfM m b : ℚ))) =
        ∏ p ∈ (Finset.univ : Finset (Fin (r + 1))).sigma Finset.Ioi,
          ((muOfM m p.1 : ℚ) - (muOfM m p.2 : ℚ)) :=
    Finset.prod_sigma' _ _ _
  have hden_sig :
      (∏ a : Fin (r + 1), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ))) =
        ∏ p ∈ (Finset.univ : Finset (Fin (r + 1))).sigma Finset.Ioi,
          ((p.2.val : ℚ) - (p.1.val : ℚ)) :=
    Finset.prod_sigma' _ _ _
  rw [hnum_sig, hden_sig, ← Finset.prod_div_distrib]
  refine Finset.prod_bij (fun (I : Interval r) _ =>
      (⟨I.val.1.castSucc, I.val.2.succ⟩ : Σ a : Fin (r + 1), Fin (r + 1))) ?_ ?_ ?_ ?_
  · intro I _
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr ?_⟩
    change I.val.1.val < I.val.2.val + 1
    have h := I.property; change I.val.1.val ≤ I.val.2.val at h; omega
  · intro I₁ _ I₂ _ h
    apply Subtype.ext
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg Sigma.snd h
    exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
      (Fin.ext (by have := congrArg Fin.val h2; simp at this; omega))
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hlt : p.1 < p.2 := Finset.mem_Ioi.mp hp.2
    have hltv : p.1.val < p.2.val := hlt
    have hp2 : p.2.val < r + 1 := p.2.isLt
    let p1 : Fin r := ⟨p.1.val, by omega⟩
    let p2 : Fin r := ⟨p.2.val - 1, by omega⟩
    refine ⟨⟨(p1, p2), by change p1.val ≤ p2.val; simp [p1, p2]; omega⟩, Finset.mem_univ _, ?_⟩
    refine Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext ?_))
    simp only [Fin.val_succ, p2]
    omega
  · intro I _
    have hle : I.val.1.val ≤ I.val.2.val := I.property
    have hcard : (cells I).card = I.val.2.val + 1 - I.val.1.val := by
      unfold cells
      rw [Fin.card_Icc]
    have hsub_sum :
        (∑ i ∈ Finset.univ.filter fun i : Fin r => I.val.1.val ≤ i.val, m i) =
        (∑ i ∈ cells I, m i) +
          (∑ i ∈ Finset.univ.filter fun i : Fin r => I.val.2.val + 1 ≤ i.val, m i) := by
      rw [← Finset.sum_union]
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          cells, Finset.mem_Icc, Fin.le_def]
        omega
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [cells, Finset.mem_Icc, Fin.le_def, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi1 hi2
        omega
    have hnum :
        ((muOfM m I.val.1.castSucc : ℚ) - (muOfM m I.val.2.succ : ℚ)) =
          (∑ i ∈ cells I, (m i : ℚ)) + ((cells I).card : ℚ) := by
      unfold muOfM
      simp only [Fin.val_castSucc, Fin.val_succ, hsub_sum, Nat.cast_add, Nat.cast_sum]
      have hr1 : ((r - I.val.1.val : ℕ) : ℚ) = (r : ℚ) - (I.val.1.val : ℚ) := by
        rw [Nat.cast_sub (by have := I.val.1.isLt; omega)]
      have hr2 : ((r - (I.val.2.val + 1) : ℕ) : ℚ) = (r : ℚ) - (I.val.2.val : ℚ) - 1 := by
        rw [Nat.cast_sub (by have := I.val.2.isLt; omega), Nat.cast_add, Nat.cast_one]; ring
      have hc : ((cells I).card : ℚ) = (I.val.2.val : ℚ) + 1 - (I.val.1.val : ℚ) := by
        rw [hcard, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hr1, hr2, hc]
      ring
    have hden :
        ((I.val.2.succ.val : ℚ) - (I.val.1.castSucc.val : ℚ)) = ((cells I).card : ℚ) := by
      rw [hcard, Fin.val_succ, Fin.val_castSucc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hnum, hden]

lemma weylMu_shift {r : ℕ} (μ : Fin (r + 1) → ℕ) (c : ℕ) :
    weylMu r (fun a => μ a + c) = weylMu r μ := by
  unfold weylMu
  congr 1
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  push_cast
  ring

lemma finite_monotoneColumns (r : ℕ) (m : Fin r → ℕ) : Finite (MonotoneColumns r m) :=
  Finite.of_injective (fun mc : MonotoneColumns r m => mc.col) (fun _ _ h => monotoneColumns_ext h)

lemma card_monotoneColumns_eq_weyl :
    ∀ (r : ℕ) (m : Fin r → ℕ), (Nat.card (MonotoneColumns r m) : ℚ) = FlagWeyl.weyl m := by
  intro r
  induction r with
  | zero =>
    intro m
    have huniq : Unique (MonotoneColumns 0 m) :=
      { default :=
          { col := fun i => Fin.elim0 i
            col_color := fun i => Fin.elim0 i
            mono_same := fun i => Fin.elim0 i
            before_cross := fun i => Fin.elim0 i }
        uniq := fun x => by
          apply monotoneColumns_ext
          funext i
          exact Fin.elim0 i }
    have hcard : Nat.card (MonotoneColumns 0 m) = 1 := Nat.card_unique
    rw [hcard, Nat.cast_one]
    unfold FlagWeyl.weyl
    have hemp : IsEmpty (Interval 0) := ⟨fun I => Fin.elim0 I.val.1⟩
    simp
  | succ r ih =>
    intro m
    let μ := muOfM m
    have hmu_step : ∀ i : Fin (r + 1), μ i.castSucc = μ i.succ + m i + 1 := by
      intro i
      dsimp only [μ, muOfM]
      have hsplit :
          (∑ j ∈ Finset.univ.filter fun j : Fin (r + 1) => i.val ≤ j.val, m j) =
            m i + ∑ j ∈ Finset.univ.filter fun j : Fin (r + 1) => i.val + 1 ≤ j.val, m j := by
        have hdisj : Disjoint ({i} : Finset (Fin (r + 1)))
            (Finset.univ.filter fun j : Fin (r + 1) => i.val + 1 ≤ j.val) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          subst hj1; omega
        have hunion : {i} ∪ (Finset.univ.filter fun j : Fin (r + 1) => i.val + 1 ≤ j.val) =
            Finset.univ.filter fun j : Fin (r + 1) => i.val ≤ j.val := by
          ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, Fin.ext_iff]; omega
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [Fin.val_castSucc, Fin.val_succ, hsplit]
      have := i.isLt
      omega
    have hcard_branch :
        Nat.card (MonotoneColumns (r + 1) m) =
          ∑ k : (i : Fin (r + 1)) → Fin (m i + 1), Nat.card (MonotoneColumns r (nextM m k)) := by
      have : ∀ k : (i : Fin (r + 1)) → Fin (m i + 1), Finite (MonotoneColumns r (nextM m k)) :=
        fun k => finite_monotoneColumns r (nextM m k)
      rw [Nat.card_congr (monotoneColumnsBranch r m), Nat.card_sigma]
    rw [hcard_branch, Nat.cast_sum]
    simp_rw [ih]
    let eK : ((i : Fin (r + 1)) → Fin (m i + 1)) ≃
        ((i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc))) :=
      Equiv.piCongrRight fun i =>
        { toFun := fun ki => ⟨μ i.succ + (m i - ki.val), by
            rw [Finset.mem_Ico]; have hstep := hmu_step i; have := ki.isLt; omega⟩
          invFun := fun ηi => ⟨μ i.succ + m i - ηi.val, by
            have h := Finset.mem_Ico.mp ηi.property; have hstep := hmu_step i; omega⟩
          left_inv := fun ki => by ext; have := ki.isLt; simp; omega
          right_inv := fun ηi => by
            ext; have h := Finset.mem_Ico.mp ηi.property; have hstep := hmu_step i; simp; omega }
    have hweyl_match : ∀ k : (i : Fin (r + 1)) → Fin (m i + 1),
        FlagWeyl.weyl (nextM m k) = weylMu r (fun i => (eK k i).val) := by
      intro k
      rw [weyl_eq_weylMu]
      let c : ℕ := m (Fin.last r) - (k (Fin.last r)).val
      have hshift : (fun i : Fin (r + 1) => (eK k i).val) =
          fun i : Fin (r + 1) => muOfM (nextM m k) i + c := by
        funext i
        have hdiff : ∀ a : Fin r,
            (eK k a.castSucc).val = (eK k a.succ).val + nextM m k a + 1 := by
          intro a
          have h1 := hmu_step a.succ
          have h2 : μ a.castSucc.succ = μ a.succ.castSucc := congrArg μ (Fin.ext rfl)
          have hk1 := (k a.castSucc).isLt
          have hk2 := (k a.succ).isLt
          change μ a.castSucc.succ + (m a.castSucc - (k a.castSucc).val) =
            μ a.succ.succ + (m a.succ - (k a.succ).val) +
              ((k a.succ).val + (m a.castSucc - (k a.castSucc).val)) + 1
          omega
        have hdiff_mu : ∀ a : Fin r,
            muOfM (nextM m k) a.castSucc = muOfM (nextM m k) a.succ + nextM m k a + 1 := by
          intro a
          dsimp [muOfM]
          have hsplit :
              (∑ j ∈ Finset.univ.filter fun j : Fin r => a.val ≤ j.val, nextM m k j) =
                nextM m k a + ∑ j ∈ Finset.univ.filter fun j : Fin r => a.val + 1 ≤ j.val, nextM m k j := by
            have hdisj : Disjoint ({a} : Finset (Fin r))
                (Finset.univ.filter fun j : Fin r => a.val + 1 ≤ j.val) := by
              rw [Finset.disjoint_left]; intro j hj1 hj2
              simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
              subst hj1; omega
            have hunion : {a} ∪ (Finset.univ.filter fun j : Fin r => a.val + 1 ≤ j.val) =
                Finset.univ.filter fun j : Fin r => a.val ≤ j.val := by
              ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
                Finset.mem_univ, true_and, Fin.ext_iff]; omega
            rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          simp only [hsplit]
          have := a.isLt; omega
        induction hd : r - i.val generalizing i with
        | zero =>
          have hi : i = Fin.last r := Fin.ext (by have := i.isLt; simp; omega)
          subst hi
          have hmu_last : μ (Fin.last (r + 1)) = 0 := by
            dsimp [μ, muOfM]
            have hemp : (Finset.univ.filter fun j : Fin (r + 1) => r + 1 ≤ j.val) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro j _; have := j.isLt; omega
            simp only [hemp, Finset.sum_empty]; omega
          have hmu'_last : muOfM (nextM m k) (Fin.last r) = 0 := by
            dsimp [muOfM]
            have hemp : (Finset.univ.filter fun j : Fin r => r ≤ j.val) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro j _; have := j.isLt; omega
            simp only [hemp, Finset.sum_empty]; omega
          have hls : μ (Fin.last r).succ = μ (Fin.last (r + 1)) := congrArg μ (Fin.ext rfl)
          change μ (Fin.last r).succ + (m (Fin.last r) - (k (Fin.last r)).val) =
            muOfM (nextM m k) (Fin.last r) + (m (Fin.last r) - (k (Fin.last r)).val)
          rw [hls, hmu_last, hmu'_last]
        | succ d ihd =>
          have hi_lt : i.val < r := by omega
          let a : Fin r := ⟨i.val, hi_lt⟩
          have ha_cast : a.castSucc = i := Fin.ext rfl
          have ih_next := ihd a.succ (by simp [a]; omega)
          rw [← ha_cast, hdiff a, hdiff_mu a, ih_next]
          omega
      rw [hshift, weylMu_shift]
    simp_rw [hweyl_match]
    calc
      (∑ k : (i : Fin (r + 1)) → Fin (m i + 1), weylMu r (fun i => (eK k i).val))
          = ∑ η : (i : Fin (r + 1)) → ↥(Finset.Ico (μ i.succ) (μ i.castSucc)),
              weylMu r (fun i => (η i).val) :=
        Fintype.sum_equiv eK _ _ (fun _ => rfl)
      _ = weylMu (r + 1) μ := sum_weylMu_branch μ (fun i => by rw [hmu_step i]; omega)
      _ = FlagWeyl.weyl m := (weyl_eq_weylMu m).symm

theorem part1 (r : ℕ) (m : Fin r → ℕ) :
    (Nat.card (Multichain (supports (r + 1)) color m) : ℚ) = FlagWeyl.weyl m := by
  rw [Nat.card_congr (multichainEquivMonotoneColumns r m)]
  exact card_monotoneColumns_eq_weyl r m

/-! ### Section 5: Cleared formal power series identity (Part 2) -/

/-- Geometric series `1 / (1 - X_i)` in `MvPowerSeries (Fin r) ℤ`. -/
noncomputable def geomSeries {r : ℕ} (i : Fin r) : MvPowerSeries (Fin r) ℤ :=
  fun d => if ∀ j : Fin r, j ≠ i → d j = 0 then 1 else 0

lemma coeff_X_mul_eq {r : ℕ} (i : Fin r) (f : MvPowerSeries (Fin r) ℤ) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * f) =
      if i ∈ d.support then MvPowerSeries.coeff (d - Finsupp.single i 1) f else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hdi : i ∈ d.support
  · simp only [hdi, ↓reduceIte]
    have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
    let p0 : (Fin r →₀ ℕ) × (Fin r →₀ ℕ) := (Finsupp.single i 1, d - Finsupp.single i 1)
    have hp0_mem : p0 ∈ Finset.HasAntidiagonal.antidiagonal d := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j
      by_cases hji : j = i
      · subst hji; simp [p0]; omega
      · simp [p0, Finsupp.single_eq_of_ne hji]
    rw [Finset.sum_eq_single p0]
    · simp [p0, MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso; apply hne
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have h2 : p.2 = d - Finsupp.single i 1 := by
          ext j
          have hj := congrArg (fun g => g j) hadd
          simp only [Finsupp.add_apply, h1] at hj
          simp only [Finsupp.tsub_apply]
          omega
        exact Prod.ext h1 h2
      · simp
    · intro hnot; exact absurd hp0_mem hnot
  · simp only [hdi, ↓reduceIte]
    have hd0 : d i = 0 := by simpa [Finsupp.mem_support_iff] using hdi
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_X]
    split_ifs with h1
    · exfalso
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hj := congrArg (fun g => g i) hadd
      simp [h1, hd0] at hj
    · simp

lemma one_sub_X_mul_geomSeries {r : ℕ} (i : Fin r) :
    (1 - MvPowerSeries.X i) * geomSeries i = (1 : MvPowerSeries (Fin r) ℤ) := by
  ext d
  rw [sub_mul, one_mul, map_sub, coeff_X_mul_eq, MvPowerSeries.coeff_one]
  change geomSeries i d - (if i ∈ d.support then geomSeries i (d - Finsupp.single i 1) else 0) =
    if d = 0 then 1 else 0
  by_cases hother : ∀ j : Fin r, j ≠ i → d j = 0
  · have hdi_mem : i ∈ d.support ↔ d i ≠ 0 := Finsupp.mem_support_iff
    by_cases hdi : d i = 0
    · have hd0 : d = 0 := by
        ext j; by_cases hji : j = i
        · subst hji; exact hdi
        · exact hother j hji
      simp [geomSeries, hd0]
    · have hd0 : d ≠ 0 := fun h => hdi (by rw [h]; rfl)
      have hother' : ∀ j : Fin r, j ≠ i → (d - Finsupp.single i (1 : ℕ)) j = 0 := by
        intro j hji
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, hother j hji]
      unfold geomSeries
      rw [if_pos hother, if_pos (hdi_mem.mpr hdi), if_pos hother', if_neg hd0]
      ring
  · have hd0 : d ≠ 0 := by
      intro h; apply hother; intro j _; rw [h]; rfl
    have hnot' : ¬ ∀ j : Fin r, j ≠ i → (d - Finsupp.single i (1 : ℕ)) j = 0 := by
      intro h; apply hother; intro j hji
      have := h j hji
      simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji] using this
    unfold geomSeries
    rw [if_neg hother, if_neg hd0]
    split_ifs <;> ring

lemma coeff_X_mul_geomSeries {r : ℕ} (i : Fin r) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * geomSeries i) =
      if (∀ j : Fin r, j ≠ i → d j = 0) ∧ 1 ≤ d i then 1 else 0 := by
  rw [coeff_X_mul_eq]
  by_cases hdi : i ∈ d.support
  · have hge1 : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
    have hiff : (∀ j : Fin r, j ≠ i → (d - Finsupp.single i (1 : ℕ)) j = 0) ↔
        (∀ j : Fin r, j ≠ i → d j = 0) := by
      constructor <;> intro h j hji
      · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji] using h j hji
      · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, h j hji]
    simp only [hdi, ↓reduceIte, hge1, and_true]
    change geomSeries i (d - Finsupp.single i 1) = _
    unfold geomSeries
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  · have hd0 : d i = 0 := by simpa [Finsupp.mem_support_iff] using hdi
    simp [hdi, hd0]

lemma finite_repeats (p m : ℕ) : Finite (Repeats (Fin p) m) := by
  refine Finite.of_injective (fun f : Repeats (Fin p) m =>
      (fun j : Fin p => (⟨f.val j, by
        have hle : f.val j + 1 ≤ ∑ k : Fin p, (f.val k + 1) :=
          Finset.single_le_sum (f := fun k => f.val k + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [f.property] at hle; omega⟩ : Fin (m + 1)))) ?_
  intro f g h
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun h j)

lemma card_repeats_zero (m : ℕ) :
    Nat.card (Repeats (Fin 0) m) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    have : Unique (Repeats (Fin 0) 0) :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun x => by apply Subtype.ext; funext i; exact Fin.elim0 i }
    exact Nat.card_unique
  · have : IsEmpty (Repeats (Fin 0) m) := ⟨fun x => hm (by simpa using x.property.symm)⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)

lemma card_repeats_succ (p m : ℕ) :
    Nat.card (Repeats (Fin (p + 1)) m) =
      ∑ a ∈ Finset.range m, Nat.card (Repeats (Fin p) a) := by
  let e : Repeats (Fin (p + 1)) m ≃ (a : Fin m) × Repeats (Fin p) a.val :=
    { toFun := fun f =>
        let a : ℕ := ∑ j : Fin p, (f.val j.castSucc + 1)
        have ha : a < m := by
          have h := f.property
          rw [Fin.sum_univ_castSucc] at h
          omega
        ⟨⟨a, ha⟩, ⟨fun j => f.val j.castSucc, rfl⟩⟩
      invFun := fun ⟨a, g⟩ =>
        ⟨Fin.snoc (α := fun _ => ℕ) g.val (m - a.val - 1), by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, g.property]
          have := a.isLt
          omega⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext k
        refine Fin.lastCases ?_ ?_ k
        · simp only [Fin.snoc_last]
          have h := f.property
          rw [Fin.sum_univ_castSucc] at h
          omega
        · intro j; simp [Fin.snoc_castSucc]
      right_inv := fun ⟨a, g⟩ => by
        have ha_eq : (∑ j : Fin p, (Fin.snoc (α := fun _ => ℕ) g.val (m - a.val - 1) j.castSucc + 1)) = a.val := by
          simp [Fin.snoc_castSucc, g.property]
        have hheq : ∀ (a₁ a₂ : Fin m) (h : a₁ = a₂) (x : Repeats (Fin p) a₁.val) (y : Repeats (Fin p) a₂.val),
            x.val = y.val → HEq x y := by
          rintro a₁ _ rfl x y hxy; exact heq_of_eq (Subtype.ext hxy)
        refine Sigma.ext (Fin.ext ha_eq) (hheq _ a (Fin.ext ha_eq) _ g ?_)
        funext j; simp [Fin.snoc_castSucc] }
  have : ∀ a : Fin m, Finite (Repeats (Fin p) a.val) := fun a => finite_repeats p a.val
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun a => Nat.card (Repeats (Fin p) a)) m

lemma coeff_repeatSeries_pow {r : ℕ} (i : Fin r) (p : ℕ) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.X i * geomSeries i) ^ p) =
      if ∀ j : Fin r, j ≠ i → d j = 0 then (Nat.card (Repeats (Fin p) (d i)) : ℤ) else 0 := by
  induction p generalizing d with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one, card_repeats_zero]
    split_ifs with h1 h2 h3 h2 h3
    · simp
    · exfalso; apply h3; rw [h1]; rfl
    · exfalso; apply h2; intro j _; rw [h1]; rfl
    · exfalso; apply h1; ext j; by_cases hji : j = i
      · subst hji; exact h3
      · exact h2 j hji
    · rfl
    · rfl
  | succ p ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    simp_rw [ih, coeff_X_mul_geomSeries]
    by_cases hother : ∀ j : Fin r, j ≠ i → d j = 0
    · rw [if_pos hother, card_repeats_succ, Nat.cast_sum]
      let P : (Fin r →₀ ℕ) × (Fin r →₀ ℕ) → Prop := fun x =>
        (∀ j : Fin r, j ≠ i → x.1 j = 0) ∧ (∀ j : Fin r, j ≠ i → x.2 j = 0) ∧ 1 ≤ x.2 i
      have hfilt :
          (∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            (if ∀ j : Fin r, j ≠ i → x.1 j = 0 then (Nat.card (Repeats (Fin p) (x.1 i)) : ℤ) else 0) *
            (if (∀ j : Fin r, j ≠ i → x.2 j = 0) ∧ 1 ≤ x.2 i then 1 else 0)) =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).filter P,
            (Nat.card (Repeats (Fin p) (x.1 i)) : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : ∀ j : Fin r, j ≠ i → x.1 j = 0
        · by_cases h2 : (∀ j : Fin r, j ≠ i → x.2 j = 0) ∧ 1 ≤ x.2 i
          · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
          · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
        · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => x.1 i) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, P] at hx
        have hsum : x.1 i + x.2 i = d i := by simpa using congrArg (fun f => f i) hx.1
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, P] at hx₁ hx₂
        have h1 : x₁.1 = x₂.1 := by
          ext j; by_cases hji : j = i
          · rcases hji with rfl; exact heq
          · rw [hx₁.2.1 j hji, hx₂.2.1 j hji]
        have h2 : x₁.2 = x₂.2 := by
          ext j; by_cases hji : j = i
          · rcases hji with rfl
            have s1 : x₁.1 j + x₁.2 j = d j := by simpa using congrArg (fun f => f j) hx₁.1
            have s2 : x₂.1 j + x₂.2 j = d j := by simpa using congrArg (fun f => f j) hx₂.1
            omega
          · rw [hx₁.2.2.1 j hji, hx₂.2.2.1 j hji]
        exact Prod.ext h1 h2
      · intro a ha
        have halt : a < d i := Finset.mem_range.mp ha
        refine ⟨(Finsupp.single i a, Finsupp.single i (d i - a)), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, P]
        refine ⟨?_, ?_, ?_, ?_⟩
        · ext j; by_cases hji : j = i
          · rcases hji with rfl; simp; omega
          · simp [Finsupp.single_eq_of_ne hji, hother j hji]
        · intro j hji; simp [Finsupp.single_eq_of_ne hji]
        · intro j hji; simp [Finsupp.single_eq_of_ne hji]
        · simp; omega
      · intro x _; rfl
    · rw [if_neg hother]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h1 : ∀ j : Fin r, j ≠ i → x.1 j = 0
      · by_cases h2 : ∀ j : Fin r, j ≠ i → x.2 j = 0
        · exfalso; apply hother; intro j hji
          have := congrArg (fun f => f j) hadd
          simp [h1 j hji, h2 j hji] at this
          exact this.symm
        · simp [h2]
      · simp [h1]

/-- Product of univariate series supported on distinct coordinates `i : Fin r`. -/
lemma coeff_prod_single_coord {r : ℕ} (s : Finset (Fin r)) (f : Fin r → MvPowerSeries (Fin r) ℤ)
    (hf : ∀ i ∈ s, ∀ d : Fin r →₀ ℕ, (¬ ∀ j : Fin r, j ≠ i → d j = 0) → MvPowerSeries.coeff d (f i) = 0)
    (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i ∈ s, f i) =
      if ∀ j : Fin r, j ∉ s → d j = 0 then ∏ i ∈ s, MvPowerSeries.coeff (Finsupp.single i (d i)) (f i) else 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, MvPowerSeries.coeff_one, Finset.prod_empty]
    have hiff : d = 0 ↔ ∀ j : Fin r, j ∉ (∅ : Finset (Fin r)) → d j = 0 := by
      simp [Finsupp.ext_iff]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, MvPowerSeries.coeff_mul]
    have hfs : ∀ i' ∈ s, ∀ d' : Fin r →₀ ℕ, (¬ ∀ j, j ≠ i' → d' j = 0) → MvPowerSeries.coeff d' (f i') = 0 :=
      fun i' hi' => hf i' (Finset.mem_insert_of_mem hi')
    simp_rw [ih hfs]
    by_cases hsupp : ∀ j : Fin r, j ∉ insert i s → d j = 0
    · rw [if_pos hsupp, Finset.prod_insert hi]
      let d1 : Fin r →₀ ℕ := Finsupp.single i (d i)
      let d2 : Fin r →₀ ℕ := d - Finsupp.single i (d i)
      have hpair_mem : (d1, d2) ∈ Finset.HasAntidiagonal.antidiagonal d := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext j; by_cases hji : j = i
        · rcases hji with rfl; simp [d1, d2]
        · simp [d1, d2]
      rw [Finset.sum_eq_single (d1, d2)]
      · have hd2_out : ∀ j : Fin r, j ∉ s → d2 j = 0 := by
          intro j hjs
          by_cases hji : j = i
          · rcases hji with rfl; simp [d2]
          · simp [d2, Finsupp.single_eq_of_ne hji, hsupp j (by simp [hji, hjs])]
        rw [if_pos hd2_out]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        have hd2j : d2 j = d j := by simp [d2, Finsupp.single_eq_of_ne hji]
        rw [hd2j]
      · intro x hx hne
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases hx1 : ∀ j : Fin r, j ≠ i → x.1 j = 0
        · by_cases hx2 : ∀ j : Fin r, j ∉ s → x.2 j = 0
          · exfalso; apply hne
            have hx1_eq : x.1 = d1 := by
              ext j; by_cases hji : j = i
              · rcases hji with rfl
                have hadd_j := congrArg (fun g => g j) hadd
                simp [hx2 j hi] at hadd_j
                simp [d1, hadd_j]
              · simp [d1, Finsupp.single_eq_of_ne hji, hx1 j hji]
            have hx2_eq : x.2 = d2 := by
              ext j; by_cases hji : j = i
              · rcases hji with rfl; simp [d2, hx2 j hi]
              · have hadd_j := congrArg (fun g => g j) hadd
                simp [hx1 j hji] at hadd_j
                simp [d2, Finsupp.single_eq_of_ne hji, hadd_j]
            exact Prod.ext hx1_eq hx2_eq
          · simp [hx2]
        · rw [hf i (Finset.mem_insert_self i s) x.1 hx1, zero_mul]
      · intro hnot; exact absurd hpair_mem hnot
    · rw [if_neg hsupp]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : ∀ j : Fin r, j ≠ i → x.1 j = 0
      · by_cases hx2 : ∀ j : Fin r, j ∉ s → x.2 j = 0
        · exfalso; apply hsupp; intro j hj
          have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i s)
          have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
          have := congrArg (fun g => g j) hadd
          simp [hx1 j hji, hx2 j hjs] at this
          exact this.symm
        · simp [hx2]
      · rw [hf i (Finset.mem_insert_self i s) x.1 hx1, zero_mul]

lemma series_eq_sum_supports (r : ℕ) :
    FlagAnswer.series r =
      ∑ C ∈ supports (r + 1),
        ∏ i : Fin r, (MvPowerSeries.X i * geomSeries i) ^ profile color C i := by
  classical
  ext d
  rw [map_sum]
  have hpart1 := part1 r (fun i => d i)
  have hfloor : (FlagAnswer.series r).coeff d =
      (Nat.card (Multichain (supports (r + 1)) color (fun i => d i)) : ℤ) := by
    change ⌊FlagWeyl.weyl (fun i => d i)⌋ = _
    rw [← hpart1]
    exact Int.floor_natCast _
  rw [hfloor]
  unfold Multichain
  have hfin_rep : ∀ (C : ↥(supports (r + 1))) (i : Fin r),
      Finite (Repeats (↥(fiber (@color (r + 1)) C.val i)) (d i)) := fun C i => by
    have hequiv : ↥(fiber (@color (r + 1)) C.val i) ≃ Fin (profile (@color (r + 1)) C.val i) :=
      Fintype.equivFinOfCardEq (by simp [profile])
    have hrep : Repeats (↥(fiber (@color (r + 1)) C.val i)) (d i) ≃
        Repeats (Fin (profile (@color (r + 1)) C.val i)) (d i) :=
      { toFun := fun f => ⟨fun j => f.val (hequiv.symm j),
          (Fintype.sum_equiv hequiv.symm _ _ fun _ => rfl).trans f.property⟩
        invFun := fun g => ⟨fun c => g.val (hequiv c),
          (Fintype.sum_equiv hequiv _ _ fun _ => rfl).trans g.property⟩
        left_inv := fun f => by apply Subtype.ext; funext c; simp
        right_inv := fun g => by apply Subtype.ext; funext j; simp }
    have := finite_repeats (profile (@color (r + 1)) C.val i) (d i)
    exact Finite.of_equiv _ hrep.symm
  have hfin_pi : ∀ C : ↥(supports (r + 1)),
      Finite ((i : Fin r) → Repeats (↥(fiber (@color (r + 1)) C.val i)) (d i)) :=
    fun C => @Pi.finite _ _ _ (fun i => hfin_rep C i)
  rw [Nat.card_sigma, Nat.cast_sum, ← Finset.sum_coe_sort (supports (r + 1))]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Nat.card_pi, Nat.cast_prod]
  have hcoord := @coeff_prod_single_coord r Finset.univ
    (fun i : Fin r => (MvPowerSeries.X i * geomSeries i) ^ profile color C.val i)
    (fun i _ d' hnot => by rw [coeff_repeatSeries_pow, if_neg hnot]) d
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, ↓reduceIte] at hcoord
  change (∏ i : Fin r, (Nat.card (Repeats (↥(fiber color C.val i)) (d i)) : ℤ)) =
    MvPowerSeries.coeff d (∏ i : Fin r, (MvPowerSeries.X i * geomSeries i) ^ profile color C.val i)
  rw [hcoord]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coeff_repeatSeries_pow]
  have hsingle : ∀ j : Fin r, j ≠ i → (Finsupp.single i (d i)) j = 0 :=
    fun j hji => Finsupp.single_eq_of_ne hji
  rw [if_pos hsingle, Finsupp.single_eq_same]
  have hequiv : ↥(fiber (@color (r + 1)) C.val i) ≃ Fin (profile (@color (r + 1)) C.val i) :=
    Fintype.equivFinOfCardEq (by simp [profile])
  have hrep : Repeats (↥(fiber (@color (r + 1)) C.val i)) (d i) ≃
      Repeats (Fin (profile (@color (r + 1)) C.val i)) (d i) :=
    { toFun := fun f => ⟨fun j => f.val (hequiv.symm j),
        (Fintype.sum_equiv hequiv.symm _ _ fun _ => rfl).trans f.property⟩
      invFun := fun g => ⟨fun c => g.val (hequiv c),
        (Fintype.sum_equiv hequiv _ _ fun _ => rfl).trans g.property⟩
      left_inv := fun f => by apply Subtype.ext; funext c; simp
      right_inv := fun g => by apply Subtype.ext; funext j; simp }
  rw [Nat.card_congr hrep]

lemma one_sub_X_pow_eq_sum {r : ℕ} (i : Fin r) (N : ℕ) :
    (1 - MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ N =
      ∑ A : Finset (Fin N), (-1 : ℤ) ^ A.card • (MvPowerSeries.X i) ^ A.card := by
  have h1 : (1 - MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ N =
      ∏ _k : Fin N, ((-MvPowerSeries.X i) + 1) := by
    simp [sub_eq_add_neg, add_comm]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_const, neg_pow, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem part2 (r : ℕ) (d : Fin r →₀ ℕ) :
    (FlagAnswer.cleared r).coeff d =
      ∑ C ∈ supports (r + 1),
        ∑ A : (i : Fin r) → Finset (Fin (FlagAnswer.power i - profile color C i)),
          if (∀ i, d i = profile color C i + (A i).card) then
            (-1 : ℤ) ^ (∑ i, (A i).card) else 0 := by
  classical
  have hcleared :
      FlagAnswer.cleared r =
        ∑ C ∈ supports (r + 1),
          ∑ A : (i : Fin r) → Finset (Fin (FlagAnswer.power i - profile color C i)),
            ((-1 : ℤ) ^ (∑ i, (A i).card)) •
              ∏ i : Fin r, (MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ (profile color C i + (A i).card) := by
    unfold FlagAnswer.cleared
    rw [series_eq_sum_supports, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Finset.prod_mul_distrib]
    have hfactor : ∀ i : Fin r,
        (1 - MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ FlagAnswer.power i *
          (MvPowerSeries.X i * geomSeries i) ^ profile color C i =
        ∑ A : Finset (Fin (FlagAnswer.power i - profile color C i)),
          (-1 : ℤ) ^ A.card • (MvPowerSeries.X i) ^ (profile color C i + A.card) := by
      intro i
      have hle : profile color C i ≤ FlagAnswer.power i := profile_le_power hC i
      have hsplit : FlagAnswer.power i = (FlagAnswer.power i - profile color C i) + profile color C i :=
        (Nat.sub_add_cancel hle).symm
      calc
        (1 - MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ FlagAnswer.power i *
            (MvPowerSeries.X i * geomSeries i) ^ profile color C i
            = (1 - MvPowerSeries.X i) ^ (FlagAnswer.power i - profile color C i) *
                ((1 - MvPowerSeries.X i) * geomSeries i) ^ profile color C i *
                (MvPowerSeries.X i) ^ profile color C i := by
              conv_lhs => rw [hsplit]
              rw [pow_add, mul_pow, mul_pow]
              ring
        _ = (MvPowerSeries.X i) ^ profile color C i *
              (1 - MvPowerSeries.X i) ^ (FlagAnswer.power i - profile color C i) := by
              rw [one_sub_X_mul_geomSeries, one_pow, mul_one, mul_comm]
        _ = (MvPowerSeries.X i) ^ profile color C i *
              ∑ A : Finset (Fin (FlagAnswer.power i - profile color C i)),
                (-1 : ℤ) ^ A.card • (MvPowerSeries.X i) ^ A.card := by
              rw [one_sub_X_pow_eq_sum]
        _ = ∑ A : Finset (Fin (FlagAnswer.power i - profile color C i)),
              (-1 : ℤ) ^ A.card • (MvPowerSeries.X i) ^ (profile color C i + A.card) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [mul_smul_comm, pow_add]
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [zsmul_eq_mul, Finset.prod_mul_distrib, ← Int.cast_prod, Finset.prod_pow_eq_pow_sum]
  rw [hcleared, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  let e : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => profile color C i + (A i).card)
  have hmon :
      (∏ i : Fin r, (MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ (profile color C i + (A i).card)) =
        MvPowerSeries.monomial e (1 : ℤ) := by
    have hprod_mon : ∀ s : Finset (Fin r),
        (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ (profile color C i + (A i).card)) =
          MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (profile color C i + (A i).card)) (1 : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPowerSeries.monomial_zero_eq_C]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
        have hXi : (MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) ^ (profile color C i + (A i).card) =
            MvPowerSeries.monomial (Finsupp.single i (profile color C i + (A i).card)) (1 : ℤ) := by
          rw [MvPowerSeries.X_pow_eq]
        rw [hXi, MvPowerSeries.monomial_mul_monomial, mul_one]
    have he_eq : (∑ i : Fin r, Finsupp.single i (profile color C i + (A i).card)) = e := by
      ext j
      simp only [e, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hprod_mon Finset.univ, he_eq]
  rw [hmon, MvPowerSeries.coeff_monomial]
  have hiff : d = e ↔ ∀ i : Fin r, d i = profile color C i + (A i).card := by
    constructor
    · intro h i; rw [h]; simp [e]
    · intro h; ext i; simp [e, h i]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

end MO401213Proof

theorem OMA.solution : type_of% @OMA.S_mo_401213.main :=
  ⟨MO401213Proof.part1, MO401213Proof.part2⟩
