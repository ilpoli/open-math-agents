import OMAStatements.S_mo_199269

/-!
The recurrence over Hamming layers follows Lawrence Hollom,
*Hypercube geodesics with few colour changes*
(https://arxiv.org/abs/2605.20184), Section 2. The second moment of the
number of edges of a given colour in a uniform coordinate subset bounds
the change in the layer averages. This gives an upper bound of
`8 * sqrt n` for the mean cost between independent uniform vertices.
Concatenating walks through a uniform intermediate vertex and averaging
gives the bound `17 * sqrt n` for every permutation when `2 ≤ n`.
-/

open scoped BigOperators
open OMA.S_mo_199269

namespace CubeSwitch

private def flip {n : ℕ} (x : Q n) (s : Finset (Fin n)) : Q n :=
  fun i => if i ∈ s then !x i else x i

private def diff {n : ℕ} (x y : Q n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

@[simp] private theorem mem_diff {n : ℕ} {x y : Q n} {i : Fin n} :
    i ∈ diff x y ↔ x i ≠ y i := by simp [diff]

private theorem diff_flip {n : ℕ} (x : Q n) (s : Finset (Fin n)) :
    diff x (flip x s) = s := by
  ext i
  simp only [mem_diff, flip]
  by_cases h : i ∈ s <;> cases x i <;> simp [h]

private theorem flip_diff {n : ℕ} (x y : Q n) : flip x (diff x y) = y := by
  funext i
  simp only [flip, mem_diff]
  cases x i <;> cases y i <;> simp

private theorem flip_invol {n : ℕ} (s : Finset (Fin n)) :
    Function.Involutive (fun x : Q n => flip x s) := by
  intro x
  funext i
  by_cases h : i ∈ s <;> simp [flip, h]

private theorem flip_insert {n : ℕ} (x : Q n) (s : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ s) : flip (flip x s) {i} = flip x (insert i s) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

private def cube (n : ℕ) : SimpleGraph (Q n) where
  Adj := Adj
  symm := ⟨by
    intro x y h
    change (diff x y).card = 1 at h
    change (diff y x).card = 1
    rwa [show diff y x = diff x y from Finset.ext fun i => by simp [ne_comm]]⟩
  loopless := ⟨by intro x h; simp [Adj] at h⟩

private theorem flip_adj {n : ℕ} (x : Q n) (i : Fin n) :
    (cube n).Adj x (flip x {i}) := by
  change (diff x (flip x {i})).card = 1
  simp [diff_flip]

private theorem walk_flip {n : ℕ} (x : Q n) (s : Finset (Fin n)) :
    Nonempty ((cube n).Walk x (flip x s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show flip x ∅ = x from funext fun i => by simp [flip]]
    exact ⟨SimpleGraph.Walk.nil⟩
  | @insert i s hi ih =>
    obtain ⟨p⟩ := ih
    rw [← flip_insert x s i hi]
    exact ⟨p.concat (flip_adj _ _)⟩

private theorem walk_exists {n : ℕ} (x y : Q n) :
    Nonempty ((cube n).Walk x y) := flip_diff x y ▸ walk_flip x (diff x y)

private def step (a : Option Bool) (b : Bool) : ℕ :=
  if a.isSome && a != some b then 1 else 0

private def scan (a : Option Bool) : List Bool → ℕ
  | [] => 0
  | b :: l => step a b + scan (some b) l

private theorem scan_le (a b : Option Bool) (l : List Bool) :
    scan a l ≤ scan b l + 1 := by
  cases l with
  | nil => simp [scan]
  | cons d l =>
    simp only [scan]
    have h : step a d ≤ 1 := by unfold step; split <;> omega
    omega

private theorem scan_none_le (a : Option Bool) (l : List Bool) :
    scan none l ≤ scan a l := by
  cases l <;> simp [scan, step]

private theorem scan_append (a : Option Bool) (l r : List Bool) :
    scan a (l ++ r) ≤ scan a l + scan none r + 1 := by
  induction l generalizing a with
  | nil => simpa [scan] using scan_le a none r
  | cons b l ih =>
    simp only [List.cons_append, scan]
    have := ih (some b)
    omega

private theorem scan_count (l : List Bool) :
    scan none l = (l.zip l.tail).countP (fun p => decide (p.1 ≠ p.2)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons d l =>
      cases b <;> cases d <;>
        simp_all [scan, step, Nat.add_comm]

private theorem scan_snoc (a : Option Bool) (l : List Bool) (b : Bool) :
    scan a (l ++ [b]) = scan a l + step (l.getLast?.or a) b := by
  induction l generalizing a with
  | nil => simp [scan]
  | cons d l ih =>
    simp only [List.cons_append, scan, ih]
    cases l with
    | nil => simp [Nat.add_assoc]
    | cons e l =>
      have h := List.getLast?_eq_some_getLast (List.cons_ne_nil e l)
      simp [h, Nat.add_assoc]

private theorem scan_cons_none (a : Bool) (l : List Bool) :
    scan none (a :: l) = scan none l + step l.head? a := by
  cases l with
  | nil => simp [scan, step]
  | cons b l => cases a <;> cases b <;> simp [scan, step, Nat.add_comm]

private theorem scan_reverse (l : List Bool) : scan none l.reverse = scan none l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, scan_snoc, ih, scan_cons_none]
    simp

private def cols {n : ℕ} {x y : Q n} (c : Sym2 (Q n) → Bool) (p : (cube n).Walk x y) :
    List Bool := p.edges.map c

private theorem changes_walk {n : ℕ} {x y : Q n} (c : Sym2 (Q n) → Bool)
    (p : (cube n).Walk x y) : changes c p.support = scan none (cols c p) := by
  rw [scan_count]
  have h : (p.support.zip p.support.tail).map (fun e => c s(e.1, e.2)) = cols c p := by
    unfold cols
    rw [SimpleGraph.Walk.edges_eq_zipWith_support]
    generalize p.support = l
    generalize l.tail = r
    induction l generalizing r <;> cases r <;> simp_all
  simp only [changes, h]

private def walkCost {n : ℕ} {x y : Q n} (c : Sym2 (Q n) → Bool)
    (p : (cube n).Walk x y) (a : Option Bool) : ℕ := scan a (cols c p).reverse

private noncomputable def dist {n : ℕ} (c : Sym2 (Q n) → Bool)
    (x y : Q n) (a : Option Bool) : ℕ :=
  sInf (Set.range fun p : (cube n).Walk x y => walkCost c p a)

private theorem dist_le {n : ℕ} {x y : Q n} (c : Sym2 (Q n) → Bool)
    (p : (cube n).Walk x y) (a : Option Bool) : dist c x y a ≤ walkCost c p a :=
  Nat.sInf_le ⟨p, rfl⟩

private theorem dist_attained {n : ℕ} (c : Sym2 (Q n) → Bool) (x y : Q n) (a : Option Bool) :
    ∃ p : (cube n).Walk x y, walkCost c p a = dist c x y a := by
  obtain ⟨p⟩ := walk_exists x y
  have h : (Set.range fun q : (cube n).Walk x y => walkCost c q a).Nonempty :=
    ⟨_, ⟨p, rfl⟩⟩
  exact Nat.sInf_mem h

private theorem dist_self {n : ℕ} (c : Sym2 (Q n) → Bool) (x : Q n) (a : Option Bool) :
    dist c x x a = 0 := by
  exact Nat.eq_zero_of_le_zero (dist_le c SimpleGraph.Walk.nil a)

private theorem dist_compare {n : ℕ} (c : Sym2 (Q n) → Bool) (x y : Q n) (a b : Option Bool) :
    dist c x y a ≤ dist c x y b + 1 := by
  obtain ⟨p, hp⟩ := dist_attained c x y b
  rw [← hp]
  exact (dist_le c p a).trans (scan_le a b _)

private theorem dist_plain_le {n : ℕ} (c : Sym2 (Q n) → Bool) (x y : Q n) (a : Option Bool) :
    dist c x y none ≤ dist c x y a := by
  obtain ⟨p, hp⟩ := dist_attained c x y a
  rw [← hp]
  exact (dist_le c p none).trans (scan_none_le a _)

private theorem dist_extend {n : ℕ} (c : Sym2 (Q n) → Bool) (x : Q n)
    {y z : Q n} (h : (cube n).Adj y z) :
    dist c x z (some (c s(y, z))) ≤ dist c x y (some (c s(y, z))) := by
  obtain ⟨p, hp⟩ := dist_attained c x y (some (c s(y, z)))
  rw [← hp]
  apply (dist_le c (p.concat h) _).trans
  simp [walkCost, cols, SimpleGraph.Walk.edges_concat, scan, step]

private theorem dist_triangle {n : ℕ} (c : Sym2 (Q n) → Bool) (x y z : Q n) :
    dist c x z none ≤ dist c x y none + dist c y z none + 1 := by
  obtain ⟨p, hp⟩ := dist_attained c x y none
  obtain ⟨q, hq⟩ := dist_attained c y z none
  rw [← hp, ← hq]
  apply (dist_le c (p.append q) none).trans
  simpa [walkCost, cols, SimpleGraph.Walk.edges_append, List.reverse_append, add_comm]
    using scan_append none (cols c q).reverse (cols c p).reverse

private theorem D_le_dist {n : ℕ} (σ : Equiv.Perm (Q n)) (c : Sym2 (Q n) → Bool) (x : Q n) :
    D σ c x ≤ dist c x (σ x) none := by
  obtain ⟨p, hp⟩ := dist_attained c x (σ x) none
  rw [← hp, walkCost, scan_reverse, ← changes_walk]
  apply Nat.sInf_le
  refine ⟨p.support, ?_, ?_, p.isChain_adj_support, rfl⟩
  · exact List.head?_eq_some_head p.support_ne_nil ▸ congrArg some p.head_support
  · exact List.getLast?_eq_some_getLast p.support_ne_nil ▸ congrArg some p.getLast_support

open Finset

private def layer (n k : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard k

@[simp] private theorem mem_layer {n k : ℕ} {s : Finset (Fin n)} :
    s ∈ layer n k ↔ s.card = k := by simp [layer, mem_powersetCard]

private theorem layer_pos {n k : ℕ} (hk : k ≤ n) : 0 < (layer n k).card := by
  simpa [layer, card_powersetCard] using Nat.choose_pos hk

private theorem incidence {n k : ℕ} (f : Finset (Fin n) → Fin n → ℝ) :
    (∑ s ∈ layer n k, ∑ i ∈ sᶜ, f (insert i s) i) =
      ∑ t ∈ layer n (k+1), ∑ i ∈ t, f t i := by
  classical
  rw [sum_sigma' (layer n k) (fun s => sᶜ) (fun s i => f (insert i s) i),
    sum_sigma' (layer n (k+1)) (fun s => s) f]
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, i⟩ h
    simp only [mem_sigma, mem_layer, mem_compl] at h ⊢
    simp [card_insert_of_notMem h.2, h.1]
  · rintro ⟨s, i⟩ h
    simp only [mem_sigma, mem_layer, mem_compl] at h ⊢
    simp [card_erase_of_mem h.2, h.1]
  · rintro ⟨s, i⟩ h
    simp only [mem_sigma, mem_compl] at h
    simp [h.2]
  · rintro ⟨s, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · intro p _
    rfl

private theorem incidence_card {n k : ℕ} :
    ((layer n k).card : ℝ) * (n - k : ℕ) =
      ((layer n (k+1)).card : ℝ) * (k+1 : ℕ) := by
  have h := incidence (n := n) (k := k) (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_compl, Fintype.card_fin] at h
  convert h using 1
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun s hs => by rw [mem_layer.mp hs]
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun s hs => by rw [mem_layer.mp hs]

private def colourAt {n : ℕ} (c : Sym2 (Q n) → Bool) (x : Q n) (i : Fin n) : Bool :=
  c s(x, flip x {i})

private theorem colourAt_flip {n : ℕ} (c : Sym2 (Q n) → Bool) (x : Q n) (i : Fin n) :
    colourAt c (flip x {i}) i = colourAt c x i := by
  unfold colourAt
  rw [show flip (flip x {i}) {i} = x from flip_invol {i} x, Sym2.eq_swap]

private noncomputable def terminal {n : ℕ} (c : Sym2 (Q n) → Bool) (x y : Q n) (i : Fin n) : ℝ :=
  dist c x y (some (colourAt c y i))

private theorem shell_step_sum {n k : ℕ} (c : Sym2 (Q n) → Bool) (x : Q n) :
    (∑ t ∈ layer n (k+1), ∑ i ∈ t, terminal c x (flip x t) i) ≤
      ∑ s ∈ layer n k, ∑ i ∈ sᶜ, terminal c x (flip x s) i := by
  classical
  rw [← incidence (fun s i => terminal c x (flip x s) i)]
  refine sum_le_sum fun s _ => sum_le_sum fun i hi => ?_
  rw [mem_compl] at hi
  rw [← flip_insert x s i hi]
  unfold terminal
  rw [colourAt_flip]
  exact_mod_cast dist_extend c x (flip_adj (flip x s) i)

private noncomputable def shellMean {n : ℕ} (k : ℕ) (f : Q n → Finset (Fin n) → ℝ) : ℝ :=
  (∑ x : Q n, ∑ s ∈ layer n k, f x s) / ((Fintype.card (Q n) : ℝ) * (layer n k).card)

private theorem shellMean_mono {n k : ℕ} {f g : Q n → Finset (Fin n) → ℝ}
    (h : ∀ x s, s ∈ layer n k → f x s ≤ g x s) :
    shellMean k f ≤ shellMean k g := by
  unfold shellMean
  gcongr with x _ s hs
  exact h x s hs

private theorem shellMean_add {n k : ℕ} (f g : Q n → Finset (Fin n) → ℝ) :
    shellMean k (fun x s => f x s + g x s) = shellMean k f + shellMean k g := by
  simp only [shellMean, sum_add_distrib, add_div]

private theorem shellMean_const {n k : ℕ} (hk : k ≤ n) (b : ℝ) :
    shellMean (n := n) k (fun _ _ => b) = b := by
  have hc : (0 : ℝ) < Fintype.card (Q n) := by exact_mod_cast Fintype.card_pos
  have hs : (0 : ℝ) < (layer n k).card := by exact_mod_cast layer_pos hk
  simp only [shellMean, sum_const, nsmul_eq_mul, card_univ]
  rw [← mul_assoc, mul_div_cancel_left₀ _ (mul_pos hc hs).ne']

private theorem shellMean_flip {n k : ℕ} (f : Q n → Finset (Fin n) → ℝ) :
    shellMean k (fun x s => f (flip x s) s) = shellMean k f := by
  unfold shellMean
  congr 1
  rw [sum_comm, sum_comm (s := (univ : Finset (Q n)))]
  exact sum_congr rfl fun s _ =>
    Fintype.sum_equiv ((flip_invol s).toPerm _) _ _ (fun x => rfl)

private noncomputable def outgoing {n : ℕ} (c : Sym2 (Q n) → Bool) (k : ℕ) : ℝ :=
  shellMean k fun x s => (∑ i ∈ sᶜ, terminal c x (flip x s) i) / (n-k : ℕ)

private noncomputable def incoming {n : ℕ} (c : Sym2 (Q n) → Bool) (k : ℕ) : ℝ :=
  shellMean k fun x s => (∑ i ∈ s, terminal c x (flip x s) i) / k

private theorem incoming_le_outgoing {n k : ℕ} (_hk : k < n) (c : Sym2 (Q n) → Bool) :
    incoming c (k+1) ≤ outgoing c k := by
  unfold incoming outgoing shellMean
  simp_rw [← sum_div, div_div]
  have hc := incidence_card (n := n) (k := k)
  have he : (↑(k+1) : ℝ) * (↑(Fintype.card (Q n)) * ↑(layer n (k+1)).card) =
      (↑(n-k : ℕ) : ℝ) * (↑(Fintype.card (Q n)) * ↑(layer n k).card) := by
    calc
      _ = (Fintype.card (Q n) : ℝ) * ((layer n (k+1)).card * (↑(k+1) : ℝ)) := by ring
      _ = _ := by rw [← hc]; ring
  rw [he]
  gcongr with x _
  exact shell_step_sum c x

private theorem plain_le_incoming {n k : ℕ} (hk : 0 < k) (c : Sym2 (Q n) → Bool) :
    (shellMean k fun x s => (dist c x (flip x s) none : ℝ)) ≤ incoming c k := by
  apply shellMean_mono
  intro x s hs
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  apply (le_div_iff₀ hkr).2
  rw [← mem_layer.mp hs, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => by
    unfold terminal
    exact_mod_cast dist_plain_le c x (flip x s) (some (colourAt c (flip x s) i))

private theorem outgoing_zero {n : ℕ} (c : Sym2 (Q n) → Bool) : outgoing c 0 = 0 := by
  have h : outgoing c 0 ≤ 0 := by
    rw [← shellMean_const (Nat.zero_le n) 0]
    apply shellMean_mono
    intro x s hs
    have e : s = ∅ := card_eq_zero.mp (mem_layer.mp hs)
    subst s
    have hx : flip x ∅ = x := funext fun i => by simp [flip]
    simp [terminal, hx, dist_self]
  apply le_antisymm h
  unfold outgoing shellMean terminal
  positivity

private theorem sum_const_if {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (a : ℝ) : ∑ x ∈ s, (if P x then a else 0) = ((s.filter P).card : ℝ) * a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

private theorem incidence_one {n k : ℕ} (hk : 0 < k) (i : Fin n) (a : ℝ) :
    ∑ s ∈ layer n k, (if i ∈ s then a else 0) = (Nat.choose (n-1) (k-1) : ℝ) * a := by
  rw [sum_const_if]
  have h := card_filter_powersetCard_subset ({i} : Finset (Fin n)) univ k
    (subset_univ _) (by simpa using (Nat.succ_le_of_lt hk))
  simpa [layer] using congrArg (fun m : ℕ => (m : ℝ) * a) h

private def pairsCount (n k : ℕ) : ℕ :=
  if 2 ≤ k then Nat.choose (n-2) (k-2) else 0

private theorem incidence_two {n k : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℝ) :
    ∑ s ∈ layer n k, (if i ∈ s ∧ j ∈ s then a else 0) = (pairsCount n k : ℝ) * a := by
  classical
  by_cases hk : 2 ≤ k
  · rw [sum_const_if, pairsCount, if_pos hk]
    have h := card_filter_powersetCard_subset ({i,j} : Finset (Fin n)) univ k
      (subset_univ _) (by simpa [hij] using hk)
    simpa [layer, hij, insert_subset_iff] using congrArg (fun m : ℕ => (m : ℝ) * a) h
  · rw [pairsCount, if_neg hk, Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro s hs
    apply if_neg
    intro h
    have hsub : ({i,j} : Finset (Fin n)) ⊆ s := by simp [insert_subset_iff, h]
    have hcard := card_le_card hsub
    simp [hij, mem_layer.mp hs] at hcard
    omega

private theorem one_identity {n k : ℕ} (hk : 0 < k) :
    (n : ℝ) * Nat.choose (n-1) (k-1) = ((layer n k).card : ℝ) * k := by
  calc
    _ = ∑ i : Fin n, ∑ s ∈ layer n k, (if i ∈ s then (1 : ℝ) else 0) := by
      simp [incidence_one hk, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      calc
        _ = ∑ _s ∈ layer n k, (k : ℝ) := by
          refine sum_congr rfl fun s hs => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          simpa using congrArg ((↑) : ℕ → ℝ) (mem_layer.mp hs)
        _ = _ := by simp [nsmul_eq_mul]

private theorem counts_bound {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    let p : ℝ := Nat.choose (n-1) (k-1)
    let q : ℝ := pairsCount n k
    let L : ℝ := (layer n k).card
    0 ≤ p - q ∧ (p-q)*n ≤ L * (min k (n-k) : ℕ) := by
  dsimp
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    contradiction
  have h₁ := incidence_one hk i (1 : ℝ)
  have h₂ := incidence_one hk j (1 : ℝ)
  have h₃ := incidence_two (k := k) hij (1 : ℝ)
  simp only [mul_one] at h₁ h₂ h₃
  have hqp : (pairsCount n k : ℝ) ≤ Nat.choose (n-1) (k-1) := by
    rw [← h₁, ← h₃]
    apply sum_le_sum
    intro s _
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj]
  have hpq : 2 * (Nat.choose (n-1) (k-1) : ℝ) ≤ (layer n k).card + pairsCount n k := by
    rw [two_mul, ← h₃]
    nth_rw 1 [← h₁]
    rw [← h₂, ← sum_add_distrib]
    conv_rhs => rw [show ((layer n k).card : ℝ) = ∑ _s ∈ layer n k, (1 : ℝ) by simp]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro s _
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> norm_num [hi,hj]
  have hpn := one_identity (n := n) hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ pairsCount n k := Nat.cast_nonneg _
  constructor
  · linarith
  · by_cases h : k ≤ n-k
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right (by omega), Nat.cast_sub hkn.le]
      nlinarith [mul_le_mul_of_nonneg_right hpq hn]

private theorem sum_sq_shell {n k : ℕ} (hk : 0 < k) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) :
    ∑ s ∈ layer n k, (∑ i ∈ s, a i)^2 =
      ((Nat.choose (n-1) (k-1) : ℝ) - pairsCount n k) * ∑ i, (a i)^2 := by
  classical
  have hrewrite (s : Finset (Fin n)) :
      (∑ i ∈ s, a i)^2 =
        ∑ i : Fin n, ∑ j : Fin n, (if i ∈ s ∧ j ∈ s then a i * a j else 0) := by
    have hi : (∑ i : Fin n, if i ∈ s then a i else 0) = ∑ i ∈ s, a i := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [← hi, pow_two, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj]
  simp_rw [hrewrite]
  rw [sum_comm]
  simp_rw [sum_comm (s := layer n k)]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (if i = j then
          (Nat.choose (n-1) (k-1) : ℝ) * (a i * a j)
        else (pairsCount n k : ℝ) * (a i * a j)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simpa using incidence_one hk i (a i * a i)
      · simpa [h] using incidence_two (k := k) h (a i * a j)
    _ = _ := by
      let p : ℝ := Nat.choose (n-1) (k-1)
      let q : ℝ := pairsCount n k
      change (∑ i : Fin n, ∑ j : Fin n, if i=j then p * (a i*a j) else q*(a i*a j)) = _
      have hinner (i : Fin n) :
          (∑ j : Fin n, if i=j then p*(a i*a j) else q*(a i*a j)) =
            (p-q) * (a i)^2 := by
        have hterm (j : Fin n) :
            (if i=j then p*(a i*a j) else q*(a i*a j)) =
              (if j=i then (p-q) * (a i)^2 else 0) + q*(a i*a j) := by
          by_cases h : j=i
          · subst j
            simp
            ring
          · simp [h, Ne.symm h]
        simp_rw [hterm]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha]
        simp
      simp_rw [hinner, ← mul_sum]
      rfl
private theorem sum_abs_shell {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (ha₁ : ∀ i, |a i| ≤ 1) :
    ∑ s ∈ layer n k, |∑ i ∈ s, a i| ≤
      ((layer n k).card : ℝ) * Real.sqrt (min k (n-k) : ℕ) := by
  let L : ℝ := (layer n k).card
  let M : ℝ := (min k (n-k) : ℕ)
  let p : ℝ := Nat.choose (n-1) (k-1)
  let q : ℝ := pairsCount n k
  obtain ⟨hpq, hb⟩ : 0 ≤ p-q ∧ (p-q)*n ≤ L*M := counts_bound hk hkn
  have ha₂ : ∑ i, (a i)^2 ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by
        obtain ⟨hl, hu⟩ := abs_le.mp (ha₁ i)
        nlinarith [mul_nonneg (show 0 ≤ 1 - a i by linarith) (show 0 ≤ 1 + a i by linarith)]
      _ = _ := by simp
  have hvar : ∑ s ∈ layer n k, (∑ i ∈ s, a i)^2 ≤ L * M := by
    rw [sum_sq_shell hk a ha]
    exact (mul_le_mul_of_nonneg_left ha₂ hpq).trans hb
  have hcs := sum_mul_sq_le_sq_mul_sq (layer n k)
    (fun s => |∑ i ∈ s, a i|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, sum_const, nsmul_eq_mul] at hcs
  have hcs' : (∑ s ∈ layer n k, |∑ i ∈ s, a i|)^2 ≤ (L * Real.sqrt M)^2 := by
    calc
      _ ≤ (∑ s ∈ layer n k, (∑ i ∈ s, a i)^2) * L := by simpa [L] using hcs
      _ ≤ (L*M)*L := mul_le_mul_of_nonneg_right hvar (by positivity)
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M)]
        ring
  change _ ≤ L * Real.sqrt M
  nlinarith [show 0 ≤ L * Real.sqrt M by positivity]

private def bit (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def centered {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℝ :=
  bit (b i) - (∑ j, bit (b j)) / n

private theorem centered_sum {n : ℕ} (hn : 0 < n) (b : Fin n → Bool) :
    ∑ i, centered b i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold centered
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem centered_abs {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    |centered b i| ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h0 : 0 ≤ ∑ j, bit (b j) := sum_nonneg fun j _ => by cases b j <;> simp [bit]
  have h1 : ∑ j, bit (b j) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => by cases b j <;> simp [bit]
      _ = _ := by simp
  have h := div_nonneg h0 hn.le
  have h' := (div_le_one₀ hn).2 h1
  have hb : 0 ≤ bit (b i) ∧ bit (b i) ≤ 1 := by cases b i <;> simp [bit]
  unfold centered
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem terminal_sum {n : ℕ} (c : Sym2 (Q n) → Bool) (x y : Q n) (s : Finset (Fin n)) :
    ∑ i ∈ s, terminal c x y i =
      (s.card : ℝ) * (dist c x y (some false) : ℝ) +
      (∑ i ∈ s, bit (colourAt c y i)) *
        ((dist c x y (some true) : ℝ) - dist c x y (some false)) := by
  rw [mul_comm (∑ i ∈ s, bit (colourAt c y i)), mul_sum, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases he : colourAt c y i <;> simp [terminal, bit, he]

private theorem diff_means {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (b : Fin n → Bool) (s : Finset (Fin n)) (hs : s ∈ layer n k) :
    (∑ i ∈ sᶜ, bit (b i)) / (n-k : ℕ) - (∑ i ∈ s, bit (b i)) / k =
      -(n : ℝ) / ((k : ℝ) * (n-k : ℕ)) * (∑ i ∈ s, centered b i) := by
  classical
  have hc : s.card = k := mem_layer.mp hs
  have hpart : (∑ i ∈ s, bit (b i)) + (∑ i ∈ sᶜ, bit (b i)) = ∑ i, bit (b i) := by
    rw [← sum_union (disjoint_compl_right : Disjoint s sᶜ), union_compl]
  have hkn' : (0 : ℝ) < (↑(n-k : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkn)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (hk.trans hkn)
  simp only [centered, sum_sub_distrib, sum_const, hc, nsmul_eq_mul]
  rw [Nat.cast_sub hkn.le] at hkn' ⊢
  rw [← hpart]
  field_simp
  ring

private noncomputable def discrepancy {n : ℕ} (k : ℕ) (c : Sym2 (Q n) → Bool)
    (y : Q n) (s : Finset (Fin n)) : ℝ :=
  ((n : ℝ) / ((k : ℝ) * (n-k : ℕ))) * |∑ i ∈ s, centered (colourAt c y) i|

private theorem out_in_point {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (c : Sym2 (Q n) → Bool) (x y : Q n) (s : Finset (Fin n)) (hs : s ∈ layer n k) :
    (∑ i ∈ sᶜ, terminal c x y i) / (n-k : ℕ) ≤
      (∑ i ∈ s, terminal c x y i) / k + discrepancy k c y s := by
  classical
  let d : ℝ := (dist c x y (some true) : ℝ) - dist c x y (some false)
  have h₁ : (dist c x y (some true) : ℝ) ≤ dist c x y (some false) + 1 := by
    exact_mod_cast dist_compare c x y (some true) (some false)
  have h₂ : (dist c x y (some false) : ℝ) ≤ dist c x y (some true) + 1 := by
    exact_mod_cast dist_compare c x y (some false) (some true)
  have hd : |d| ≤ 1 := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  have hc := mem_layer.mp hs
  have hcc : sᶜ.card = n-k := by simp [card_compl, hc]
  have hkn' : (0 : ℝ) < (↑(n-k : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkn)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (sub_le_iff_le_add').mp
  rw [terminal_sum, terminal_sum, hc, hcc]
  simp only [add_div, mul_comm _ (dist c x y (some false) : ℝ),
    mul_div_cancel_right₀ _ hkn'.ne', mul_div_cancel_right₀ _ hk'.ne']
  have he :
      ((∑ i ∈ sᶜ, bit (colourAt c y i)) * d / (n-k : ℕ)) -
        ((∑ i ∈ s, bit (colourAt c y i)) * d / k) =
        ((∑ i ∈ sᶜ, bit (colourAt c y i)) / (n-k : ℕ) -
          (∑ i ∈ s, bit (colourAt c y i)) / k) * d := by ring
  rw [add_sub_add_left_eq_sub, he, diff_means hk hkn _ _ hs]
  apply (le_abs_self _).trans
  unfold discrepancy
  rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg (mul_nonneg hk'.le hkn'.le)]
  exact mul_le_of_le_one_right (by positivity) hd
private theorem scaled_deviation {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((n : ℝ) / ((k : ℝ) * (n-k : ℕ))) * Real.sqrt (min k (n-k) : ℕ) ≤
      2 / Real.sqrt (min k (n-k) : ℕ) := by
  let m : ℝ := (min k (n-k) : ℕ)
  let t : ℝ := (n-k : ℕ)
  have ht : 0 < t := by dsimp [t]; exact_mod_cast Nat.sub_pos_of_lt hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : 0 < m := by dsimp [m]; exact_mod_cast lt_min hk (Nat.sub_pos_of_lt hkn)
  have hmt : m ≤ t := by dsimp [m,t]; exact_mod_cast min_le_right k (n-k)
  have hmk : m ≤ (k : ℝ) := by dsimp [m]; exact_mod_cast min_le_left k (n-k)
  have hnt : (n : ℝ) = k + t := by dsimp [t]; rw [Nat.cast_sub hkn.le]; ring
  have hnm : (n : ℝ) * m ≤ 2*((k : ℝ)*t) := by
    rw [hnt, add_mul]
    nlinarith [mul_le_mul_of_nonneg_left hmt hk'.le, mul_le_mul_of_nonneg_left hmk ht.le]
  change ((n : ℝ) / ((k : ℝ)*t)) * Real.sqrt m ≤ 2 / Real.sqrt m
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  calc
    _ ≤ (2/m) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (mul_pos hk' ht) hm).2 hnm) hs.le
    _ = _ := by
      field_simp
      nlinarith [Real.sq_sqrt hm.le]

private theorem mean_discrepancy {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (c : Sym2 (Q n) → Bool) :
    (shellMean k fun x s => discrepancy k c (flip x s) s) ≤
      2 / Real.sqrt (min k (n-k) : ℕ) := by
  rw [shellMean_flip, ← shellMean_const (n := n) hkn.le
    (2 / Real.sqrt (min k (n-k) : ℕ))]
  unfold shellMean
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  apply sum_le_sum
  intro y _
  unfold discrepancy
  rw [← mul_sum, sum_const, nsmul_eq_mul]
  have hcoal : 0 ≤ ((n : ℝ) / ((k : ℝ) * (n-k : ℕ))) := by positivity
  calc
    _ ≤ ((n : ℝ) / ((k : ℝ)*(n-k : ℕ))) *
        (((layer n k).card : ℝ) * Real.sqrt (min k (n-k) : ℕ)) :=
      mul_le_mul_of_nonneg_left
        (sum_abs_shell hk hkn (centered (colourAt c y))
          (centered_sum (hk.trans hkn) _) (centered_abs _)) hcoal
    _ = ((layer n k).card : ℝ) *
        (((n : ℝ) / ((k : ℝ)*(n-k : ℕ))) * Real.sqrt (min k (n-k) : ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_deviation hk hkn) (by positivity)

private theorem outgoing_step {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (c : Sym2 (Q n) → Bool) :
    outgoing c k ≤ outgoing c (k-1) + 2 / Real.sqrt (min k (n-k) : ℕ) := by
  have h : outgoing c k ≤ incoming c k + (shellMean k fun x s => discrepancy k c (flip x s) s) := by
    unfold outgoing incoming
    rw [← shellMean_add]
    exact shellMean_mono fun x s hs => out_in_point hk hkn c x (flip x s) s hs
  have hg := incoming_le_outgoing (k := k-1) (by omega) c
  rw [show k-1+1 = k by omega] at hg
  exact h.trans (add_le_add hg (mean_discrepancy hk hkn c))

private theorem sqrt_step (j : ℕ) (hj : 0 < j) :
    2 / Real.sqrt j ≤ 4 * (Real.sqrt j - Real.sqrt (j-1 : ℕ)) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have h0 := Real.sqrt_pos.2 hjr
  have h1 := Real.sqrt_le_sqrt (show ((j-1 : ℕ) : ℝ) ≤ j by exact_mod_cast Nat.sub_le j 1)
  have h2 := Real.sq_sqrt hjr.le
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ (↑(j-1 : ℕ) : ℝ) by positivity)
  have he : ((j-1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hj)
  apply (div_le_iff₀ h0).2
  nlinarith [sq_nonneg (Real.sqrt j - Real.sqrt (j-1 : ℕ))]

private noncomputable def potential (n k : ℕ) : ℝ :=
  4 * (Real.sqrt k + Real.sqrt (n-1 : ℕ) - Real.sqrt (n-1-k : ℕ))

private theorem potential_step {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    potential n (k-1) + 2 / Real.sqrt (min k (n-k) : ℕ) ≤ potential n k := by
  have ha := sqrt_step k hk
  have hb := sqrt_step (n-k) (Nat.sub_pos_of_lt hkn)
  have e₁ : n-1-(k-1) = n-k := by omega
  have e₂ : n-1-k = n-k-1 := by omega
  have hsum : 2 / Real.sqrt (min k (n-k) : ℕ) ≤
      2 / Real.sqrt k + 2 / Real.sqrt (n-k : ℕ) := by
    by_cases h : k ≤ n-k
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (by omega)]
      exact le_add_of_nonneg_left (by positivity)
  unfold potential
  rw [e₁, e₂]
  linarith

private theorem outgoing_le_potential {n k : ℕ} (hkn : k < n) (c : Sym2 (Q n) → Bool) :
    outgoing c k ≤ potential n k := by
  induction k with
  | zero => simp [outgoing_zero, potential]
  | succ k ih =>
    have hk : 0 < k+1 := Nat.succ_pos _
    have hp := outgoing_step hk hkn c
    have hq := potential_step hk hkn
    simp only [Nat.add_sub_cancel] at hp hq
    exact hp.trans ((add_le_add (ih (by omega)) le_rfl).trans hq)

private theorem potential_le {n k : ℕ} (hk : k ≤ n) :
    potential n k ≤ 8 * Real.sqrt n := by
  have h₁ := Real.sqrt_le_sqrt (show (k : ℝ) ≤ n by exact_mod_cast hk)
  have h₂ := Real.sqrt_le_sqrt (show ((n-1 : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1)
  have h₃ := Real.sqrt_nonneg (↑(n-1-k : ℕ))
  unfold potential
  linarith

private theorem plain_shell_bound {n k : ℕ} (hkn : k ≤ n) (c : Sym2 (Q n) → Bool) :
    (shellMean k fun x s => (dist c x (flip x s) none : ℝ)) ≤ 8 * Real.sqrt n := by
  cases k with
  | zero =>
    rw [← shellMean_const (n := n) (Nat.zero_le n) (8 * Real.sqrt n)]
    apply shellMean_mono
    intro x s hs
    have e : s = ∅ := card_eq_zero.mp (mem_layer.mp hs)
    subst s
    rw [show flip x ∅ = x from funext fun i => by simp [flip], dist_self]
    simp only [Nat.cast_zero]
    positivity
  | succ k =>
    have h : k < n := by omega
    exact (plain_le_incoming (Nat.succ_pos _) c).trans
      ((incoming_le_outgoing h c).trans ((outgoing_le_potential h c).trans (potential_le h.le)))
private def flipEquiv {n : ℕ} (x : Q n) : Finset (Fin n) ≃ Q n where
  toFun := flip x
  invFun := diff x
  left_inv := diff_flip x
  right_inv := flip_diff x

private theorem sum_layers {n : ℕ} (f : Finset (Fin n) → ℝ) :
    ∑ s : Finset (Fin n), f s = ∑ k ∈ range (n+1), ∑ s ∈ layer n k, f s := by
  have H : ∀ s ∈ (univ : Finset (Finset (Fin n))), s.card ∈ range (n+1) := by
    intro s _
    have hs := card_le_univ s
    rw [Fintype.card_fin] at hs
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to H f]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  ext s
  simp

private theorem sum_cube_layers {n : ℕ} (f : Q n → Q n → ℝ) :
    (∑ x : Q n, ∑ y : Q n, f x y) =
      ∑ k ∈ range (n+1), ∑ x : Q n, ∑ s ∈ layer n k, f x (flip x s) := by
  calc
    _ = ∑ x : Q n, ∑ s : Finset (Fin n), f x (flip x s) :=
      sum_congr rfl fun x _ => (Fintype.sum_equiv (flipEquiv x) _ _ (fun s => rfl)).symm
    _ = ∑ x : Q n, ∑ k ∈ range (n+1), ∑ s ∈ layer n k, f x (flip x s) :=
      sum_congr rfl fun x _ => sum_layers _
    _ = _ := sum_comm

private theorem total_bound {n : ℕ} (c : Sym2 (Q n) → Bool) :
    (∑ x : Q n, ∑ y : Q n, (dist c x y none : ℝ)) ≤
      8 * Real.sqrt n * (Fintype.card (Q n) : ℝ)^2 := by
  let B : ℝ := 8 * Real.sqrt n
  have he : B * (Fintype.card (Q n) : ℝ)^2 = ∑ _x : Q n, ∑ _y : Q n, B := by
    simp only [sum_const, nsmul_eq_mul, card_univ]
    ring
  change _ ≤ B * (Fintype.card (Q n) : ℝ)^2
  rw [he, sum_cube_layers, sum_cube_layers]
  apply sum_le_sum
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc : (0 : ℝ) < Fintype.card (Q n) := by exact_mod_cast Fintype.card_pos
  have hs : (0 : ℝ) < (layer n k).card := by exact_mod_cast layer_pos hkn
  have h := (div_le_iff₀ (mul_pos hc hs)).mp (plain_shell_bound hkn c)
  change _ ≤ B * ((Fintype.card (Q n) : ℝ) * (layer n k).card) at h
  have hconst : (∑ _x : Q n, ∑ _s ∈ layer n k, B) =
      B * ((Fintype.card (Q n) : ℝ) * (layer n k).card) := by
    simp only [sum_const, nsmul_eq_mul, card_univ]
    ring
  rw [hconst]
  exact h

private theorem pair_bound {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Q n)) (c : Sym2 (Q n) → Bool) :
    (∑ x : Q n, (D σ c x : ℝ)) / 2^n ≤ 17 * Real.sqrt n := by
  let V : ℝ := Fintype.card (Q n)
  let A : ℝ := ∑ x : Q n, ∑ y : Q n, (dist c x y none : ℝ)
  let T : ℝ := ∑ x : Q n, (D σ c x : ℝ)
  have hv : 0 < V := by dsimp [V]; exact_mod_cast Fintype.card_pos
  have hv' : V = 2^n := by simp [V]
  have hcard : ∑ _h : Q n, T = V*T := by simp [V, nsmul_eq_mul]
  have hsum : V*T ≤ A + A + V^2 := by
    rw [← hcard]
    calc
      _ ≤ ∑ h : Q n, ∑ x : Q n, ((dist c x h none : ℝ) + dist c h (σ x) none + 1) := by
        apply sum_le_sum
        intro h _
        apply sum_le_sum
        intro x _
        exact_mod_cast (D_le_dist σ c x).trans (dist_triangle c x h (σ x))
      _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ]
        have h₁ : ∑ h : Q n, ∑ x : Q n, (dist c x h none : ℝ) = A := sum_comm
        have h₂ : ∑ h : Q n, ∑ x : Q n, (dist c h (σ x) none : ℝ) = A :=
          sum_congr rfl fun h _ => Fintype.sum_equiv σ _ _ (fun x => rfl)
        rw [h₁, h₂]
        change A + A + V*V = _
        ring
  have hA : A ≤ 8 * Real.sqrt n * V^2 := total_bound c
  have hn' : 1 ≤ Real.sqrt (n : ℝ) := by
    have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    simpa using Real.sqrt_le_sqrt h'
  rw [← hv']
  change T / V ≤ _
  apply (div_le_iff₀ hv).2
  apply (mul_le_mul_iff_right₀ hv).1
  nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg V)]

end CubeSwitch

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199269.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 17
  obtain ⟨σ, c, _, hlt⟩ := hN (max N 2) (le_max_left _ _)
  exact (not_lt_of_ge (CubeSwitch.pair_bound (le_max_right N 2) σ c)) hlt
