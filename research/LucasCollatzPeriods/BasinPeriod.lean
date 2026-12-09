import Period
import LucasBasin

open OMA.S_oeis_a399721 Function
namespace LucasPeriods

/- Positivity and the mod-five invariant below are from @rickyrobinett's
   merged reduction, github.com/lefttosolve2/open-math-agents/pull/90128. -/
private lemma lucasPair_pos (k : ℕ) : 0 < (lucasPair k).1 ∧ 0 < (lucasPair k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [lucasPair]
    exact ⟨ih.2, Nat.add_pos_left ih.1 _⟩

private lemma lucas_pos (k : ℕ) : 0 < lucas k := (lucasPair_pos k).1

private lemma lucasPair_mod5 (k : ℕ) : (lucasPair k).2 % 5 = (3 * (lucasPair k).1) % 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [lucasPair]
    omega

private lemma lucas_pred_mod5 {k : ℕ} (hk : 1 ≤ k) :
    lucas (k - 1) % 5 = (2 * lucas k) % 5 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := lucasPair_mod5 j
  simp only [Nat.add_sub_cancel, lucas, lucasPair]
  omega

private lemma greedyIndices_sum : ∀ fuel m : ℕ, m ≤ fuel →
    ((greedyIndices fuel m).map lucas).sum = m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this
    rfl
  | fuel + 1, 0, _ => rfl
  | fuel + 1, 1, _ => rfl
  | fuel + 1, 2, _ => rfl
  | fuel + 1, m + 3, hm => by
    simp only [greedyIndices, List.map_cons, List.sum_cons]
    let B := 2 * (m + 3).log2 + 1
    let k := Nat.findGreatest (fun i => lucas i ≤ m + 3) B
    have h2le : 2 ≤ B := by
      have : 1 ≤ (m + 3).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      omega
    have h2ok : lucas 2 ≤ m + 3 := by
      have : lucas 2 = 3 := rfl
      omega
    have hk_le : lucas k ≤ m + 3 :=
      Nat.findGreatest_spec (P := fun i => lucas i ≤ m + 3) (m := 2) h2le h2ok
    have hk_pos : 0 < lucas k := lucas_pos k
    have hrem : m + 3 - lucas k ≤ fuel := by omega
    change lucas k + ((greedyIndices fuel (m + 3 - lucas k)).map lucas).sum = m + 3
    rw [greedyIndices_sum fuel (m + 3 - lucas k) hrem]
    omega

private lemma indices_sum (n : ℕ) : ((indices n).map lucas).sum = n :=
  greedyIndices_sum n n le_rfl

private lemma sum_shift_mod5 : ∀ (l : List ℕ), (∀ k ∈ l, 1 ≤ k) →
    ((l.map (fun k => k - 1)).map lucas).sum % 5 = (2 * (l.map lucas).sum) % 5
  | [], _ => rfl
  | k :: ks, h => by
    have hk : 1 ≤ k := h k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    have h1 := lucas_pred_mod5 hk
    have h2 := sum_shift_mod5 ks hks
    omega

private lemma step_mod5 (n : ℕ) : step n % 5 = (2 * n) % 5 := by
  unfold step
  dsimp only
  split_ifs with h0 hcanon
  · rfl
  · have hpos : ∀ k ∈ indices n, 1 ≤ k := by
      intro k hk
      by_contra hlt
      have : k = 0 := by omega
      subst this
      exact h0 hk
    rw [sum_shift_mod5 (indices n) hpos, indices_sum n]
  · rfl

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  dsimp only
  split_ifs with h0 hcanon
  · omega
  · have hne : indices n ≠ [] := by
      intro hemp
      have := indices_sum n
      rw [hemp] at this
      simp at this
      omega
    cases hd : indices n with
    | nil => exact absurd hd hne
    | cons k ks =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_pos_left (lucas_pos (k - 1)) _
  · omega

private lemma iter_step_pos (t : ℕ) {n : ℕ} (hn : 0 < n) : 0 < step^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

private lemma iter_step_mod5_iff (t n : ℕ) : (step^[t] n) % 5 = 0 ↔ n % 5 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_mod5]
    have h2 : (2 * step^[t] n) % 5 = 0 ↔ (step^[t] n) % 5 = 0 := by omega
    exact h2.trans ih

private theorem basin_of_small_iterate {n : ℕ} (hn : 0 < n)
    (h : ¬ ∀ i : ℕ, 20000 ≤ step^[i] n) :
    ∃ k : ℕ, let x := step^[k] n
             if n % 5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  have small : OMA.R_oeis_a399721_R2.H1 := OMA.solution
  obtain ⟨j,hj⟩ := small _ (iter_step_pos i hn) hi.le
  refine ⟨j+i, ?_⟩
  simp only [Function.iterate_add_apply]
  simpa only [iter_step_mod5_iff] using hj

theorem short_cycle_hits_attractor {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hlen : t ≤ 60) (ret : step^[t] n = n) :
    ∃ k : ℕ, let x := step^[k] n
             if n % 5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23 := by
  apply basin_of_small_iterate hn
  intro h
  have := at_least_61 ht ret h
  omega

theorem period_multiple_four {n t : ℕ} (hn : n % 5 ≠ 0) (ret : step^[t] n = n) :
    t % 4 = 0 := by
  have four (z : ℕ) : step^[4] z % 5 = z % 5 := by
    change step (step (step (step z))) % 5 = z % 5
    have := step_mod5 z
    have := step_mod5 (step z)
    have := step_mod5 (step (step z))
    have := step_mod5 (step (step (step z)))
    omega
  have phase (k : ℕ) : step^[k] n % 5 = step^[k%4] n % 5 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · rw [Nat.mod_eq_of_lt hk]
      · have hk' : k = 4+(k-4) := by omega
        calc
          _ = step^[4] (step^[k-4] n) % 5 := by
            conv_lhs => rw [hk', Function.iterate_add_apply]
          _ = step^[k-4] n % 5 := four _
          _ = step^[(k-4)%4] n % 5 := ih _ (by omega)
          _ = _ := by rw [show (k-4)%4=k%4 by omega]
  have h := phase t
  rw [ret] at h
  have a := step_mod5 n
  have b := step_mod5 (step n)
  have c := step_mod5 (step (step n))
  have small := Nat.mod_lt t (by decide : 0 < 4)
  generalize he : t%4 = v at h small ⊢
  interval_cases v <;> first | rfl | (dsimp [Function.iterate_succ_apply'] at h; omega)

theorem nonmultiple_period {n t : ℕ} (hn : n % 5 ≠ 0) (ht : 0 < t) (ret : step^[t] n = n)
    (above : ∀ i : ℕ, 1000000000 ≤ step^[i] n) : 29512 ≤ t := by
  obtain ⟨a,b,ha,hb,he⟩ := coordinates_billion ht ret above
  have mod4 := period_multiple_four hn ret
  by_contra! h
  have : a = 1 := by omega
  have : b = 1 ∨ b = 2 := by omega
  omega

theorem short_nonmultiple_cycle {n t : ℕ} (hn : 0 < n) (h5 : n % 5 ≠ 0)
    (ht : 0 < t) (hlen : t ≤ 99) (ret : step^[t] n = n) :
    ∃ k : ℕ, step^[k] n = 2 ∨ step^[k] n = 23 := by
  have h : ¬ ∀ i : ℕ, 20000 ≤ step^[i] n := by
    intro above
    obtain ⟨a,b,ha,hb,he⟩ := coordinates_20000 ht ret above
    have mod4 := period_multiple_four h5 ret
    have : a = 1 := by omega
    have : b = 1 ∨ b = 2 := by omega
    omega
  simpa only [if_neg h5] using basin_of_small_iterate hn h

end LucasPeriods
#print axioms LucasPeriods.short_cycle_hits_attractor
#print axioms LucasPeriods.nonmultiple_period
#print axioms LucasPeriods.short_nonmultiple_cycle
