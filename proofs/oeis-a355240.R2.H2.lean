import OMAReductions.R_oeis_a355240_R2

/-!
# Classifying near-returns through a state at most 2048
Credit: @ilpoli

For each state v reached from a small positive integer, the only starts
that could return to a neighbor at v are v-1 and v+1. Test their first
return or arrival at one by direct kernel computation. To cover the
entire forward orbit it suffices to walk until falling below its start,
then use strong induction. All terminating checks have a fuel bound,
and exhausted fuel causes the check to fail.
-/

namespace SmallNearReturn
open OMA.S_oeis_a355240
def allowed (L : ℕ) : Bool := [3,8,13,44,75,88,101,119].contains L

def good (k : ℕ) : Prop := ∀ L, Counted k L → allowed L = true

def testStart (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, t, x =>
    if x=1 then true else if x=k-1 ∨ x=k+1 then allowed t
    else testStart k fuel (t+1) (collatz x)

def test (k : ℕ) := k < 5 || testStart k 1024 1 (collatz k)

private theorem test_sound {k : ℕ} (ht : test k = true) : good k := by
  intro L h
  obtain ⟨hk, hpos, hbefore, rfl⟩ := h
  simp [test,show ¬k<5 by omega] at ht
  let A := {i : ℕ | 1 ≤ i ∧ (collatz^[i] k = k-1 ∨ collatz^[i] k = k+1)}
  have ha : A.Nonempty := by
    by_contra hn
    have empty := Set.not_nonempty_iff_eq_empty.mp hn
    change 1 ≤ sInf A at hpos
    simp [empty] at hpos
  have htarget := Nat.sInf_mem ha
  change 1 ≤ hitAdj k ∧ _ at htarget
  let O := {i : ℕ | 1 ≤ i ∧ collatz^[i] k = 1}
  have walk (f t : ℕ) (ht1 : 1 ≤ t) (htL : t ≤ hitAdj k)
      (hc : testStart k f t (collatz^[t] k) = true) : allowed (hitAdj k) = true := by
    induction f generalizing t with
    | zero => simp [testStart] at hc
    | succ f ih =>
      simp only [testStart] at hc
      split at hc
      next done =>
        have mem : t ∈ O := ⟨ht1,done⟩
        have le : hitOne k ≤ t := Nat.sInf_le mem
        have spec := Nat.sInf_mem (Set.nonempty_of_mem mem)
        change 1 ≤ hitOne k ∧ _ at spec
        omega
      next =>
        split at hc
        next hadj =>
          have le : hitAdj k ≤ t := Nat.sInf_le (s:=A) ⟨ht1,hadj⟩
          simpa [le_antisymm htL le] using hc
        next hn =>
          have lt : t < hitAdj k := by
            by_contra! h
            have := le_antisymm htL h
            subst t
            exact hn htarget.2
          exact ih (t+1) (by omega) (by omega) (by simpa only [Function.iterate_succ_apply'] using hc)
  exact walk 1024 1 le_rfl hpos (by simpa using ht)

def childrenGood (v : ℕ) : Prop := good (v-1) ∧ good (v+1)

/-- Inspect each orbit only until it falls below its own start. -/
def testDescent (root : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, v => if v < root then true else
      test (v-1) && test (v+1) && testDescent root f (collatz v)

theorem collatz_pos {v : ℕ} (hv : 0 < v) : 0 < collatz v := by
  unfold collatz
  split <;> omega

theorem descent_sound {root f v : ℕ} (hv : 0 < v)
    (h : testDescent root f v = true)
    (prev : ∀ u, 0 < u → u < root → ∀ j, childrenGood (collatz^[j] u)) :
    ∀ j, childrenGood (collatz^[j] v) := by
  induction f generalizing v with
  | zero => simp [testDescent] at h
  | succ f ih =>
    simp only [testDescent] at h
    split at h
    next small => exact prev v hv small
    next =>
      simp only [Bool.and_eq_true] at h
      intro j
      cases j with
      | zero => exact ⟨test_sound h.1.1,test_sound h.1.2⟩
      | succ j => rw [Function.iterate_succ_apply]; exact ih (collatz_pos hv) h.2 j

theorem small_sound (B : ℕ)
    (h : ∀ m : ℕ, 2 ≤ m → m ≤ B → testDescent m 1024 m = true) :
    ∀ m : ℕ, 0 < m → m ≤ B → ∀ j, childrenGood (collatz^[j] m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hB
    by_cases small : m=1
    · subst m
      have stable : ∀ j, collatz^[j] 1 ∈ ([1,2,4] : List ℕ) := by
        intro j
        induction j with
        | zero => decide
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ih
          rcases ih with h|h|h <;> rw [h] <;> decide
      intro j
      have hh := stable j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with hh|hh|hh <;> rw [hh] <;>
        exact ⟨test_sound (by decide),test_sound (by decide)⟩
    · exact descent_sound hm (h m (by omega) hB)
        (fun u hu hlt => ih u hlt hu (by omega))

theorem small_minimum (B : ℕ) (cert : ∀ m : ℕ, 2 ≤ m → m ≤ B → testDescent m 1024 m = true)
    {k L : ℕ} (h : Counted k L) (small : ∃ t ≤ L, collatz^[t] k ≤ B) :
    allowed L = true := by
  obtain ⟨t,ht,hm⟩ := small
  have hk := h.1
  have reachPos : ∀ i, 0 < collatz^[i] k := by
    intro i
    induction i with
    | zero => simpa using (show 0<k by omega)
    | succ i ih => rw [Function.iterate_succ_apply']; exact collatz_pos ih
  have cover := small_sound B cert _ (reachPos t) hm (L-t)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht] at cover
  have ha : ({i : ℕ | 1 ≤ i ∧ (collatz^[i] k = k-1 ∨ collatz^[i] k = k+1)} : Set ℕ).Nonempty := by
    by_contra hn
    have emp := Set.not_nonempty_iff_eq_empty.mp hn
    have hpos := h.2.1
    simp [hitAdj,emp] at hpos
  have adj := (Nat.sInf_mem ha).2
  change collatz^[hitAdj k] k=k-1 ∨ collatz^[hitAdj k] k=k+1 at adj
  rw [← h.2.2.2] at adj
  rcases adj with he|he <;> rw [he] at cover
  · have eq : k-1+1=k := by omega
    exact (eq ▸ cover.2) L h
  · simpa using cover.1 L h

def blockOK (start size : ℕ) := (List.range size).all (fun i => testDescent (start+i) 1024 (start+i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem blocks (b : Fin 32) : blockOK (2 + 64*b.val) 64 = true := by
  fin_cases b <;> decide +kernel

theorem certificate (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 2048) : testDescent m 1024 m = true := by
  let b : Fin 32 := ⟨(m-2)/64,by omega⟩
  have hh := List.all_eq_true.mp (blocks b) ((m-2)%64) (List.mem_range.mpr (by omega))
  have eq : 2+64*b.val+(m-2)%64=m := by dsimp [b];omega
  simpa only [eq] using hh

end SmallNearReturn

theorem OMA.solution : OMA.R_oeis_a355240_R2.H2 :=
  fun _ _ h visits => SmallNearReturn.small_minimum 2048 SmallNearReturn.certificate h visits
