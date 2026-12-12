import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R3
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# Concentration at the first exit from a finite interval

H1 transfers a lower bound for arrivals within a deadline to arrivals
obeying a height cap. H2 is the fixed-target clock input. See
https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean
for the stronger 10.46 times natural logarithm estimate.

H3 asks only about finite directed graphs, at arbitrarily large scales.
Each start is charged to its last vertex before exceeding the cap.
Count starts exiting through one specified vertex during one time
window. H3 requires the largest such count to be sublinear along a
subsequence, for each fixed cap multiplier. No uniformity in this
multiplier is required. Compare the discussion of capped trees at
https://rstation.ai/r/collatz/posts/111

If b has an unbounded orbit, all capped arrivals at b share the same
subsequent first exit. Their exit times differ by at most the initial
deadline. The time from b to the last vertex is at most the cap, since
a repetition would prevent the exit.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R3

open CollatzConjecture Function Finset
open scoped Classical

def H1 : Prop :=
  ∀ b d : ℕ, 0 < b → 0 < d → ∃ K M : ℕ, 0 < K ∧ ∀ m ≥ M,
    let X := 2^(4000*m)
    X ≤ d * #((range X).filter fun n =>
      ∃ t ≤ 29200*m, collatzStep^[t] n = b) →
    X ≤ 2*d * #((range X).filter fun n =>
      ∃ t ≤ 29200*m, collatzStep^[t] n = b ∧ ∀ j ≤ t, collatzStep^[j] n ≤ K*X)

def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ¬ 3 ∣ b → ∃ d M : ℕ, 0 < d ∧ ∀ m ≥ M,
    let X := 2^(4000*m)
    X ≤ d * #((range X).filter fun n =>
      ∃ t ≤ 29200*m, collatzStep^[t] n = b)

def H3 : Prop :=
  ∀ K d M : ℕ, 0 < K → 0 < d → ∃ m ≥ M,
    let X := 2^(4000*m)
    ∀ w ≤ K*X, K*X < collatzStep w → ∀ r ≤ K*X,
      d * #((range X).filter fun n =>
        ∃ t ≤ 29200*m, collatzStep^[t+r] n = w ∧
          ∀ j ≤ t+r, collatzStep^[j] n ≤ K*X) < X

lemma firstExit {b L : ℕ} (a : b ≤ L) (u : ∃ t : ℕ, L < collatzStep^[t] b) :
    ∃ r ≤ L, L < collatzStep (collatzStep^[r] b) ∧ ∀ j ≤ r, collatzStep^[j] b ≤ L := by
  let e := Nat.find u
  have above : L < collatzStep^[e] b := Nat.find_spec u
  have prior (j : ℕ) (hj : j < e) : collatzStep^[j] b ≤ L :=
    le_of_not_gt (Nat.find_min u hj)
  have noRepeat (i j : ℕ) (ij : i < j) (je : j < e)
      (eq : collatzStep^[i] b = collatzStep^[j] b) : False := by
    have old := prior (e-j+i) (by omega)
    rw [iterate_add_apply,eq,← iterate_add_apply,Nat.sub_add_cancel je.le] at old
    exact (not_lt.mpr old) above
  have inj : Set.InjOn (fun i => collatzStep^[i] b) ↑(range e) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|l|l
    · exact (noRepeat i j l (mem_range.mp hj) eq).elim
    · exact l
    · exact (noRepeat j i l (mem_range.mp hi) eq.symm).elim
  have h := card_le_card_of_injOn (t:=range (L+1)) (fun i => collatzStep^[i] b)
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (prior i (mem_range.mp hi)))) inj
  rw [card_range,card_range] at h
  have ep : 0 < e := by
    by_contra! he
    rw [show e=0 by omega,iterate_zero_apply] at above
    omega
  refine ⟨e-1,by omega,?_,fun j hj => prior j (by omega)⟩
  rw [← iterate_succ_apply' collatzStep,show (e-1).succ = e by omega]
  exact above

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2.H2 := by
  intro cap clock thin b hb _ unit _ _
  have cop : ¬3 ∣ b := by omega
  obtain ⟨d,N,hd,arrive⟩ := clock b (by omega) cop
  obtain ⟨K,M,hK,bounded⟩ := cap b d (by omega) hd
  obtain ⟨m,hm,rare⟩ := thin K (2*d) (N+M+b) hK (by omega)
  let X := 2^(4000*m)
  have bx : b ≤ K*X :=
    le_trans (le_trans (show b ≤ 4000*m by omega) Nat.lt_two_pow_self.le)
      (Nat.le_mul_of_pos_left _ hK)
  by_contra! escape
  obtain ⟨r,hr,out,prior⟩ := firstExit bx (escape (K*X))
  let w := collatzStep^[r] b
  have many := bounded m (by omega) (arrive m (by omega))
  apply (not_lt_of_ge (many.trans _)) (rare w (prior r le_rfl) out r hr)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨low,t,ht,hit,safe⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨low,t,ht,?_,?_⟩
  · rw [add_comm t,iterate_add_apply,hit]
  · intro j hj
    by_cases q : j ≤ t
    · exact safe j q
    · rw [show j=j-t+t by omega,iterate_add_apply,hit]
      exact prior _ (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R3
