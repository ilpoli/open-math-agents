import ShellCount

/-! A counterexample occupies a positive fraction of every sufficiently large
octave, even among odd starts which do attain the Korec power drop. -/

namespace FiniteDistortion.ThinShell
open CollatzConjecture Function Finset
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

abbrev Visits (n a : ℕ) := ∃ i : ℕ, collatzStep^[i] n = a

private theorem next_one (x : ℕ) : Visits x 1 ↔ Visits (collatzStep x) 1 := by
  constructor
  · rintro ⟨t,ht⟩
    cases t with
    | zero =>
      have : x = 1 := ht
      subst x
      exact ⟨2,by decide +kernel⟩
    | succ t => exact ⟨t,by simpa only [iterate_succ_apply] using ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t+1,by simpa only [iterate_succ_apply] using ht⟩

private theorem visits_preserve {x a : ℕ} (h : Visits x a) : Visits x 1 ↔ Visits a 1 := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (next_one _)

/-- Every unit target has a one-letter odd predecessor equal to five modulo six. -/
private theorem predecessor_five {a : ℕ} (hu : ¬ 3 ∣ a) :
    ∃ b, b%6=5 ∧ Visits b a := by
  have candidate : ∃ v : ℕ, 2^v*a % 18 = 16 := by
    have hh : a % 9 < 9 := Nat.mod_lt _ (by decide)
    interval_cases h : a % 9 <;> first
      | omega
      | exact ⟨1,by norm_num; omega⟩
      | exact ⟨2,by norm_num; omega⟩
      | exact ⟨3,by norm_num; omega⟩
      | exact ⟨4,by norm_num; omega⟩
      | exact ⟨5,by norm_num; omega⟩
      | exact ⟨6,by norm_num; omega⟩
  obtain ⟨v,hv⟩ := candidate
  let b := 6*(2^v*a/18)+5
  have eqn : 3*b+1=2^v*a := by dsimp [b]; omega
  exact ⟨b,by dsimp [b]; omega,v+1,collatz_syracuse_step (by dsimp [b]; omega) eqn⟩

private theorem bad_five {n : ℕ} (hn : 0 < n) (bad : ¬ Visits n 1) :
    ∃ b : ℕ, b%6=5 ∧ ¬ Visits b 1 := by
  obtain ⟨v,m,repr,odd⟩ := exists_two_pow_mul_odd n hn
  have to_m : Visits n m := ⟨v,by rw [repr,collatz_two_pow_mul]⟩
  have step : collatzStep m = 3*m+1 := by
    exact if_neg (by rw [Nat.even_iff]; omega)
  obtain ⟨b,hb,path⟩ := predecessor_five (a:=3*m+1) (by omega)
  refine ⟨b,hb,?_⟩
  intro good
  have h := (visits_preserve path).mp good
  rw [← step] at h
  exact bad ((visits_preserve to_m).mpr ((next_one m).mpr h))

def Exception (m : ℕ) := Odd m ∧ (∃ i : ℕ, (collatzStep^[i] m)^5 < m^4) ∧ ¬ Visits m 1

open scoped Classical
noncomputable def exceptions (k : ℕ) := (Ico (2^k) (2^(k+1))).filter Exception

theorem positive_every_shell
    (weight : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H2)
    {n : ℕ} (hn : 0<n) (bad : ¬ Visits n 1) :
    ∃ c K : ℕ, 0<c ∧ ∀ k ≥ K, 2^k ≤ c*(exceptions k).card := by
  obtain ⟨b,hb,bb⟩ := bad_five hn bad
  obtain ⟨c,K,hc,counts⟩ := ShellCount.shell_count weight hb
  refine ⟨c,max K (b^5),hc,?_⟩
  intro k hk
  obtain ⟨S,hS,hcard⟩ := counts k ((le_max_left ..).trans hk)
  apply hcard.trans (Nat.mul_le_mul_left c (card_le_card ?_))
  intro m hm
  obtain ⟨lo,hi,odd,t,hit⟩ := hS m hm
  have hlt : b^5 < m := lt_of_le_of_lt ((le_max_right ..).trans hk) ((nat_lt_two_pow k).trans_le lo)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,odd,
    ⟨t,by rw [hit]; exact hlt.trans_le (Nat.le_self_pow (by decide : 4 ≠ 0) m)⟩,
    fun h => bb ((visits_preserve ⟨t,hit⟩).mp h)⟩

theorem thin_shell_iff
    (weight : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H2) :
    (∀ n : ℕ, 0<n → Visits n 1) ↔
      (∀ d K : ℕ, 0<d → ∃ k ≥ K, d*(exceptions k).card < 2^k) := by
  constructor
  · intro h d K _
    refine ⟨K,le_rfl,?_⟩
    have h0 : exceptions K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hi,_,_,bad⟩ := mem_filter.mp hm
      have lo := (mem_Ico.mp hi).1
      exact bad (h _ ((by positivity : 0<(2:ℕ)^K).trans_le lo))
    simp [h0]
  · intro thin n hn
    by_contra bad
    obtain ⟨c,K,hc,lower⟩ := positive_every_shell weight hn bad
    obtain ⟨k,hk,small⟩ := thin c K hc
    exact (Nat.not_lt_of_ge (lower k hk)) small

#print axioms positive_every_shell
#print axioms thin_shell_iff
end FiniteDistortion.ThinShell
