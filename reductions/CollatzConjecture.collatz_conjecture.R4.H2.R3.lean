import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H2.R3
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# A neighbor criterion for a nearly universal Collatz target

H1 concerns arbitrary invariant equivalence relations. It gives concentration
in a single class if the frequency of changes of class between neighbors
satisfies a quantitative estimate. At the lower cutoff in H1, the requested
bound is an inverse square root of the logarithm with a saving of seven
powers of its logarithm.

H2 asks for this saving only for neighbors whose forward orbits are disjoint.
The meeting times may differ by any amount. Bounds for failing to meet at the
same time before a fixed deadline do not supply this saving.

The argument below uses a common forward iterate for any finite subset of
a class and converts prefix counts to harmonic weights.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R3
open CollatzConjecture Finset Function
open scoped Classical

def H1 : Prop :=
  ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ n, R n (collatzStep n)) →
    (∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ X : ℕ, 2^(2*(2^j)^2) ≤ X →
      2^j*(j+1)^7 * ((range X).filter (fun n => ¬ R n (n+1))).card ≤ X) →
    ∀ D : ℕ, ∃ z N : ℕ, ∀ X : ℕ, N ≤ X →
      D * ((range X).filter (fun n => ¬ R n z)).card ≤ X

def H2 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ X : ℕ, 2^(2*(2^j)^2) ≤ X →
    2^j*(j+1)^7 * ((range X).filter (fun n =>
      ¬ ∃ i k : ℕ, collatzStep^[i] n = collatzStep^[k] (n+1))).card ≤ X

lemma meet_equiv (f : ℕ → ℕ) :
    Equivalence (fun n z => ∃ i k : ℕ, f^[i] n = f^[k] z) := by
  refine ⟨fun _ => ⟨0,0,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨i,k,h⟩
    exact ⟨k,i,h.symm⟩
  · rintro x y z ⟨i,j,h⟩ ⟨u,v,e⟩
    refine ⟨u+i,j+v,?_⟩
    rw [iterate_add_apply,h,← iterate_add_apply,add_comm u j,iterate_add_apply,e,iterate_add_apply]

lemma capture (z : ℕ) (S : Finset ℕ) :
    ∃ k : ℕ, ∀ n ∈ S, (∃ i t : ℕ, collatzStep^[i] n = collatzStep^[t] z) →
      ∃ i : ℕ, collatzStep^[i] n = collatzStep^[k] z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨k,h⟩ := ih
    by_cases v : ∃ i t : ℕ, collatzStep^[i] x = collatzStep^[t] z
    · obtain ⟨i,t,e⟩ := v
      refine ⟨k+t,?_⟩
      intro n hn meet
      rcases mem_insert.mp hn with rfl|hs
      · exact ⟨k+i,by rw [iterate_add_apply,e,iterate_add_apply]⟩
      · obtain ⟨j,a⟩ := h n hs meet
        exact ⟨t+j,by rw [iterate_add_apply,a,add_comm k t,iterate_add_apply]⟩
    · refine ⟨k,?_⟩
      intro n hn meet
      rcases mem_insert.mp hn with rfl|hs
      · exact (v meet).elim
      · exact h n hs meet

lemma positive {n : ℕ} (p : 0 < n) (i : ℕ) : 0 < collatzStep^[i] n := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [iterate_succ_apply',collatzStep]
    simp only [Nat.even_iff]
    split <;> omega

lemma upper (b : ℕ → Prop) [DecidablePred b] (K : ℕ) :
    (∑ n ∈ Ico 1 (2^K), if b n then (1:ℚ)/n else 0) ≤
      ∑ k ∈ range K, (#((range (2^(k+1))).filter b):ℚ)/(2:ℚ)^k := by
  induction K with
  | zero => simp
  | succ k ih =>
    have inc : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← sum_Ico_consecutive _ (Nat.two_pow_pos k) inc,sum_range_succ]
    apply add_le_add ih
    rw [← sum_filter]
    calc
      _ ≤ ∑ _ ∈ (Ico (2^k) (2^(k+1))).filter b, (1:ℚ)/(2:ℚ)^k := by
        apply sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Nat.cast_le.mpr
        exact card_le_card (filter_subset_filter _ fun i hi => mem_range.mpr (mem_Ico.mp hi).2)

lemma harmonic (b : ℕ → Prop) [DecidablePred b] (d N : ℕ)
    (bound : ∀ X : ℕ, N ≤ X → 8*d * ((range X).filter b).card ≤ X)
    (K : ℕ) :
    4*(d:ℚ) * (∑ n ∈ Ico 1 (2^K), if b n then (1:ℚ)/n else 0) ≤ 8*d*N + K := by
  apply (mul_le_mul_of_nonneg_left (upper b K) (by positivity : 0 ≤ 4*(d:ℚ))).trans
  rw [mul_sum]
  have term (k : ℕ) : 4*(d:ℚ) * (#((range (2^(k+1))).filter b)/(2:ℚ)^k : ℚ) ≤
      (if k ∈ range N then (8:ℚ)*d else 0) + 1 := by
    have q := (card_filter_le (range (2^(k+1))) b).trans (card_range _).le
    split
    · have h : (#((range (2^(k+1))).filter b):ℚ) ≤ 2^(k+1) := by exact_mod_cast q
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      rw [pow_succ (2:ℚ)] at h
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) d),
        show 0 < (2:ℚ)^k by positivity]
    · rename_i h
      simp only [mem_range] at h
      have g := bound (2^(k+1)) (le_trans (by omega : N ≤ k+1) Nat.lt_two_pow_self.le)
      have v : (8:ℚ)*d * #((range (2^(k+1))).filter b) ≤ 2^(k+1) := by exact_mod_cast g
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      rw [pow_succ (2:ℚ)] at v
      linarith
  apply (sum_le_sum (s:=range K) (fun i _ => term i)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  have c := card_le_card (show ((range K).filter (fun k => k ∈ range N)) ⊆ range N from
    fun _ h => (mem_filter.mp h).2)
  rw [card_range] at c
  rw [mul_one,mul_comm _ (8*(d:ℚ))]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (by positivity)) _

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H2 := by
  intro h rate d L pd
  obtain ⟨z,N,small⟩ := h _ (meet_equiv collatzStep) (fun n => ⟨1,0,rfl⟩) rate (8*d)
  let K := 8*d*N+L+1
  let X := 2^K
  obtain ⟨k,hk⟩ := capture z (Ico 1 X)
  let a := max 1 (collatzStep^[k] z)
  have pa : 0 < a := by unfold a; omega
  have large : L ≤ X := le_trans (show L ≤ K by unfold K; omega) Nat.lt_two_pow_self.le
  refine ⟨X,a,large,pa,?_⟩
  let b := fun n => ¬∃ i t : ℕ, collatzStep^[i] n = collatzStep^[t] z
  have miss (n : ℕ) (hn : n ∈ Ico 1 X) (v : ¬∃ i : ℕ, collatzStep^[i] n = a) : b n := by
    intro ht
    obtain ⟨i,e⟩ := hk n hn ht
    have q := positive (mem_Ico.mp hn).1 i
    exact v ⟨i,by unfold a; rw [← e,max_eq_right q]⟩
  have low : 8*(d:ℚ)*N < K := by exact_mod_cast (show 8*d*N < K by unfold K; omega)
  have goal : (d:ℚ) * (∑ n ∈ Ico 1 X, if b n then (1:ℚ)/n else 0) <
      ∑ n ∈ Ico 1 X, (1:ℚ)/n := by
    have u := harmonic b d N small K
    have l := OMA.R_CollatzConjecture_collatz_conjecture_R4.harmonic_pow_two K
    unfold X
    linarith! only [u,l,low]
  apply lt_of_le_of_lt _ goal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,
      miss n (mem_filter.mp hn).1 (mem_filter.mp hn).2.2⟩) (fun _ _ _ => by positivity)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R3
