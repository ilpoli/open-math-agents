import ShellTypes
import PostTypes

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1
def H2 : Prop :=
  ∃ c k₀ : ℕ, 0 < c ∧ ∀ k : ℕ, k₀ ≤ k →
    2 ^ k ≤ c * ({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧ Odd n ∧
      ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1

namespace FiniteDistortion.ShellCount
open CollatzConjecture Finset Function

/- The Syracuse fold lemmas are from the accepted proofs by @Twalways of R3.H2.R1.H3.R4.H1 and R3.H2.R1.H3.R4.H2.R1.H1. -/
private def syrStep (acc : ℕ × Bool) (e : ℕ) : ℕ × Bool :=
  if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
  then ((3 * acc.1 + 1) / 2 ^ e, true)
  else (0, false)

private lemma syrStep_foldl_false (l : List ℕ) (a : ℕ) :
    (l.foldl syrStep (a, false)).2 = false := by
  induction l generalizing a with
  | nil => rfl
  | cons e es ih =>
    simp [syrStep]
    exact ih 0

private lemma collatz_even_pow : ∀ e x : ℕ, collatzStep^[e] (2 ^ e * x) = x
  | 0, x => by simp
  | e + 1, x => by
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (e + 1) * x) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have hstep : collatzStep (2 ^ (e + 1) * x) = 2 ^ e * x := by
      simp only [collatzStep, if_pos he]
      rw [pow_succ', mul_assoc]
      omega
    rw [hstep]
    exact collatz_even_pow e x

private lemma syrFold_spec (l : List ℕ) :
    ∀ m b : ℕ, l.foldl syrStep (m, true) = (b, true) →
      (∃ t : ℕ, collatzStep^[t] m = b) ∧ 3 ^ l.length * m ≤ 2 ^ l.sum * b := by
  induction l with
  | nil =>
    intro m b h
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨⟨0, rfl⟩, by simp⟩
  | cons e es ih =>
    intro m b h
    simp only [List.foldl_cons] at h
    by_cases hcond : m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1)
    · have hstep : syrStep (m, true) e = ((3 * m + 1) / 2 ^ e, true) := by
        simp [syrStep, hcond]
      rw [hstep] at h
      obtain ⟨⟨t2, ht2⟩, haff⟩ := ih ((3 * m + 1) / 2 ^ e) b h
      have hdiv_eq : 2 ^ e * ((3 * m + 1) / 2 ^ e) = 3 * m + 1 :=
        Nat.mul_div_cancel' hcond.2.2
      have hreach1 : collatzStep^[e + 1] m = (3 * m + 1) / 2 ^ e := by
        rw [Function.iterate_succ_apply]
        have ho : ¬ Even m := by rw [Nat.even_iff]; omega
        have hs1 : collatzStep m = 3 * m + 1 := by simp [collatzStep, ho]
        conv_lhs => rw [hs1, ← hdiv_eq]
        exact collatz_even_pow e _
      refine ⟨⟨t2 + (e + 1), by rw [Function.iterate_add_apply, hreach1, ht2]⟩, ?_⟩
      simp only [List.length_cons, List.sum_cons]
      calc 3 ^ (es.length + 1) * m
          = 3 ^ es.length * (3 * m) := by rw [pow_succ']; ring
        _ ≤ 3 ^ es.length * (2 ^ e * ((3 * m + 1) / 2 ^ e)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ e * (3 ^ es.length * ((3 * m + 1) / 2 ^ e)) := by ring
        _ ≤ 2 ^ e * (2 ^ es.sum * b) := Nat.mul_le_mul_left _ haff
        _ = 2 ^ (e + es.sum) * b := by rw [pow_add]; ring
    · have hstep : syrStep (m, true) e = (0, false) := by
        simp [syrStep, hcond]
      rw [hstep] at h
      have hf := syrStep_foldl_false es 0
      rw [h] at hf
      simp at hf

private lemma syrStep_foldl_cons_spec {e : ℕ} {es : List ℕ} {m b : ℕ}
    (h : (e :: es).foldl syrStep (m, true) = (b, true)) :
    m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1) ∧
      es.foldl syrStep ((3 * m + 1) / 2 ^ e, true) = (b, true) := by
  simp only [List.foldl_cons] at h
  by_cases hc : m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1)
  · have hs : syrStep (m, true) e = ((3 * m + 1) / 2 ^ e, true) := by simp [syrStep, hc]
    rw [hs] at h
    exact ⟨hc.1, hc.2.1, hc.2.2, h⟩
  · have hs : syrStep (m, true) e = (0, false) := by simp [syrStep, hc]
    rw [hs] at h
    have hf := syrStep_foldl_false es 0
    rw [h] at hf
    simp at hf

private lemma syrStep_foldl_odd_start (l : List ℕ) {m b : ℕ} (hb : b % 2 = 1)
    (h : l.foldl syrStep (m, true) = (b, true)) : m % 2 = 1 := by
  cases l with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h
    omega
  | cons e es =>
    exact (syrStep_foldl_cons_spec h).1

theorem shell_count (weight : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H2) {b : ℕ} (hb : b % 6 = 5) :
    ∃ c K : ℕ, 0 < c ∧ ∀ k ≥ K, ∃ S : Finset ℕ,
      (∀ m ∈ S, 2^k ≤ m ∧ m < 2^(k+1) ∧ Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = b) ∧
      2^k ≤ c*S.card := by
  obtain ⟨c,K,hc,_,proof⟩ := weight b hb
  refine ⟨c*b,K,by exact Nat.mul_pos hc (by omega),?_⟩
  intro k hk
  obtain ⟨S,w,hw,hmass⟩ := proof (k+1) (by omega)
  simp only [Nat.add_sub_cancel] at hw
  refine ⟨S,?_,?_⟩
  · intro m hm
    obtain ⟨hlo,hhi,hword⟩ := hw m hm
    have ho := syrStep_foldl_odd_start (w m) (by omega : b%2=1) hword
    exact ⟨hlo,hhi,Nat.odd_iff.mpr ho,(syrFold_spec (w m) m b hword).1⟩
  · let f := fun m => ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)
    have term (m) (hm : m∈S) : (2^k : ℚ)*f m ≤ b := by
      obtain ⟨hlo,_,hword⟩ := hw m hm
      have hh := (Nat.mul_le_mul_left (3^(w m).length) hlo).trans (syrFold_spec (w m) m b hword).2
      dsimp [f]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      rw [mul_comm ((2:ℚ)^k), mul_comm (b:ℚ)]
      exact_mod_cast hh
    have upper : (2^k : ℚ) * ∑ m ∈ S, f m ≤ S.card*b := by
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum term
    change (1:ℚ) ≤ c*(∑ m ∈ S, f m) at hmass
    have h := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (2:ℚ)^k)
    have q := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℚ) c)
    have result : (2:ℚ)^k ≤ (c:ℚ)*b*S.card := by nlinarith only [h,q]
    exact_mod_cast result

theorem odd_shell_one (weight : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H2) : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1.H2 := by
  classical
  obtain ⟨c,K,hc,h⟩ := shell_count weight (b:=5) (by decide)
  refine ⟨c,K,hc,?_⟩
  intro k hk
  obtain ⟨S,hS,card⟩ := h k hk
  apply card.trans (Nat.mul_le_mul_left c ?_)
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard
  · intro m hm
    obtain ⟨lo,hi,ho,t,hit⟩ := hS m hm
    refine ⟨lo,hi,ho,5+t,?_⟩
    rw [iterate_add_apply,hit]
    decide +kernel
  · exact (Set.finite_lt_nat (2^(k+1))).subset (fun _ hn => hn.2.1)

#print axioms shell_count
#print axioms odd_shell_one
end FiniteDistortion.ShellCount
