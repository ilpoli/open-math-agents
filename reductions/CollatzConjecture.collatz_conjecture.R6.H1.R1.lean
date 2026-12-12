import OMAReductions.R_CollatzConjecture_collatz_conjecture_R6

-- Reduction CollatzConjecture.collatz_conjecture.R6.H1.R1
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-!
# Logarithmic density from sparse samples of intervals

Balanced coalescence gives small variation at neighboring starts for every
invariant predicate. Dilation by 2 or 3 therefore preserves the proportions
up to a vanishing error. Two different products of powers of 2 and 3 with
ratio close to one transfer a positive prefix proportion to an arbitrary
proportional interval, even when only whole runs are counted. H1 isolates
this unconditional transfer. Its proof uses the balanced coalescence theorem
of Omar Javier Said Duran (https://doi.org/10.5281/zenodo.23003500).

H2 is the open part. At each dyadic scale it samples just one short interval.
A block is successful if any of its L+1 starts reaches 1. Only a vanishing
average of unsuccessful blocks over scales is required.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R6_H1_R1
open CollatzConjecture Finset Function
open scoped Classical

/-- Uniform transfer for every binary label invariant under the shortcut map. -/
def H1 : Prop :=
  ∀ B : ℕ, 0 < B → ∃ c : ℕ, 0 < c ∧ ∀ L d : ℕ, 0 < d → ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
    ∀ b : ℕ → Prop, ((∀ n, b (2*n) ↔ b n) ∧ (∀ n, b (2*n+1) ↔ b (3*n+2))) →
    d * ((range Y).filter b).card ≤ Y + d*c *
      ((Ico Y (Y+Y/B+1)).filter (fun n => ∀ j : ℕ, j ≤ L → b (n+j))).card

/-- At scale k choose a window with left endpoint Y k, measuring only
starts of whole unsuccessful blocks in the window. -/
def H2 : Prop :=
  ∃ (B L : ℕ) (Y : ℕ → ℕ), 0 < B ∧
    (∀ k, 2^(k+1) ≤ Y k ∧ Y k ≤ B*2^k) ∧
    ∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (d:ℚ) * ∑ k ∈ range K,
        ((((Ico (Y k) (Y k + Y k/B + 1)).filter
          (fun n => ∀ j : ℕ, j ≤ L → ¬ ∃ t : ℕ, collatzStep^[t] (n+j) = 1)).card : ℚ)
          / (2:ℚ)^k) < K

lemma forward (n : ℕ) :
    (∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1) := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | zero =>
      change n = 1 at h
      subst n
      exact ⟨2,by decide⟩
    | succ t => exact ⟨t,by rwa [iterate_succ_apply] at h⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1,by rw [iterate_succ_apply,h]⟩

lemma stable (b : ℕ → Prop) (e : b = fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = 1) :
    (∀ n, b (2*n) ↔ b n) ∧ (∀ n, b (2*n+1) ↔ b (3*n+2)) := by
  have inv (n : ℕ) : b n ↔ b (collatzStep n) := by rw [e]; exact not_congr (forward n)
  constructor
  · intro n
    have eq : collatzStep (2*n) = n := by simp [collatzStep]
    rw [inv (2*n),eq]
  · intro n
    have eq : collatzStep (collatzStep (2*n+1)) = 3*n+2 := by
      unfold collatzStep
      simp only [Nat.even_iff]
      split_ifs <;> omega
    rw [inv (2*n+1),inv (collatzStep (2*n+1)),eq]

lemma lower (k : ℕ) : (k:ℚ)/2 ≤ ∑ n ∈ Ico (1:ℕ) (2^k), (1:ℚ)/n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have inc : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← sum_Ico_consecutive _ (Nat.two_pow_pos k) inc]
    have h : (1:ℚ)/2 ≤ ∑ n ∈ Ico ((2:ℕ)^k) (2^(k+1)), (1:ℚ)/n := by
      calc
        _ = ∑ _ ∈ Ico ((2:ℕ)^k) (2^(k+1)), (1:ℚ)/(2:ℚ)^(k+1) := by
          rw [sum_const,Nat.card_Ico,pow_succ,pow_succ,nsmul_eq_mul,
            show 2^k*2-2^k=(2:ℕ)^k by omega]
          push_cast
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro n hn
          have a := (mem_Ico.mp hn).1
          have p := Nat.two_pow_pos k
          exact one_div_le_one_div_of_le (by exact_mod_cast p.trans_le a)
            (by exact_mod_cast (mem_Ico.mp hn).2.le)
    rw [Nat.cast_succ,add_div]
    exact add_le_add ih h

lemma upper (b : ℕ → Prop) (K : ℕ) :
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

lemma sum_bound (b : ℕ → Prop) (B c d N K : ℕ) (pc : 0 < c) (pd : 0 < d) (pB : 0 < B)
    (w : ℕ → ℕ)
    (h : ∀ k : ℕ, N ≤ k → 16*d*B * #((range (2^(k+1))).filter b)
      ≤ B*2^k + 16*d*B*c * w k)
    (s : ((16*d*c:ℕ):ℚ) * (∑ k ∈ range K, (w k:ℚ)/(2:ℚ)^k) < K) :
    16*(d:ℚ) * (∑ k ∈ range K, (#((range (2^(k+1))).filter b):ℚ)/(2:ℚ)^k) <
      2*K + 32*(d:ℚ)*N := by
  have one (k : ℕ) : 16*(d:ℚ) * ((#((range (2^(k+1))).filter b):ℚ)/(2:ℚ)^k) ≤
      1 + 16*d*c*((w k:ℚ)/(2:ℚ)^k) + if k < N then (32:ℚ)*d else 0 := by
    split
    · have le : (#((range (2^(k+1))).filter b):ℚ) ≤ (2:ℚ)^(k+1) := by
        exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
      have r : (#((range (2^(k+1))).filter b):ℚ)/(2:ℚ)^k ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        rwa [pow_succ' (2:ℚ)] at le
      have u : 0 ≤ 16*(d:ℚ)*c*((w k:ℚ)/(2:ℚ)^k) := by positivity
      linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℚ) d),u]
    · rename_i hn
      have t := Nat.cast_le (α:=ℚ) |>.mpr (h k (le_of_not_gt hn))
      push_cast at t
      rw [add_zero]
      field_simp
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < B by positivity)
      linarith only [t]
  have z := sum_le_sum (s:=range K) (fun k _ => one k)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at z
  have card : (#((range K).filter (fun k => k < N)):ℚ) ≤ N := by
    apply Nat.cast_le.mpr
    exact (card_le_card (t:=range N) fun i hi => mem_range.mpr (mem_filter.mp hi).2).trans_eq
      (card_range N)
  push_cast at s
  linarith only [z,s,mul_le_mul_of_nonneg_left card (Nat.cast_nonneg (α:=ℚ) d)]

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R6.H1 := by
  intro transfer cover d pd
  obtain ⟨B,L,Y,pB,loc,avg⟩ := cover
  obtain ⟨c,pc,rule⟩ := transfer B pB
  obtain ⟨N,hN⟩ := rule L (16*d*B) (by positivity)
  obtain ⟨M,hM⟩ := avg (16*d*c) (by positivity)
  obtain ⟨b,hb⟩ : ∃ b : ℕ → Prop, b = fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = 1 := ⟨_,rfl⟩
  let w := fun k => #((Ico (Y k) (Y k + Y k/B + 1)).filter (fun n => ∀ j : ℕ, j ≤ L → b (n+j)))
  have cmp (k : ℕ) (hk : N ≤ k) :
      16*d*B * #((range (2^(k+1))).filter b) ≤ B*2^k + 16*d*B*c * w k := by
    obtain ⟨lo,hi⟩ := loc k
    have ge : N ≤ Y k := hk.trans (le_trans (Nat.le_succ k)
      (le_trans Nat.lt_two_pow_self.le lo))
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter b (range_mono lo)))).trans
      ((hN _ ge b (stable b hb)).trans (Nat.add_le_add_right hi _))
  refine ⟨2^(M+32*d*N+1),?_⟩
  intro X hx
  let k := Nat.log 2 X
  have pos : 0 < X := lt_of_lt_of_le (by positivity) hx
  have big : M+32*d*N+1 ≤ k := Nat.le_log_of_pow_le (by decide) hx
  have lim := sum_bound b B c d N (k+1) pc pd pB w cmp (by
    simpa only [w,hb] using hM (k+1) (by omega))
  have p := Nat.pow_log_le_self 2 pos.ne'
  have q : X ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le
  have low : (k:ℚ)/2 ≤ ∑ n ∈ Ico 1 X, (1:ℚ)/n :=
    (lower k).trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl p)
      (by intros; positivity))
  apply lt_of_lt_of_le _ low
  have sub : (Ico 1 X).filter (fun n => ∀ t : ℕ, 16 < collatzStep^[t] n) ⊆
      (Ico 1 (2^(k+1))).filter b := by
    intro n hn
    obtain ⟨i,h⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨Ico_subset_Ico le_rfl q i,?_⟩
    rw [hb]
    rintro ⟨t,ht⟩
    specialize h t
    omega
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (f:=fun n : ℕ => (1:ℚ)/n) sub (by intros; positivity)) (Nat.cast_nonneg _))
  rw [sum_filter]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (upper b (k+1)) (Nat.cast_nonneg _))
  have room : (32:ℚ)*d*N+1 ≤ k := by exact_mod_cast (show 32*d*N+1 ≤ k by omega)
  push_cast at lim
  linarith only [lim,room,show 1 ≤ (k:ℚ) by exact_mod_cast (show 1 ≤ k by omega)]

end OMA.R_CollatzConjecture_collatz_conjecture_R6_H1_R1
