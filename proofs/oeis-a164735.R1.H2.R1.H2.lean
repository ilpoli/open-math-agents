import OMAReductions.R_oeis_a164735_R1_H2_R1

/-!
The three exceptional Kaprekar histogram families form exact three-cycles.
The proof verifies their complete parameterized digit words, using the
canonical reduction's checked column-subtraction theorem. Parameters may be
zero; every word still has exactly 8+2*(a+b+c) digits and a nonzero last digit.

Sources: OEIS A164735; Kauers and Koutschan, JIS 26 (2023), section 6.8.
-/

namespace MathFleetW11.KaprekarThree

open OMA.S_oeis_a164735

private def bag (h : Fin 10 → ℕ) : Multiset ℕ :=
  ∑ i : Fin 10, Multiset.replicate (h i) i.val

private def output (h : Fin 10 → ℕ) : ℕ :=
  let ds := (bag h).sort (· ≤ ·)
  Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse

private def step (h : Fin 10 → ℕ) (i : Fin 10) : ℕ :=
  (Nat.digits 10 (output h)).count i.val

private def histA (a b c : ℕ) : Fin 10 → ℕ :=
  ![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0]

private def histB (a b c : ℕ) : Fin 10 → ℕ :=
  ![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0]

private def histC (a b c : ℕ) : Fin 10 → ℕ :=
  ![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]

private def ascending (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.map Prod.fst ++ ps.reverse.map Prod.snd

private def negative : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p::ps => (10-(p.2-p.1)) :: ps.map (fun q => 9-(q.2-q.1))

private def positive : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p::ps => (p.2-p.1-1) :: ps.map (fun q => q.2-q.1)

private def word (ps : List (ℕ × ℕ)) : List ℕ :=
  negative ps ++ positive ps.reverse

private def pairsA (a b c : ℕ) : List (ℕ × ℕ) :=
  [(0,8)] ++ List.replicate a (1,8) ++ List.replicate (b+1) (3,6) ++
    [(4,6)] ++ List.replicate (c+1) (4,5)

private def pairsB (a b c : ℕ) : List (ℕ × ℕ) :=
  [(0,8)] ++ List.replicate c (1,8) ++ [(2,8)] ++
    List.replicate (a+1) (2,7) ++ List.replicate (b+1) (3,6)

private def pairsC (a b c : ℕ) : List (ℕ × ℕ) :=
  [(2,8)] ++ List.replicate c (2,7) ++ [(2,6)] ++
    List.replicate (b+1) (3,6) ++ List.replicate (a+1) (4,5)

private def wordA (a b c : ℕ) : List ℕ :=
  [2] ++ List.replicate a 2 ++ List.replicate (b+1) 6 ++ [7] ++
    List.replicate (c+1) 8 ++ [0] ++ List.replicate c 1 ++ [2] ++
    List.replicate (b+1) 3 ++ List.replicate a 7 ++ [8]

private def wordB (a b c : ℕ) : List ℕ :=
  [2] ++ List.replicate c 2 ++ [3] ++ List.replicate (a+1) 4 ++
    List.replicate (b+1) 6 ++ [2] ++ List.replicate b 3 ++
    List.replicate (a+1) 5 ++ [6] ++ List.replicate c 7 ++ [8]

private def wordC (a b c : ℕ) : List ℕ :=
  [4] ++ List.replicate c 4 ++ [5] ++ List.replicate (b+1) 6 ++
    List.replicate (a+1) 8 ++ [0] ++ List.replicate a 1 ++
    List.replicate (b+1) 3 ++ [4] ++ List.replicate c 5 ++ [6]

private theorem bag_eq_of_counts (h : Fin 10 → ℕ) (l : List ℕ)
    (hb : ∀ d ∈ l, d < 10) (hc : ∀ i : Fin 10, l.count i.val = h i) :
    bag h = (l : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro d
  simp only [bag, Multiset.count_sum', Multiset.count_replicate, Multiset.coe_count]
  by_cases hd : d < 10
  · let j : Fin 10 := ⟨d,hd⟩
    change (∑ i : Fin 10, if i.val = j.val then h i else 0) = l.count j.val
    simp only [Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (hc j).symm
  · have he (i : Fin 10) : i.val ≠ d := fun e => hd (e ▸ i.isLt)
    have hn : d ∉ l := fun hm => hd (hb d hm)
    simp [he, List.count_eq_zero_of_not_mem hn]

private theorem ascending_bounds (ps : List (ℕ × ℕ))
    (hl : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 10) :
    ∀ d ∈ ascending ps, d < 10 := by
  intro d hd
  simp only [ascending, List.mem_append, List.mem_map, List.mem_reverse] at hd
  rcases hd with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact (hl p hp).1.trans (hl p hp).2
  · exact (hl p hp).2

private theorem sorted_bag (h : Fin 10 → ℕ) (ps : List (ℕ × ℕ))
    (hl : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 10)
    (hs : (ascending ps).Pairwise (· ≤ ·))
    (hc : ∀ i : Fin 10, (ascending ps).count i.val = h i) :
    (bag h).sort (· ≤ ·) = ascending ps := by
  rw [bag_eq_of_counts h (ascending ps) (ascending_bounds ps hl) hc]
  rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort]
  exact hs.insertionSort_eq

private theorem digits_from_pairs (h : Fin 10 → ℕ) (ps : List (ℕ × ℕ))
    (hl : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 10) (hn : ps ≠ [])
    (hs : (ascending ps).Pairwise (· ≤ ·))
    (hc : ∀ i : Fin 10, (ascending ps).count i.val = h i)
    (he : ∀ hne : word ps ≠ [], (word ps).getLast hne ≠ 0) :
    Nat.digits 10 (output h) = word ps := by
  have hv : Nat.ofDigits 10 (word ps) =
      Nat.ofDigits 10 (ascending ps) - Nat.ofDigits 10 (ascending ps).reverse :=
    KaprekarHistogram.value_column_word ps 0 0 hl hn (by decide)
  have hd : (word ps).length = (ascending ps).length ∧ ∀ d ∈ word ps, d < 10 :=
    KaprekarHistogram.outWord_digits ps 0 0 hl hn (by decide)
  have ho : output h = Nat.ofDigits 10 (word ps) := by
    unfold output
    rw [sorted_bag h ps hl hs hc]
    exact hv.symm
  rw [ho]
  exact Nat.digits_ofDigits _ (by decide) _ hd.2 he

private theorem replicate_tail {α : Type*} (n : ℕ) (x : α) (l : List α) :
    List.replicate n x ++ x :: l = x :: (List.replicate n x ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons x) ih

private theorem word_pairsA (a b c : ℕ) : word (pairsA a b c) = wordA a b c := by
  simp [word, negative, positive, pairsA, wordA, List.replicate_succ,
    List.map_append, List.reverse_append, List.append_assoc, replicate_tail]

private theorem word_pairsB (a b c : ℕ) : word (pairsB a b c) = wordB a b c := by
  simp [word, negative, positive, pairsB, wordB, List.replicate_succ,
    List.map_append, List.reverse_append, List.append_assoc, replicate_tail]

private theorem word_pairsC (a b c : ℕ) : word (pairsC a b c) = wordC a b c := by
  simp [word, negative, positive, pairsC, wordC, List.replicate_succ,
    List.map_append, List.reverse_append, List.append_assoc, replicate_tail]

set_option maxHeartbeats 1000000 in
private theorem digitsA (a b c : ℕ) :
    Nat.digits 10 (output (histA a b c)) = wordA a b c := by
  rw [← word_pairsA]
  apply digits_from_pairs
  · intro p hp
    simp only [pairsA, List.mem_append, List.mem_singleton, List.mem_replicate, or_assoc] at hp
    rcases hp with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> decide
  · simp [pairsA]
  · norm_num [ascending, pairsA, List.map_append, List.reverse_append,
      List.map_replicate, List.pairwise_append, List.pairwise_cons,
      List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate]
    repeat' apply And.intro
    all_goals (intros; omega)
  · intro i
    fin_cases i <;> simp [ascending, pairsA, histA, List.map_append,
      List.reverse_append, List.count_append, List.count_replicate] <;> omega
  · intro hne
    simp [word_pairsA, wordA, List.append_assoc]

set_option maxHeartbeats 1000000 in
private theorem digitsB (a b c : ℕ) :
    Nat.digits 10 (output (histB a b c)) = wordB a b c := by
  rw [← word_pairsB]
  apply digits_from_pairs
  · intro p hp
    simp only [pairsB, List.mem_append, List.mem_singleton, List.mem_replicate, or_assoc] at hp
    rcases hp with rfl | ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  · simp [pairsB]
  · norm_num [ascending, pairsB, List.map_append, List.reverse_append,
      List.map_replicate, List.pairwise_append, List.pairwise_cons,
      List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate]
    repeat' apply And.intro
    all_goals (intros; omega)
  · intro i
    fin_cases i <;> simp [ascending, pairsB, histB, List.map_append,
      List.reverse_append, List.count_append, List.count_replicate] <;> omega
  · intro hne
    simp [word_pairsB, wordB, List.append_assoc]

set_option maxHeartbeats 1000000 in
private theorem digitsC (a b c : ℕ) :
    Nat.digits 10 (output (histC a b c)) = wordC a b c := by
  rw [← word_pairsC]
  apply digits_from_pairs
  · intro p hp
    simp only [pairsC, List.mem_append, List.mem_singleton, List.mem_replicate, or_assoc] at hp
    rcases hp with rfl | ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  · simp [pairsC]
  · norm_num [ascending, pairsC, List.map_append, List.reverse_append,
      List.map_replicate, List.pairwise_append, List.pairwise_cons,
      List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate]
    repeat' apply And.intro
    all_goals (intros; omega)
  · intro i
    fin_cases i <;> simp [ascending, pairsC, histC, List.map_append,
      List.reverse_append, List.count_append, List.count_replicate] <;> omega
  · intro hne
    simp [word_pairsC, wordC, List.append_assoc]

private theorem stepA (a b c : ℕ) : step (histA a b c) = histB a b c := by
  funext i
  unfold step
  rw [digitsA]
  fin_cases i <;> simp [wordA, histB, List.count_append, List.count_replicate] <;> omega

private theorem stepB (a b c : ℕ) : step (histB a b c) = histC a b c := by
  funext i
  unfold step
  rw [digitsB]
  fin_cases i <;> simp [wordB, histC, List.count_append, List.count_replicate] <;> omega

private theorem stepC (a b c : ℕ) : step (histC a b c) = histA a b c := by
  funext i
  unfold step
  rw [digitsC]
  fin_cases i <;> simp [wordC, histA, List.count_append, List.count_replicate] <;> omega

private theorem width_of_word {x : ℕ} {l : List ℕ}
    (hd : Nat.digits 10 x = l) (hn : l ≠ []) : numDigits x = l.length := by
  have hx : x ≠ 0 := by
    intro hz
    subst x
    simp only [Nat.digits_zero] at hd
    exact hn hd.symm
  simp [numDigits, hx, hd]

private theorem widthA (a b c : ℕ) :
    numDigits (output (histA a b c)) = 8+2*(a+b+c) := by
  rw [width_of_word (digitsA a b c) (by simp [wordA])]
  simp [wordA]
  omega

private theorem widthB (a b c : ℕ) :
    numDigits (output (histB a b c)) = 8+2*(a+b+c) := by
  rw [width_of_word (digitsB a b c) (by simp [wordB])]
  simp [wordB]
  omega

private theorem widthC (a b c : ℕ) :
    numDigits (output (histC a b c)) = 8+2*(a+b+c) := by
  rw [width_of_word (digitsC a b c) (by simp [wordC])]
  simp [wordC]
  omega

theorem proved : OMA.R_oeis_a164735_R1_H2_R1.H2 := by
  intro a b c
  change ∀ h : Fin 10 → ℕ,
    (h = histA a b c ∨ h = histB a b c ∨ h = histC a b c) →
      step (step (step h)) = h ∧ step h ≠ h ∧
        numDigits (output (step (step h))) = 8+2*(a+b+c) ∧
        numDigits (output h) = 8+2*(a+b+c) ∧
        numDigits (output (step h)) = 8+2*(a+b+c)
  intro h hh
  rcases hh with rfl | rfl | rfl
  · simp only [stepA, stepB, stepC]
    refine ⟨True.intro, ?_, widthC a b c, widthA a b c, widthB a b c⟩
    intro he
    have h4 := congrFun he 4
    simp [histA, histB] at h4
  · simp only [stepA, stepB, stepC]
    refine ⟨True.intro, ?_, widthA a b c, widthB a b c, widthC a b c⟩
    intro he
    have h0 := congrFun he 0
    simp [histB, histC] at h0
  · simp only [stepA, stepB, stepC]
    refine ⟨True.intro, ?_, widthB a b c, widthC a b c, widthA a b c⟩
    intro he
    have h0 := congrFun he 0
    simp [histC, histA] at h0

end MathFleetW11.KaprekarThree

theorem OMA.solution : OMA.R_oeis_a164735_R1_H2_R1.H2 :=
  MathFleetW11.KaprekarThree.proved
