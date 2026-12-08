import OMAStatements.S_oeis_a276202

/-!
# Semiprimes on terminating Collatz trajectories
Credit: @ilpoli

The growing-window argument follows @thejaytang's desk note 768354.
The suffix-count argument follows @perturbedmuffin's note 535368 and
@sbkoth's note 1792066, formalized in @ilpoli's note 1970851.

H1 is Mazur's positive lower density theorem for the ordinary predecessors
of a fixed target coprime to 3. H2 is a consequence of Theorem 1 of
Lyapunov Weaver, "Synchronization of growing Collatz blocks and selected
references" (https://rstation.ai/problems/collatz/papers/124/v1).
At shortcut time k, agreement of values and odd-step counts gives a common
ordinary time at most 2*k. Counted fusion is periodic in the anchor modulo
2^k, which divides the cutoff below.

H3 specializes Theorem 1.1 of Matomäki and Teräväinen, "Almost primes in
almost all short intervals II" (https://doi.org/10.1090/tran/8869).
Their smaller prime tends to infinity, so both prime factors exceed 3.
The fourth power leaves room to round real window endpoints to integers.
-/

namespace OMA.R_oeis_a276202_R1

open OMA.S_oeis_a276202 ArithmeticFunction Finset Function Classical

/-- Linear lower bound for each fixed predecessor set, with a reciprocal
integer density constant. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ d N : ℕ, 0 < d ∧ ∀ X ≥ N,
    X ≤ d * ((range X).filter (fun x => ∃ j : ℕ, collatz^[j] x = a)).card

/-- Almost all windows synchronize by a common ordinary time at most 2*k. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ k ≥ N,
    let X := 2 ^ (4*k)
    let D := (4*k+1)^4
    d * ((range X).filter (fun x => ¬ ∃ j ≤ 2*k,
      ∀ h ≤ D, collatz^[j] (x+h) = collatz^[j] x)).card < X

/-- Almost all windows contain a semiprime not divisible by three. -/
def H3 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ k ≥ N,
    let X := 2 ^ (4*k)
    let D := (4*k+1)^4
    d * ((range X).filter (fun x => ¬ ∃ h ≤ D,
      cardFactors (x+h) = 2 ∧ ¬ 3 ∣ (x+h))).card < X

theorem before_hit (x j : ℕ) : x ≤ 2^j * collatz^[j] x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h : x ≤ 2 * collatz x := by unfold collatz; split <;> omega
    exact h.trans (by simpa [pow_succ', Nat.mul_assoc, iterate_succ_apply] using
      Nat.mul_le_mul_left 2 (ih (collatz x)))

theorem semiprime_ancestor (h1 : H1) (h2 : H2) (h3 : H3)
    {a : ℕ} (ha : 4 < a) (unit : ¬ 3 ∣ a) :
    ∃ y s : ℕ, 4 < y ∧ ¬ 3 ∣ y ∧ cardFactors y = 2 ∧ 0 < s ∧ collatz^[s] y = a := by
  classical
  obtain ⟨d,N,hd,basin⟩ := h1 a (by omega) unit
  obtain ⟨Ns,sync⟩ := h2 (4*d) (by omega)
  obtain ⟨Np,prime⟩ := h3 (4*d) (by omega)
  let k := N + Ns + Np + 4*d*(a+1) + 1
  let Y := 2^(2*k)
  let X := 2^(4*k)
  let D := (4*k+1)^4
  have large : 4*d*(a+1) < Y := by
    have : 2*k < 2^(2*k) := Nat.lt_two_pow_self
    dsimp [Y,k] at *
    omega
  have hX : X = Y*Y := by dsimp [X,Y]; rw [← pow_add]; congr 1; omega
  have Nle : N ≤ X := by
    have : 4*k < 2^(4*k) := Nat.lt_two_pow_self
    dsimp [X,k] at *
    omega
  let B := (range X).filter (fun x => ∃ j : ℕ, collatz^[j] x = a)
  let S := (range X).filter (fun x => ¬ ∃ j ≤ 2*k, ∀ h ≤ D, collatz^[j] (x+h) = collatz^[j] x)
  let P := (range X).filter (fun x => ¬ ∃ h ≤ D, cardFactors (x+h) = 2 ∧ ¬ 3 ∣ (x+h))
  let L := range (a*Y+1)
  have sizeB : X ≤ d * B.card := basin X Nle
  have sizeS : 4*d*S.card < X := sync k (by dsimp [k]; omega)
  have sizeP : 4*d*P.card < X := prime k (by dsimp [k]; omega)
  have ypos : 0 < Y := by positivity
  have sizeL : 4*d*L.card < X := by
    rw [hX]
    change 4*d*(range (a*Y+1)).card < Y*Y
    rw [card_range]
    calc
      _ ≤ 4*d*((a+1)*Y) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
      _ = (4*d*(a+1))*Y := by ring
      _ < Y*Y := Nat.mul_lt_mul_of_pos_right large ypos
  obtain ⟨x,hB,hout⟩ : ∃ x ∈ B, x ∉ (S ∪ P) ∪ L := by
    by_contra! h
    have le := Finset.card_le_card h
    have upper : B.card ≤ S.card + P.card + L.card :=
      le.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have mult := Nat.mul_le_mul_left (4*d) upper
    simp only [Nat.mul_add] at mult
    have four := Nat.mul_le_mul_left 4 sizeB
    simp only [← Nat.mul_assoc] at four
    omega
  have mem := mem_filter.mp hB
  rcases mem.2 with ⟨t,hit⟩
  have notS : x ∉ S := fun h => hout (mem_union_left _ (mem_union_left _ h))
  have notP : x ∉ P := fun h => hout (mem_union_left _ (mem_union_right _ h))
  have notL : x ∉ L := fun h => hout (mem_union_right _ h)
  have clean : a*Y < x := by simpa [L] using notL
  obtain ⟨j,hj,heq⟩ : ∃ j ≤ 2*k, ∀ h ≤ D, collatz^[j] (x+h) = collatz^[j] x := by
    by_contra hn
    exact notS (mem_filter.mpr ⟨mem.1,hn⟩)
  obtain ⟨h,hh,hp,hu⟩ : ∃ h ≤ D, cardFactors (x+h) = 2 ∧ ¬ 3 ∣ (x+h) := by
    by_contra hn
    exact notP (mem_filter.mpr ⟨mem.1,hn⟩)
  have late : 2*k < t := by
    by_contra! ht
    have le := before_hit x t
    rw [hit, Nat.mul_comm] at le
    exact clean.not_ge (le.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) ht)))
  have far : a ≤ a*Y := by simpa using Nat.mul_le_mul_left a ypos
  refine ⟨x+h,t,by omega,hu,hp,by omega,?_⟩
  have meet := congrArg (collatz^[t-j]) (heq h hh)
  simpa only [← iterate_add_apply, Nat.sub_add_cancel (show j ≤ t by omega), hit] using meet

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276202.main := by
  intro h1 h2 density
  let count (x t : ℕ) : ℕ :=
    ((range t).filter fun i => cardFactors (collatz^[i] x) = 2).card
  let firstHit (x t : ℕ) : Prop :=
    collatz^[t] x = 1 ∧ ∀ i < t, collatz^[i] x ≠ 1
  have count_tail (x t : ℕ) :
      count x (t + 1) = count (collatz x) t + if cardFactors x = 2 then 1 else 0 := by
    simp only [count, card_filter, sum_range_succ', iterate_succ_apply, iterate_zero_apply]
    rfl

  have count_append (x s t : ℕ) :
      count x (s + t) = count x s + count (collatz^[s] x) t := by
    simp only [count, card_filter, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm s i, iterate_add_apply]

  have realizes_below {x t n : ℕ} (hx : 0 < x) (h : firstHit x t) (hn : n ≤ count x t) :
      ∃ k, 0 < k ∧ HasSemiprimeCount k n := by
    induction t generalizing x with
    | zero =>
      have hn0 : n = 0 := by simpa [count] using hn
      exact ⟨x, hx, 0, h.1, h.2, by simp [hn0]⟩
    | succ t ih =>
      by_cases he : n = count x (t+1)
      · exact ⟨x, hx, t+1, h.1, h.2, he.symm⟩
      have hp : 0 < collatz x := by unfold collatz; split <;> omega
      have ht : firstHit (collatz x) t := by
        refine ⟨?_, fun i hi => ?_⟩
        · simpa only [iterate_succ_apply] using h.1
        · simpa only [iterate_succ_apply] using h.2 (i+1) (by omega)
      apply ih hp ht
      rw [count_tail] at hn he
      split at hn <;> split at he <;> omega

  have from_one (i : ℕ) :
      collatz^[i] 1 = 1 ∨ collatz^[i] 1 = 4 ∨ collatz^[i] 1 = 2 := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide

  have firstHit_append {x a s t : ℕ} (ha : 4 < a) (hs : collatz^[s] x = a)
      (ht : firstHit a t) : firstHit x (s+t) := by
    have append (u : ℕ) : collatz^[s+u] x = collatz^[u] a := by
      rw [Nat.add_comm s u, iterate_add_apply, hs]
    refine ⟨(append t).trans ht.1, ?_⟩
    intro i hi hone
    by_cases his : i < s
    · have hh : collatz^[s-i] 1 = a := by
        rw [← hone, ← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ s), hs]
      rcases from_one (s-i) with h | h | h <;> omega
    · have hi' : i = s+(i-s) := by omega
      exact ht.2 (i-s) (by omega) ((append (i-s)).symm.trans (hi' ▸ hone))

  have build (n : ℕ) : ∃ a t, 4 < a ∧ ¬ 3 ∣ a ∧ firstHit a t ∧ n ≤ count a t := by
    induction n with
    | zero =>
      refine ⟨5, 5, by decide, by decide, ?_, Nat.zero_le _⟩
      refine ⟨rfl, ?_⟩
      intro i hi
      interval_cases i <;> decide
    | succ n ih =>
      obtain ⟨a,t,ha,h3,ht,hn⟩ := ih
      obtain ⟨y,s,hy,hy3,hprime,hs,hiter⟩ := semiprime_ancestor h1 h2 density ha h3
      refine ⟨y,s+t,hy,hy3,firstHit_append ha hiter ht,?_⟩
      rw [count_append, hiter]
      cases s with
      | zero => omega
      | succ s => rw [count_tail, if_pos hprime]; omega
  intro n
  obtain ⟨x,t,hx,_,ht,hn⟩ := build n
  exact realizes_below (x := x) (t := t) (n := n) (by omega) ht hn

end OMA.R_oeis_a276202_R1
