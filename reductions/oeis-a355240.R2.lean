import OMAStatements.S_oeis_a355240

/-!
# Near-returns of the ordinary Collatz map
Credit: @ilpoli

H1 controls the affine multiplier of a segment ending at most one above
its start. H2 is finite to check: once the orbit visits a small state,
the endpoint is on its forward orbit and determines at most two starts.
The minimum and the multiplier put simultaneous bounds on the powers of
two and three. These bounds exclude every segment shorter than 243 that
stays above 2048. H3 concerns the remaining long contracting segments.
The witness verification adapts @IgorReszczynski's LB5 proof in PR 128485.
-/

namespace OMA.R_oeis_a355240_R2
open OMA.S_oeis_a355240

def H1 : Prop :=
  ∀ s L : ℕ, 5 ≤ s → 0 < L → collatz^[L] s ≤ s+1 →
    let a := ∑ i ∈ Finset.range L, collatz^[i] s % 2
    3^a < 2^(L-a)

def H2 : Prop :=
  ∀ k L : ℕ, Counted k L → (∃ i ≤ L, collatz^[i] k ≤ 2048) →
    [3,8,13,44,75,88,101,119].contains L = true

def H3 : Prop :=
  ∀ k L : ℕ, 5 ≤ k → 243 ≤ L → (∀ i ≤ L, 2048 < collatz^[i] k) →
    let a := ∑ i ∈ Finset.range L, collatz^[i] k % 2
    3^a < 2^(L-a) → ¬ Counted k L

/-- Two affine bounds for a segment that stays at or above M.
The correction in the upper bound accumulates only at odd inputs. -/
theorem segment (s M L : ℕ) (hmin : ∀ i < L, M ≤ collatz^[i] s) :
    ∃ a e : ℕ, a + e = L ∧
      (3:ℤ)^a * s ≤ 2^e * (collatz^[L] s : ℤ) ∧
      2^e * (collatz^[L] s : ℤ) * (3*(M:ℤ)-a) ≤ 3*M * 3^a * (s:ℤ) := by
  induction L with
  | zero => exact ⟨0, 0, rfl, by simp, by simp; ring_nf; rfl⟩
  | succ L ih =>
    obtain ⟨a,e,hlen,lo,hi⟩ := ih (fun i h => hmin i (by omega))
    let z := collatz^[L] s
    change (3:ℤ)^a*s ≤ 2^e*(z:ℤ) at lo
    change (2:ℤ)^e*z*(3*M-a) ≤ 3*M*3^a*(s:ℤ) at hi
    have hz : (M:ℤ) ≤ z := by exact_mod_cast hmin L (by omega)
    rw [Function.iterate_succ_apply']
    change ∃ a e : ℕ, a+e=L+1 ∧ _ ≤ _ * (collatz z : ℤ) ∧ _ * (collatz z : ℤ) * _ ≤ _
    by_cases parity : z%2 = 0
    · have hstep : (2:ℤ) * (collatz z : ℤ) = z := by
        exact_mod_cast (show 2*collatz z = z by simp [collatz,parity]; omega)
      refine ⟨a,e+1,by omega,?_,?_⟩
      · rwa [pow_succ, mul_assoc, hstep]
      · rwa [pow_succ, mul_assoc ((2:ℤ)^e) 2, hstep]
    · have hstep : (collatz z : ℤ) = 3*z+1 := by simp [collatz,parity]
      refine ⟨a+1,e,by omega,?_,?_⟩
      · rw [hstep, pow_succ]
        nlinarith [show 0 ≤ (2:ℤ)^e by positivity]
      · rw [hstep,pow_succ, Nat.cast_add, Nat.cast_one]
        have hr : (3*(z:ℤ)+1)*(3*M-(a+1)) ≤ 3*(z:ℤ)*(3*M-a) := by
          nlinarith [show (0:ℤ) ≤ a by positivity]
        have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℤ)^e by positivity)
        linarith only [show (2:ℤ)^e*(3*z+1)*(3*M-(a+1)) ≤
            3*((2:ℤ)^e*z*(3*M-a)) by linear_combination hh, hi]

/-- At a near-return the two powers must lie within an explicit interval. -/
theorem powers {s M L : ℕ} (hL : 0 < L)
    (hmin : ∀ i < L, M ≤ collatz^[i] s)
    (near : (collatz^[L] s : ℤ) = s-1 ∨ (collatz^[L] s : ℤ) = s+1)
    (hs : 0 < s) :
    ∃ a e : ℕ, a+e=L ∧
      (M:ℤ)*3^a ≤ (M+1)*(2:ℤ)^e ∧
      (2:ℤ)^e*(3*M-a-3) ≤ 3*M*(3:ℤ)^a := by
  obtain ⟨a,e,hlen,lo,hi⟩ := segment s M L hmin
  have hM : (M:ℤ) ≤ s := by exact_mod_cast hmin 0 hL
  let p : ℤ := 3^a
  let q : ℤ := 2^e
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  change p * s ≤ q * _ at lo
  change q * _ * _ ≤ 3*M*p*(s:ℤ) at hi
  refine ⟨a,e,hlen,?_,?_⟩
  · change (M:ℤ)*p ≤ (M+1)*q
    by_cases h : p ≤ q
    · nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ M by positivity)]
    · have H := mul_le_mul_of_nonneg_right hM (show 0 ≤ p-q by omega)
      rcases near with he|he <;> rw [he] at lo <;> nlinarith
  · change q*(3*M-a-3) ≤ 3*M*p
    by_contra! h
    have hpos : (0:ℤ) < s := by exact_mod_cast hs
    have H := mul_lt_mul_of_pos_right h hpos
    have hz : 0 ≤ (3*(M:ℤ)-a) := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hq (show 3*(M:ℤ)-a-3 ≤ 0 by omega),
        mul_nonneg (show 0 ≤ 3*(M:ℤ) by positivity) hp]
    have haux := mul_le_mul_of_nonneg_left (show 3*(M:ℤ)-a ≤ 3*s by omega) hq
    rcases near with he|he <;> rw [he] at hi
    · nlinarith only [H,hi,haux]
    · nlinarith only [H,hi,haux,mul_nonneg hq hz]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem exponents_short {a e : ℕ} (h1 : 0 < a+e) (h2 : a+e < 243)
    (lo : (2048:ℤ)*3^a ≤ (2048+1)*(2:ℤ)^e)
    (hi : (2:ℤ)^e*(3*2048-a-3) ≤ 3*2048*(3:ℤ)^a) : False := by
  let row (a : ℕ) := (List.range (243-a)).all (fun e => decide (a+e=0 ∨
    (2049:ℤ)*2^e < 2048*3^a ∨ 6144*(3:ℤ)^a < 2^e*(3*2048-(a:ℤ)-3)))
  have table : ∀ i : Fin 243, row i.val = true := by
    intro i
    fin_cases i <;> decide
  have good : row a = true := table ⟨a,by omega⟩
  have H := List.all_eq_true.mp good e (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at H
  rcases H with H|H|H <;> omega

theorem adj_eq (k L : ℕ) (h1 : 1 ≤ L)
    (hL : Nat.iterate collatz L k = k - 1 ∨ Nat.iterate collatz L k = k + 1)
    (hmin : ∀ t < L, 1 ≤ t → ¬ (Nat.iterate collatz t k = k - 1 ∨ Nat.iterate collatz t k = k + 1)) :
    hitAdj k = L := by
  unfold hitAdj
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, hL⟩
  · refine le_csInf ⟨L, h1, hL⟩ fun t ht => ?_
    obtain ⟨ht1, ht⟩ := ht
    by_contra hc
    exact hmin t (by omega) ht1 ht

theorem one_gt (k L : ℕ) (hmin : ∀ t < L + 1, 1 ≤ t → Nat.iterate collatz t k ≠ 1) :
    L < hitOne k ∨ hitOne k = 0 := by
  unfold hitOne
  by_cases hne : {t : ℕ | 1 ≤ t ∧ Nat.iterate collatz t k = 1}.Nonempty
  · left
    have hm := Nat.sInf_mem hne
    by_contra hc
    exact hmin _ (by omega) hm.1 hm.2
  · right
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty]

theorem counted (k L : ℕ) (hk : 5 ≤ k) (h1 : 1 ≤ L)
    (hL : Nat.iterate collatz L k = k - 1 ∨ Nat.iterate collatz L k = k + 1)
    (hmin : ∀ t < L, 1 ≤ t → ¬ (Nat.iterate collatz t k = k - 1 ∨ Nat.iterate collatz t k = k + 1))
    (hone : ∀ t < L + 1, 1 ≤ t → Nat.iterate collatz t k ≠ 1) : Counted k L := by
  have e := adj_eq k L h1 hL hmin
  refine ⟨hk, by rw [e]; exact h1, ?_, e.symm⟩
  rw [e]
  exact one_gt k L hone

set_option maxRecDepth 100000 in
theorem known_witnesses : ({3,8,13,44,75,88,101,119} : Set ℕ) ⊆ {L | ∃ k, Counted k L} := by
  intro L hL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, counted 5 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨11, counted 11 8 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, counted 7 13 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨159, counted 159 44 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨91, counted 91 75 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨47, counted 47 88 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨41, counted 41 101 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨487, counted 487 119 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a355240.main := by
  intro contracting small long
  refine Set.Subset.antisymm ?_ known_witnesses
  rintro L ⟨k,h⟩
  by_cases visits : ∃ i ≤ L, collatz^[i] k ≤ 2048
  · have good := small k L h visits
    simpa [List.contains_iff_mem] using good
  push Not at visits
  have hk := h.1
  have hl : 0 < L := by have := h.2.1; rw [h.2.2.2]; omega
  have ha : ({i : ℕ | 1 ≤ i ∧ (collatz^[i] k = k-1 ∨ collatz^[i] k = k+1)} : Set ℕ).Nonempty := by
    by_contra hn
    have emp := Set.not_nonempty_iff_eq_empty.mp hn
    have hh := h.2.1
    simp [hitAdj,emp] at hh
  have endpt := (Nat.sInf_mem ha).2
  change collatz^[hitAdj k] k=k-1 ∨ collatz^[hitAdj k] k=k+1 at endpt
  rw [← h.2.2.2] at endpt
  have near : (collatz^[L] k : ℤ) = k-1 ∨ (collatz^[L] k : ℤ) = k+1 := by omega
  obtain ⟨a,e,hlen,lo,hi⟩ := powers (M:=2048) hl (fun i hi => (visits i hi.le).le) near (by omega)
  have cut : 243 ≤ L := by
    by_contra! hshort
    exact exponents_short (by omega : 0<a+e) (by omega) lo hi
  exact False.elim (long k L hk cut visits (contracting k L hk hl (by omega)) h)

end OMA.R_oeis_a355240_R2
