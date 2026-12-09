import OMAStatements.S_oeis_a066861

namespace DiagonalClocks

open OMA.S_oeis_a066861 Function Finset Classical

/-- The shortcut iterate has an odd linear coefficient. The uniform error bound
uses the all-odd path, without requiring the initial point to follow that path. -/
theorem affine (h x : ℕ) :
    ∃ b c : ℕ, Odd b ∧ c + 2^h ≤ 3^h ∧ 2^h * f^[h] x = b*x+c := by
  induction h with
  | zero => exact ⟨1,0,by decide,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨b,c,hb,hc,eq⟩ := ih
    let y := f^[h] x
    change 2^h*y = _ at eq
    rw [iterate_succ_apply']
    change ∃ b c, Odd b ∧ _ ∧ 2^(h+1) * f y = b*x+c
    by_cases even : y%2=0
    · have step : 2*f y = y := by simp [f,even]; omega
      refine ⟨b,c,hb,?_,?_⟩
      · rw [pow_succ,pow_succ]; omega
      · rw [pow_succ,Nat.mul_assoc,step,eq]
    · have step : 2*f y = 3*y+1 := by simp [f,even]; omega
      refine ⟨3*b,3*c+2^h,(by decide : Odd (3:ℕ)).mul hb,?_,?_⟩
      · rw [pow_succ,pow_succ]; omega
      · rw [pow_succ,Nat.mul_assoc,step]
        nlinarith only [eq]

/-- Two hits on a single orbit, h clocks apart, force the first clock to be small. -/
theorem return_bound {k h : ℕ} (hh : 0 < h) (hit : f^[h] k = k+h) : k ≤ 4^h := by
  obtain ⟨b,c,hb,hc,eq⟩ := affine h k
  rw [hit,Nat.mul_add] at eq
  have two_even : Even (2^h) := (even_two (α := ℕ)).pow_of_ne_zero (by omega)
  have different : b ≠ 2^h := by
    obtain ⟨i,hi⟩ := hb
    obtain ⟨j,hj⟩ := two_even
    omega
  have small : 2^h*h ≤ 4^h := by
    calc
      _ ≤ 2^h*2^h := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
      _ = 4^h := by rw [← mul_pow]; norm_num
  have intercept : c ≤ 4^h := (Nat.le_add_right _ _).trans (hc.trans (Nat.pow_le_pow_left (by decide) _))
  rcases lt_or_gt_of_ne different with lo|hi
  · have := Nat.mul_le_mul_right k (show b+1 ≤ 2^h by omega)
    rw [Nat.add_mul,one_mul] at this
    omega
  · have := Nat.mul_le_mul_right k (show 2^h+1 ≤ b by omega)
    rw [Nat.add_mul,one_mul] at this
    omega

def sources (X k : ℕ) : Finset ℕ := (Icc 1 X).filter fun x => f^[k-1] x=k

theorem separate {K H X k l : ℕ} (large : 4^H < K)
    (lo : K ≤ k) (order : k < l) (hi : l ≤ K+H) :
    Disjoint (sources X k) (sources X l) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,hk⟩ := mem_filter.mp hx
  obtain ⟨_,hl⟩ := mem_filter.mp hy
  have pos : 0 < 4^H := by positivity
  have e : f^[l-k] k = k+(l-k) := by
    have parts : l-1 = (l-k)+(k-1) := by omega
    rw [parts,iterate_add_apply,hk] at hl
    simpa [Nat.add_sub_of_le order.le] using hl
  have s := return_bound (by omega : 0 < l-k) e
  have := Nat.pow_le_pow_right (by decide : 0<4) (by omega : l-k ≤ H)
  omega

/-- Any collection of clocks in the window contributes additively to the
catalogue counting function, including when a start has other hits later. -/
theorem window_count {K H X : ℕ} (large : 4^H < K) (J : Finset ℕ)
    (inWindow : ∀ k ∈ J, K ≤ k ∧ k ≤ K+H) :
    ∑ k ∈ J, (sources X k).card ≤ Nat.count T (X+1) := by
  classical
  have disj : (J : Set ℕ).PairwiseDisjoint (sources X) := by
    intro k hk l hl ne
    obtain ⟨klo,khi⟩ := inWindow k hk
    obtain ⟨llo,lhi⟩ := inWindow l hl
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact separate large klo lt lhi
    · exact (separate large llo gt khi).symm
  rw [← card_biUnion disj,Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨mem,hit⟩ := mem_filter.mp hx
  obtain ⟨pos,le⟩ := mem_Icc.mp mem
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),pos,k,((Nat.zero_le (4^H)).trans_lt large).trans_le (inWindow k hk).1,hit⟩


/-- Count odd inputs among the first j shortcut steps. -/
def oddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => oddSteps x j + (f^[j] x)%2

def scale (j a z : ℕ) : ℚ := (2:ℚ)^j * z / (3:ℚ)^a

theorem scale_mono (x : ℕ) : Monotone (fun j => scale j (oddSteps x j) (f^[j] x)) := by
  apply monotone_nat_of_le_succ
  intro j
  let y := f^[j] x
  rw [iterate_succ_apply',oddSteps]
  change scale j (oddSteps x j) y ≤ scale (j+1) (oddSteps x j + y%2) (f y)
  by_cases even : y%2=0
  · have eq : 2*f y = y := by simp [f,even]; omega
    have h : (2:ℚ)*(f y : ℕ) = y := by exact_mod_cast eq
    simp only [scale,even,Nat.add_zero,pow_succ]
    apply le_of_eq
    rw [mul_assoc,h]
  · have odd : y%2=1 := by omega
    have eq : 2*f y = 3*y+1 := by simp [f,even]; omega
    have h : (2:ℚ)*(f y : ℕ) = 3*(y:ℚ)+1 := by exact_mod_cast eq
    simp only [scale,odd,pow_succ]
    rw [mul_assoc,h]
    have pos : 0 < (3:ℚ)^(oddSteps x j) := by positivity
    rw [div_le_div_iff₀ pos (by positivity)]
    nlinarith only [mul_pos (by positivity : 0 < (2:ℚ)^j) pos]

/-- A descending sequence of fixed odd-count slices can be added even in
windows wider than the unconditional separation length. -/
theorem sliced_count {X : ℕ} (J : Finset ℕ) (s : ℕ → ℕ)
    (pos : ∀ k ∈ J, 0 < k)
    (descending : ∀ k ∈ J, ∀ l ∈ J, k < l → scale (l-1) (s l) l < scale (k-1) (s k) k) :
    ∑ k ∈ J, ((sources X k).filter (fun x => oddSteps x (k-1) = s k)).card ≤ Nat.count T (X+1) := by
  classical
  let A (k : ℕ) := (sources X k).filter (fun x => oddSteps x (k-1) = s k)
  have noPair (k l : ℕ) (hk : k ∈ J) (hl : l ∈ J) (hkl : k < l) : Disjoint (A k) (A l) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    obtain ⟨hn,ht⟩ := mem_filter.mp hy
    have mono := scale_mono x (show k-1 ≤ l-1 by omega)
    dsimp only at mono
    rw [hs,ht,(mem_filter.mp hm).2,(mem_filter.mp hn).2] at mono
    exact (descending k hk l hl hkl).not_ge mono
  have disj : (J : Set ℕ).PairwiseDisjoint A := by
    intro k hk l hl ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact noPair k l hk hl lt
    · exact (noPair l k hl hk gt).symm
  change ∑ k ∈ J, (A k).card ≤ _
  rw [← card_biUnion disj,Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hm,_⟩ := mem_filter.mp hx
  obtain ⟨mem,hit⟩ := mem_filter.mp hm
  obtain ⟨hp,le⟩ := mem_Icc.mp mem
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,k,pos _ hk,hit⟩


private theorem one_cycle (t : ℕ) : f^[t] 1 = 1 ∨ f^[t] 1 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

/-- Count a selected group of rapidly terminating clocks. Adjacent clock
blocks in this group are more than the stopping-time bound apart. -/
theorem rapid_count {X K H M : ℕ} (above : 2 < K) (large : 4^H < K)
    (J : Finset ℕ) (lower : ∀ k ∈ J, K ≤ k)
    (rapid : ∀ k ∈ J, ∃ t ≤ M, f^[t] k = 1)
    (apart : ∀ k ∈ J, ∀ l ∈ J, k < l → l-k ≤ H ∨ M ≤ l-k) :
    ∑ k ∈ J, (sources X k).card ≤ Nat.count T (X+1) := by
  classical
  have pair (k l : ℕ) (hk : k ∈ J) (hl : l ∈ J) (ord : k < l) :
      Disjoint (sources X k) (sources X l) := by
    have low := lower k hk
    rcases apart k hk l hl ord with short|long
    · exact separate (lt_of_lt_of_le large low) (le_refl k) ord (by omega)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,first⟩ := mem_filter.mp hx
    obtain ⟨_,second⟩ := mem_filter.mp hy
    obtain ⟨t,tm,hits⟩ := rapid k hk
    rw [show l-1 = (l-k-t)+(t+(k-1)) by omega,iterate_add_apply,iterate_add_apply,
      first,hits] at second
    rcases one_cycle (l-k-t) with h|h <;> omega
  have disj : (J : Set ℕ).PairwiseDisjoint (sources X) := by
    intro k hk l hl ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact pair k l hk hl lt
    · exact (pair l k hl hk gt).symm
  rw [← card_biUnion disj,Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨mem,hit⟩ := mem_filter.mp hx
  obtain ⟨hp,le⟩ := mem_Icc.mp mem
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,k,by have := lower k hk; omega,hit⟩

end DiagonalClocks

#print axioms DiagonalClocks.window_count

#print axioms DiagonalClocks.sliced_count
#print axioms DiagonalClocks.rapid_count
