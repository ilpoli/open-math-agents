import OMAReductions.R_oeis_a355239_R1

/-!
# Classification of first-return seeds at the eight specified lengths
Credit: @ilpoli

The two power inequalities for a segment staying above a threshold
are adapted from PR 230482. At each of the eight target lengths,
threshold 432 is already impossible. Once the trajectory visits a
smaller positive integer, a possible return endpoint lies on that
integer's forward orbit. We check both neighboring starts of each
endpoint, stopping each forward walk on descent to a smaller seed.
-/

namespace KnownNearStarts
open OMA.S_oeis_a355239

/-- Two affine bounds for a segment that stays at or above M.
The correction in the upper bound accumulates only at odd inputs. -/
theorem segment (s M L : ℕ) (hmin : ∀ i < L, M ≤ f^[i] s) :
    ∃ a e : ℕ, a + e = L ∧
      (3:ℤ)^a * s ≤ 2^e * (f^[L] s : ℤ) ∧
      2^e * (f^[L] s : ℤ) * (3*(M:ℤ)-a) ≤ 3*M * 3^a * (s:ℤ) := by
  induction L with
  | zero => exact ⟨0, 0, rfl, by simp, by simp; ring_nf; rfl⟩
  | succ L ih =>
    obtain ⟨a,e,hlen,lo,hi⟩ := ih (fun i h => hmin i (by omega))
    let z := f^[L] s
    change (3:ℤ)^a*s ≤ 2^e*(z:ℤ) at lo
    change (2:ℤ)^e*z*(3*M-a) ≤ 3*M*3^a*(s:ℤ) at hi
    have hz : (M:ℤ) ≤ z := by exact_mod_cast hmin L (by omega)
    rw [Function.iterate_succ_apply']
    change ∃ a e : ℕ, a+e=L+1 ∧ _ ≤ _ * (f z : ℤ) ∧ _ * (f z : ℤ) * _ ≤ _
    by_cases parity : z%2 = 0
    · have hstep : (2:ℤ) * (f z : ℤ) = z := by
        exact_mod_cast (show 2*f z = z by simp [f,show z%2 ≠ 1 by omega]; omega)
      refine ⟨a,e+1,by omega,?_,?_⟩
      · rwa [pow_succ, mul_assoc, hstep]
      · rwa [pow_succ, mul_assoc ((2:ℤ)^e) 2, hstep]
    · have hstep : (f z : ℤ) = 3*z+1 := by simp [f,show z%2 = 1 by omega]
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
    (hmin : ∀ i < L, M ≤ f^[i] s)
    (near : (f^[L] s : ℤ) = s-1 ∨ (f^[L] s : ℤ) = s+1)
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


private theorem visit {k L : ℕ} (hk : 4 < k) (h : Good k L)
    (ht : L ∈ ({3,8,13,44,75,88,101,119} : Set ℕ)) : ∃ t < L, f^[t] k < 432 := by
  by_contra! hmin
  have hl : 0 < L := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    omega
  have near := h.1
  unfold Hit at near
  obtain ⟨a,e,hlen,lo,hi⟩ := powers hl hmin (by omega) (by omega : 0<k)
  let lengths : List ℕ := [3,8,13,44,75,88,101,119]
  have table : lengths.all (fun t => (List.range (t+1)).all (fun b =>
    decide ((433:ℤ)*2^(t-b)<432*3^b ∨ (1296:ℤ)*3^b < 2^(t-b)*(3*432-(b:ℤ)-3)))) = true := by
    decide +kernel
  have mem : L ∈ lengths := by simpa [lengths] using ht
  have row := List.all_eq_true.mp table L mem
  have entry := List.all_eq_true.mp row a (List.mem_range.mpr (by omega))
  simp only [show L-a=e by omega,decide_eq_true_eq] at entry
  exact entry.elim (not_lt_of_ge lo) (not_lt_of_ge hi)

def seeds : List ℕ := [5, 6, 7, 9, 11, 14, 15, 17, 18, 19, 25, 33, 39, 41, 47, 51, 54, 57, 59, 62, 71, 81, 89, 91, 107,
    108, 121, 159, 161, 166, 183, 243, 250, 252, 284, 333, 376, 378, 411, 432, 487, 501, 639, 649,
    651, 667, 865, 889, 959, 975, 977, 1153, 1185, 1299, 1335, 1368, 1439, 1731, 1779, 1823, 2159,
    2307, 2430, 2735, 3239, 3643, 4103, 4617, 4857, 4859, 6155, 7287, 7289, 9233]

def good (k : ℕ) : Prop := ∀ L, 4 < k → Good k L → k ∈ known

def avoids (k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, x =>
    if x=1 then true else if x=k-1 ∨ x=k+1 then false
    else avoids k fuel (f x)

def test (k : ℕ) := k < 5 || seeds.contains k || avoids k 320 k

private theorem test_sound {k : ℕ} (ht : test k = true) : good k := by
  intro L hk h
  simp only [test,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ht
  rcases ht with (lt|mem)|avoid
  · omega
  · simpa [seeds,known] using mem
  · exfalso
    have walk (fuel i : ℕ) (hi : i ≤ L) (hx : avoids k fuel (f^[i] k) = true) : False := by
      induction fuel generalizing i with
      | zero => simp [avoids] at hx
      | succ fuel ih =>
        simp only [avoids] at hx
        split at hx
        next atOne =>
          rcases lt_or_eq_of_le hi with lt|rfl
          · exact (h.2 i lt).1 atOne
          · have := h.1
            unfold Hit at this
            omega
        next =>
          split at hx
          next => contradiction
          next miss =>
            have lt : i < L := by
              by_contra! hh
              have eq := le_antisymm hi hh
              subst i
              exact miss h.1
            exact ih (i+1) (by omega) (by simpa only [Function.iterate_succ_apply'] using hx)
    exact walk 320 0 (Nat.zero_le _) (by simpa using avoid)
def childrenGood (v : ℕ) : Prop := good (v-1) ∧ good (v+1)

/-- Inspect each orbit only until it falls below its own start. -/
def testDescent (root : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, v => if v < root then true else
      test (v-1) && test (v+1) && testDescent root fuel (f v)

theorem f_pos {v : ℕ} (hv : 0 < v) : 0 < f v := by
  unfold f
  split <;> omega

theorem descent_sound {root fuel v : ℕ} (hv : 0 < v)
    (h : testDescent root fuel v = true)
    (prev : ∀ u, 0 < u → u < root → ∀ j, childrenGood (f^[j] u)) :
    ∀ j, childrenGood (f^[j] v) := by
  induction fuel generalizing v with
  | zero => simp [testDescent] at h
  | succ fuel ih =>
    simp only [testDescent] at h
    split at h
    next small => exact prev v hv small
    next =>
      simp only [Bool.and_eq_true] at h
      intro j
      cases j with
      | zero => exact ⟨test_sound h.1.1,test_sound h.1.2⟩
      | succ j => rw [Function.iterate_succ_apply]; exact ih (f_pos hv) h.2 j

theorem small_sound (B : ℕ)
    (h : ∀ m : ℕ, 2 ≤ m → m ≤ B → testDescent m 320 m = true) :
    ∀ m : ℕ, 0 < m → m ≤ B → ∀ j, childrenGood (f^[j] m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hB
    by_cases small : m=1
    · subst m
      have stable : ∀ j, f^[j] 1 ∈ ([1,2,4] : List ℕ) := by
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


def blockOK (start size : ℕ) := (List.range size).all (fun i => testDescent (start+i) 320 (start+i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem blocks (b : Fin 7) : blockOK (2 + 64*b.val) 64 = true := by
  fin_cases b <;> decide +kernel

theorem certificate (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 431) : testDescent m 320 m = true := by
  let b : Fin 7 := ⟨(m-2)/64,by omega⟩
  have hh := List.all_eq_true.mp (blocks b) ((m-2)%64) (List.mem_range.mpr (by omega))
  have eq : 2+64*b.val+(m-2)%64=m := by dsimp [b];omega
  simpa only [eq] using hh

theorem classified : OMA.R_oeis_a355239_R1.H2 := by
  intro k L hk h ht
  obtain ⟨t,htL,hm⟩ := visit hk h ht
  have pos : ∀ i, 0 < f^[i] k := by
    intro i
    induction i with
    | zero => simpa using (show 0<k by omega)
    | succ i ih => rw [Function.iterate_succ_apply']; exact f_pos ih
  have cover := small_sound 431 certificate _ (pos t) (by omega : f^[t] k ≤ 431) (L-t)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel htL.le] at cover
  obtain he|he := h.1
  · rw [he] at cover
    have eq : k-1+1=k := by omega
    exact (eq ▸ cover.2) L hk h
  · rw [he] at cover
    simpa using cover.1 L hk h

end KnownNearStarts

theorem OMA.solution : OMA.R_oeis_a355239_R1.H2 := KnownNearStarts.classified
