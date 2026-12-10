import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

/-! Transport of fixed-target Collatz density to the post-descent exception set. -/

open CollatzConjecture Function Finset
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

namespace PostDescent
abbrev Visits (n a : ℕ) := ∃ t : ℕ, collatzStep^[t] n = a
def exceptional (n : ℕ) : Prop :=
  100000≤n ∧ (n%6=1 ∨ n%6=5) ∧ (∃ i : ℕ, (collatzStep^[i] n)^5<n^4) ∧ ¬Visits n 1

noncomputable section
open Classical

def ancestors (a X : ℕ) := (range X).filter (fun n => n%2=1 ∧ Visits n a)
def exceptions (X : ℕ) := (range X).filter exceptional

private theorem next_one (x : ℕ) : Visits (collatzStep x) 1 ↔ Visits x 1 := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t+1, by simpa [iterate_succ_apply] using ht⟩
  · rintro ⟨t,ht⟩
    cases t with
    | zero =>
      have : x=1 := ht
      subst x
      exact ⟨2,by decide +kernel⟩
    | succ t => exact ⟨t,by simpa [iterate_succ_apply] using ht⟩

private theorem iter_one (x s : ℕ) : Visits (collatzStep^[s] x) 1 ↔ Visits x 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [iterate_succ_apply', next_one, ih]

def cutoff (a V : ℕ) := 100001 + ∑ v ∈ range V, (collatzStep^[v+1] a)^5

def fiber (a X v : ℕ) := (ancestors a X).filter (fun m =>
    ∃ u, 3*m+1=2^v*u ∧ u%2=1)

private theorem fiber_bound {a : ℕ} (ha : ¬Visits a 1) (X V v : ℕ) (hv : v<V) :
    (fiber a X v).card ≤ cutoff a V + (exceptions (3*X+1)).card := by
  let f := fun m : ℕ => (3*m+1)/2^v
  have hpos : 0<(2:ℕ)^v := by positivity
  have repr {m : ℕ} (hm : m∈fiber a X v) :
      3*m+1=2^v*f m ∧ f m%2=1 := by
    obtain ⟨_,u,he,hu⟩ := mem_filter.mp hm
    have hfu : f m=u := by simp [f,he]
    simpa [hfu] using And.intro he hu
  have inj : Set.InjOn f (fiber a X v : Set ℕ) := by
    intro m hm n hn h
    have he := (repr hm).1
    rw [h,← (repr hn).1] at he
    omega
  have sub : (fiber a X v).image f ⊆ range (cutoff a V) ∪ exceptions (3*X+1) := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    by_cases small : f m < cutoff a V
    · exact mem_union_left _ (mem_range.mpr small)
    refine mem_union_right _ (mem_filter.mpr ⟨?_,?_⟩)
    · apply mem_range.mpr
      have hmx := mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1
      have hf : f m ≤ 3*m+1 := Nat.div_le_self _ _
      omega
    · have ⟨he,ho⟩ := repr hm
      obtain ⟨hmOdd,t,ht⟩ := (mem_filter.mp (mem_filter.mp hm).1).2
      have hstep := collatz_syracuse_step hmOdd he
      have hs : collatzStep^[t] (f m)=collatzStep^[v+1] a := by
        rw [← hstep, ← ht, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
      have hnd : ¬ 3∣f m := by
        rintro ⟨j,hj⟩
        have hbad : 3∣3*m+1 := ⟨2^v*j,by rw [he,hj]; ring⟩
        omega
      have hsum : (collatzStep^[v+1] a)^5 ≤ ∑ j ∈ range V, (collatzStep^[j+1] a)^5 :=
        single_le_sum (f:=fun j => (collatzStep^[j+1] a)^5) (fun _ _ => Nat.zero_le _) (mem_range.mpr hv)
      have hcut : (collatzStep^[v+1] a)^5 < f m ∧ 100000≤f m := by unfold cutoff at small; omega
      refine ⟨hcut.2,by omega,⟨t,hs ▸ ?_⟩,?_⟩
      · exact hcut.1.trans_le (Nat.le_self_pow (by decide : 4≠0) _)
      · intro h
        apply ha
        apply (iter_one a (v+1)).mp
        rw [← hs]
        exact (iter_one _ t).mpr h
  calc
    (fiber a X v).card = ((fiber a X v).image f).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans (card_union_le _ _) |>.trans_eq (by rw [card_range])

theorem transport {a : ℕ} (ha : ¬ Visits a 1) (X V : ℕ) :
    (ancestors a X).card ≤ (3*X/2^V+1) + V*(cutoff a V+(exceptions (3*X+1)).card) := by
  let tail := (range X).filter (fun m => 2^V ∣ 3*m+1)
  have incl : ancestors a X ⊆ tail ∪ (range V).biUnion (fiber a X) := by
    intro m hm
    obtain ⟨v,u,he,hu⟩ := exists_two_pow_mul_odd (3*m+1) (by omega)
    by_cases h : v<V
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_range.mpr h,mem_filter.mpr ⟨hm,u,he,hu⟩⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hm).1,?_⟩)
      rw [he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : V≤v)) _
  calc
    _ ≤ _ := (card_le_card incl).trans (card_union_le _ _)
    _ ≤ (3*X/2^V+1) + ∑ v ∈ range V, (fiber a X v).card :=
      Nat.add_le_add (card_tail_le X V) (card_biUnion_le)
    _ ≤ (3*X/2^V+1) + ∑ _v ∈ range V, (cutoff a V+(exceptions (3*X+1)).card) :=
      Nat.add_le_add_left (sum_le_sum (fun v hv => fiber_bound ha X V v (mem_range.mp hv))) _
    _ = _ := by simp

/-- Odd predecessor density in the integer normalization used by the desk.
The published fixed-endpoint density theorem supplies this input. -/
def EndpointDensity : Prop :=
  ∀ a : ℕ, ¬3∣a → ∃ D N : ℕ, 0<D ∧ ∀ X≥N, X≤D*(ancestors a X).card

set_option maxHeartbeats 1500000 in
/-- A single bad target with positive odd predecessor density forces a
positive *lower* density of post-descent exceptions, at every large cutoff. -/
theorem positive_exceptions {a D N V : ℕ} (ha : ¬Visits a 1)
    (hN : ∀ X≥N, X≤D*(ancestors a X).card) (hpow : 12*D≤2^V) :
    ∃ Z₀, ∀ Z≥Z₀, Z ≤ 8*D*V*(exceptions Z).card := by
  let base := N+4*D*(1+V*cutoff a V)+4
  refine ⟨3*base+1,?_⟩
  intro Z hZ
  let X := (Z-1)/3
  have hxbase : base≤X := by dsimp [X]; omega
  have hX : N≤X := by dsimp [base] at hxbase; omega
  have hlin : 4*D*(1+V*cutoff a V)≤X := by dsimp [base] at hxbase; omega
  have hX3 : 3≤X := by dsimp [base] at hxbase; omega
  have hsize : 3*X+1≤Z ∧ Z≤4*X := by dsimp [X] at *; omega
  have hdiv := Nat.div_mul_le_self (3*X) (2^V)
  have htail0 := Nat.mul_le_mul_left (3*X/2^V) hpow
  have htail : 4*D*(3*X/2^V) ≤ X := by nlinarith only [hdiv,htail0]
  have sub : exceptions (3*X+1) ⊆ exceptions Z := by
    intro n hn
    obtain ⟨h,prop⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le hsize.1),prop⟩
  have hcount := (hN X hX).trans (Nat.mul_le_mul_left D (transport ha X V))
  have hmul := Nat.mul_le_mul_left (8*D*V) (card_le_card sub)
  nlinarith only [Nat.mul_le_mul_left 4 hcount,htail,hlin,hsize.2,hmul]

private theorem unit_converges (ep : EndpointDensity)
    (post : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2.H2)
    {a : ℕ} (hu : ¬3∣a) : Visits a 1 := by
  by_contra ha
  obtain ⟨D,N,_,hN⟩ := ep a hu
  let V := 12*D
  have hpow : 12*D≤2^V := (nat_lt_two_pow V).le
  obtain ⟨Z₀,lower⟩ := positive_exceptions ha hN hpow
  let K := 8*D*V
  obtain ⟨M,upper⟩ := post (K+1) (by omega)
  let Z := Z₀+M+1
  have L : Z≤K*(exceptions Z).card := lower Z (by dsimp [Z]; omega)
  have U : (K+1)*(exceptions Z).card ≤ Z := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (upper Z (by dsimp [Z]; omega))
    intro u hu
    exact mem_filter.mpr (mem_filter.mp hu)
  rw [Nat.add_mul,one_mul] at U
  have hz : (exceptions Z).card=0 := by omega
  rw [hz,Nat.mul_zero] at L
  dsimp [Z] at L
  omega

/-- The difficult post-Korec leaf alone is equivalent to the original conjecture,
given fixed-target positive density. The forward implication does not use Korec. -/
theorem post_descent_iff (ep : EndpointDensity) :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2.H2 ↔
      (∀ n : ℕ, n>0 → Visits n 1) := by
  constructor
  · intro h n hn
    obtain ⟨v,m,hnm,hm⟩ := exists_two_pow_mul_odd n hn
    have hu : ¬3∣3*m+1 := by omega
    have hstep : collatzStep m=3*m+1 := by
      exact if_neg (by rw [Nat.even_iff]; omega)
    have hreach := unit_converges ep h hu
    rw [← hstep] at hreach
    apply (iter_one n v).mp
    rw [hnm,collatz_two_pow_mul]
    exact (next_one m).mp hreach
  · intro h d hd
    refine ⟨0,fun Z _ => ?_⟩
    refine le_trans (b := d*0) (Nat.mul_le_mul_left d ?_) (by simp)
    apply le_of_eq (card_eq_zero.mpr ?_)
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hl,_,_,hbad⟩ := (mem_filter.mp hn).2
    exact hbad (h n (by omega))

/-- The version with parity written as a remainder used by Axiom Math. -/
def ordinary (n : ℕ) := if n%2=0 then n/2 else 3*n+1

private theorem maps_agree : ordinary=collatzStep := by
  funext n
  simp only [ordinary,collatzStep,Nat.even_iff]

/-- Forgetting the stopping clocks and normalizing the real lower bound does
not change the hypothesis needed by the density transport. -/
theorem of_clocked_endpoint (δ : ℕ → ℝ) (clock : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Prop)
    (pos : ∀ a, ¬3∣a → 0<δ a)
    (endpoint : ∀ a, ¬3∣a → ∀ X : ℕ, ⌊δ a * X⌋₊ ≤
      ((range X).filter (fun n => Odd n ∧ (∃ t≤clock a n, ordinary^[t] n=a) ∧ side a n)).card) :
    EndpointDensity := by
  intro a hu
  obtain ⟨D,hD⟩ := exists_nat_gt (2/δ a)
  have hpos := pos a hu
  have hd : (2:ℝ) < D*δ a := (div_lt_iff₀ hpos).mp hD
  have hD0 : 0<D := by
    by_contra! h
    have h0 : D=0 := by omega
    rw [h0] at hd
    norm_num at hd
  refine ⟨D,D,hD0,?_⟩
  intro X hX
  have hsum : ⌊δ a*X⌋₊ ≤ (ancestors a X).card := by
    apply (endpoint a hu X).trans
    apply card_le_card
    intro n hn
    obtain ⟨hnX,ho,⟨t,_,ht⟩,_⟩ := mem_filter.mp hn
    obtain ⟨k,hk⟩ := ho
    exact mem_filter.mpr ⟨hnX,by omega,t,by simpa only [maps_agree] using ht⟩
  have hX' : (D:ℝ) ≤ X := by exact_mod_cast hX
  have hf := Nat.lt_floor_add_one (δ a*X)
  have hc : (⌊δ a*X⌋₊:ℝ) ≤ (ancestors a X).card := by exact_mod_cast hsum
  have h1 := mul_le_mul_of_nonneg_right hd.le (by positivity : 0≤(X:ℝ))
  have h2 := mul_le_mul_of_nonneg_left (hf.le.trans (add_le_add_left hc 1)) (by positivity : 0≤(D:ℝ))
  have hresult : (X:ℝ) ≤ (D:ℝ)*(ancestors a X).card := by linarith
  exact_mod_cast hresult

#print axioms transport
#print axioms positive_exceptions
#print axioms post_descent_iff
#print axioms of_clocked_endpoint
end
end PostDescent
