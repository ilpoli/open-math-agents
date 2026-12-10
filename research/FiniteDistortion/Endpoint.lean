import Words
import ExactTarget

/-! Target-dependent weighted windows from positive density of odd predecessors. -/

namespace FiniteDistortion.Endpoint
open Finset Function

def exponent (x : ℕ) := padicValNat 2 (3*x+1)
def syr (x : ℕ) := (3*x+1)/2^exponent x
def next (p : ℕ × Bool) (e : ℕ) :=
  if p.2 ∧ p.1%2=1 ∧ 1 ≤ e ∧ 2^e ∣ 3*p.1+1 then ((3*p.1+1)/2^e,true) else (0,false)

private theorem decomposition (x : ℕ) (odd : x%2=1) :
    1 ≤ exponent x ∧ 3*x+1=2^(exponent x)*syr x ∧ (syr x)%2=1 := by
  have pos : 3*x+1≠0 := by omega
  have dvd : 2^exponent x ∣ 3*x+1 := pow_padicValNat_dvd
  have eq : 2^exponent x*syr x=3*x+1 := Nat.mul_div_cancel' dvd
  refine ⟨one_le_padicValNat_of_dvd pos (by omega),eq.symm,?_⟩
  by_contra h
  obtain ⟨q,hq⟩ : 2 ∣ syr x := by omega
  apply pow_succ_padicValNat_not_dvd (p:=2) pos
  use q
  change 3*x+1=2^(exponent x+1)*q
  rw [←eq,hq,pow_succ,Nat.mul_assoc]

private theorem first_word {M : ℕ} (mo : M%2=1) (r x : ℕ)
    (odd : x%2=1) (hit : syr^[r] x=M) :
    ∃ w : List ℕ, w.foldl next (x,true)=(M,true) ∧ shortcut^[w.sum] x=M ∧
      oddCount w.sum x=w.length ∧ ∀ i < w.sum, shortcut^[i] x ≠ M := by
  induction r generalizing x with
  | zero => exact ⟨[],by simpa using congrArg (fun y : ℕ => (y,true)) hit,hit,rfl,by simp⟩
  | succ r ih =>
    by_cases start : x=M
    · subst x; exact ⟨[],rfl,rfl,rfl,by simp⟩
    rw [iterate_succ_apply] at hit
    obtain ⟨he,edge,yo⟩ := decomposition x odd
    obtain ⟨v,fold,dest,count,early⟩ := ih (syr x) yo hit
    obtain ⟨step,cn,inside⟩ := letters_run he edge odd mo
    let e := exponent x
    have fst : next (x,true) e=(syr x,true) := by
      simp [next,odd,show 1 ≤ e from he,show 2^e ∣ 3*x+1 from ⟨syr x,edge⟩,syr,e]
    refine ⟨e::v,by simpa only [List.foldl_cons,fst] using fold,?_,?_,?_⟩
    · rw [List.sum_cons,Nat.add_comm,iterate_add_apply,step,dest]
    · rw [List.sum_cons,oddCount_add,step,cn,count,List.length_cons,Nat.add_comm]
    · intro i hi
      change i<e+v.sum at hi
      by_cases h : i<e
      · cases i with
        | zero => exact start
        | succ i => exact inside _ (by omega) h
      · obtain ⟨t,ht⟩ : ∃ t, i=t+e := ⟨i-e,by omega⟩
        rw [ht,iterate_add_apply,step]
        exact early t (by omega)

theorem weighted_hit {m b : ℕ} (mo : m%2=1) (bo : b%2=1) (visit : ∃ r, syr^[r] m=b) :
    ∃ w : List ℕ, w.foldl next (m,true)=(b,true) ∧
      2^w.sum*b ≤ 2^1220*(3^w.length*m) := by
  obtain ⟨r,hr⟩ := visit
  obtain ⟨w,fold,hit,count,early⟩ := first_word bo r m mo hr
  have ordered {i j : ℕ} (hi : i<j) (hj : j<w.sum)
      (same : shortcut^[i] m=shortcut^[j] m) : False := by
    let s := w.sum-j
    have sj : s+j=w.sum := by dsimp [s]; omega
    have si : s+i<w.sum := by dsimp [s]; omega
    have t := congrArg (shortcut^[s]) same
    simp only [←iterate_add_apply,sj,hit] at t
    exact early _ si t
  have inj : Set.InjOn (fun i => (shortcut^[i]) m) (Set.Iio w.sum) := by
    intro i hi j hj same
    rcases lt_trichotomy i j with h|h|h
    · exact (ordered h hj same).elim
    · exact h
    · exact (ordered h hi same.symm).elim
  exact ⟨w,fold,by simpa only [hit,count] using finite_gain m w.sum (by omega) inj⟩

noncomputable def ancestors (b X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun m => m%2=1 ∧ ∃ r, syr^[r] m=b)

/-- The density constant D and starting cutoff N may depend on the target b. -/
def PositiveDensity : Prop := ∀ b : ℕ, b%6=5 → ∃ D N : ℕ, 0<D ∧
  ∀ X ≥ N, X ≤ D*(ancestors b X).card

theorem window_of_positive_density (density : PositiveDensity) :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1.H2 := by
  classical
  intro b residue
  obtain ⟨D,N,hD,lower⟩ := density b residue
  let W := 2*D
  have power : 2*D ≤ 2^W := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨b,W,2*D*2^1220,max W N,[],by omega,by omega,by dsimp [W]; omega,by positivity,
    le_max_left _ _,rfl,?_⟩
  intro j hj
  let X := 2^j
  let L := 2^(j-W)
  let A := ancestors b X
  let S := A.filter (fun m => L ≤ m)
  have cut : W ≤ j := le_trans (le_max_left _ _) hj
  have nx : N ≤ X := (le_trans (le_max_right _ _) hj).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have count := lower X nx
  have scale : 2^W*L=X := by dsimp [L,X]; rw [←pow_add,Nat.add_sub_of_le cut]
  have small : 2*D*L ≤ X := scale ▸ Nat.mul_le_mul_right L power
  have tiny : A.filter (fun m => ¬ L ≤ m) ⊆ range L := by simp [Finset.subset_iff]
  have card := Finset.card_le_card tiny
  rw [Finset.card_range] at card
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun m => L ≤ m)
  change S.card+_=A.card at split
  have all : X ≤ 2*D*S.card := by
    change X ≤ D*A.card at count
    have shrink := Nat.mul_le_mul_left D card
    rw [←split,Nat.mul_add] at count
    nlinarith only [small,count,shrink]
  have mem (m : ℕ) (h : m∈S) : L ≤ m ∧ m < X ∧ m%2=1 ∧ ∃ r, syr^[r] m=b := by
    obtain ⟨t,l⟩ := Finset.mem_filter.mp h
    obtain ⟨cutoff,v⟩ := Finset.mem_filter.mp (show m∈ancestors b X from t)
    exact ⟨l,Finset.mem_range.mp cutoff,v⟩
  choose w hw using (fun m (h : m∈S) => weighted_hit (mem m h).2.2.1 (show b%2=1 by omega) (mem m h).2.2.2)
  let word (m : ℕ) := if h : m∈S then w m h else []
  have cert (m : ℕ) (h : m∈S) : (word m).foldl next (m,true)=(b,true) ∧
      2^(word m).sum*b ≤ 2^1220*(3^(word m).length*m) := by simpa only [word,dif_pos h] using hw m h
  refine ⟨S,word,fun m h => ⟨(mem m h).1,(mem m h).2.1,(cert m h).1⟩,?_⟩
  have term (m : ℕ) (h : m∈S) : (1:ℚ)/(2^1220*X) ≤
      ((3^(word m).length:ℕ):ℚ)/((2^(word m).sum:ℕ):ℚ) := by
    have bound := (cert m h).2
    have smallM := (mem m h).2.1.le
    have cmp : 2^(word m).sum ≤ 3^(word m).length*(2^1220*X) := by
      calc _ ≤ 2^(word m).sum*b := Nat.le_mul_of_pos_right _ (by omega)
           _ ≤ _ := bound
           _ ≤ _ := by rw [Nat.mul_left_comm]; gcongr
    apply (div_le_div_iff₀ (by dsimp [X]; positivity) (by positivity)).mpr
    simpa using (show (((2^(word m).sum:ℕ):ℚ)) ≤ (3:ℚ)^(word m).length*(2^1220*X) by exact_mod_cast cmp)
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have cardQ : (X:ℚ) ≤ 2*D*S.card := by exact_mod_cast all
  have total : (1:ℚ) ≤ (2*D*2^1220:ℕ)*(S.card*(1/(2^1220*(X:ℚ)))) := by
    push_cast
    field_simp [show (X:ℚ) ≠ 0 by dsimp [X]; positivity]
    exact (one_le_div (by dsimp [X]; positivity)).mpr cardQ
  exact total.trans (mul_le_mul_of_nonneg_left sum (by positivity))

open scoped Classical in
theorem of_published_shape (δ : ℕ → ℝ) (clock : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Prop)
    (pos : ∀ a, ¬3∣a → 0<δ a)
    (endpoint : ∀ a, ¬3∣a → ∀ X : ℕ, ⌊δ a * X⌋₊ ≤
      ((range X).filter (fun n => Odd n ∧ (∃ t≤clock a n, syr^[t] n=a / 2^padicValNat 2 a) ∧ side a n)).card) :
    PositiveDensity := by
  intro a residue
  have hu : ¬3∣a := by omega
  have no2 : ¬2∣a := by omega
  have v0 : padicValNat 2 a=0 := padicValNat.eq_zero_of_not_dvd no2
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
    exact mem_filter.mpr ⟨hnX,by omega,t,by simpa only [v0,pow_zero,Nat.div_one] using ht⟩
  have hX' : (D:ℝ) ≤ X := by exact_mod_cast hX
  have hf := Nat.lt_floor_add_one (δ a*X)
  have hc : (⌊δ a*X⌋₊:ℝ) ≤ (ancestors a X).card := by exact_mod_cast hsum
  have h1 := mul_le_mul_of_nonneg_right hd.le (by positivity : 0≤(X:ℝ))
  have h2 := mul_le_mul_of_nonneg_left (hf.le.trans (add_le_add_left hc 1)) (by positivity : 0≤(D:ℝ))
  have hresult : (X:ℝ) ≤ (D:ℝ)*(ancestors a X).card := by linarith
  exact_mod_cast hresult

#print axioms of_published_shape
#print axioms weighted_hit
#print axioms window_of_positive_density
end FiniteDistortion.Endpoint
