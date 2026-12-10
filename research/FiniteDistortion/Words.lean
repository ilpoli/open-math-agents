import Gain
/-! Realization and distortion of the exact affine words in the registered target. -/

namespace FiniteDistortion
open Function

def dataWord (w : List ℕ) := w.foldr (fun e (p : ℕ × ℕ) => (3*p.1,p.1+2^e*p.2)) (1,0)
def off (w : List ℕ) := (dataWord w).2

private theorem scale (w : List ℕ) : (dataWord w).1=3^w.length := by
  induction w with
  | nil => rfl
  | cons e v ih => change 3*(dataWord v).1=3^(v.length+1); rw [ih,pow_succ,Nat.mul_comm]

private theorem off_cons (e : ℕ) (v : List ℕ) : off (e::v)=3^v.length+2^e*off v := by
  change (dataWord v).1+2^e*off v=_; rw [scale]

private theorem halves (s y : ℕ) :
    shortcut^[s] (2^s*y)=y ∧ oddCount s (2^s*y)=0 := by
  induction s with
  | zero => simp [oddCount]
  | succ s ih =>
    have two : 2^(s+1)*y=2*(2^s*y) := by rw [pow_succ]; ring
    rw [two,iterate_succ_apply,oddCount]
    simpa [shortcut,Nat.mul_assoc] using ih

theorem letters_run {e x y M : ℕ} (he : 1 ≤ e) (xe : 3*x+1=2^e*y)
    (xodd : x%2=1) (mo : M%2=1) :
    shortcut^[e] x=y ∧ oddCount e x=1 ∧
    ∀ i, 0 < i → i < e → shortcut^[i] x ≠ M := by
  obtain ⟨s,rfl⟩ : ∃ s, e=s+1 := ⟨e-1,by omega⟩
  have two : 2^(s+1)*y=2*(2^s*y) := by rw [pow_succ]; ring
  have st : shortcut x=2^s*y := by
    simp [shortcut,show x%2≠0 by omega,xe,two]
  rw [iterate_succ_apply,oddCount,st,if_neg (show x%2≠0 by omega),(halves s y).1,(halves s y).2]
  refine ⟨rfl,rfl,?_⟩
  intro i hi hlt
  obtain ⟨t,rfl⟩ : ∃ t, i=t+1 := ⟨i-1,by omega⟩
  obtain ⟨a,ha⟩ : ∃ a, s=t+(a+1) := ⟨s-t-1,by omega⟩
  rw [iterate_succ_apply,st,ha,pow_add,Nat.mul_assoc,(halves t _).1,pow_succ]
  intro eq
  have ev : (2^a*2*y)%2=0 := by rw [show 2^a*2*y=2*(2^a*y) by ring]; omega
  omega

private theorem word_split {x M e : ℕ} {v : List ℕ}
    (eq : 3^(e::v).length*x+off (e::v)=2^(e::v).sum*M) :
    ∃ y, 3*x+1=2^e*y ∧ 3^v.length*y+off v=2^v.sum*M := by
  simp only [List.length_cons,List.sum_cons,off_cons,pow_add,pow_one] at eq
  let A := 3^v.length
  have h : A*(3*x+1)+2^e*off v=2^e*(2^v.sum*M) := by dsimp [A]; nlinarith only [eq]
  have dvd : 2^e ∣ A*(3*x+1) :=
    (Nat.dvd_add_iff_left (dvd_mul_right _ (off v))).mpr (h ▸ dvd_mul_right _ _)
  have cop : Nat.Coprime (2^e) A := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨y,hy⟩ := cop.dvd_of_dvd_mul_left dvd
  refine ⟨y,hy,Nat.eq_of_mul_eq_mul_left (show 0<2^e by positivity) ?_⟩
  rw [hy] at h
  change 2^e*(A*y+off v)=_
  nlinarith only [h]

private theorem word_odd {w : List ℕ} {x M : ℕ}
    (letters : ∀ e ∈ w, 1 ≤ e) (mo : M%2=1)
    (eq : 3^w.length*x+off w=2^w.sum*M) : x%2=1 := by
  cases w with
  | nil => simpa [off,dataWord] using (show x%2=M%2 by congr 1; simpa [off,dataWord] using eq)
             |>.trans mo
  | cons e v =>
    obtain ⟨y,hy,_⟩ := word_split eq
    have he := letters e List.mem_cons_self
    have := (pow_dvd_pow 2 he).trans (show 2^e ∣ 3*x+1 from ⟨y,hy⟩)
    simp only [pow_one] at this
    omega

def Acyclic (M : ℕ) := ∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
  3^u.length*M+off u ≠ 2^u.sum*M

private theorem realize {M : ℕ} (mo : M%2=1) (ac : Acyclic M) (w : List ℕ) (x : ℕ)
    (letters : ∀ e ∈ w, 1 ≤ e) (eq : 3^w.length*x+off w=2^w.sum*M) :
    shortcut^[w.sum] x=M ∧ oddCount w.sum x=w.length ∧
      ∀ i < w.sum, shortcut^[i] x ≠ M := by
  induction w generalizing x with
  | nil => simp_all [off,dataWord,oddCount]
  | cons e v ih =>
    obtain ⟨y,hy,tEq⟩ := word_split eq
    obtain ⟨dest,count,early⟩ := ih y (fun a ha => letters a (by simp [ha])) tEq
    obtain ⟨step,cn,inside⟩ := letters_run (letters e List.mem_cons_self) hy (word_odd letters mo eq) mo
    have start : x ≠ M := by intro h; subst x; exact ac _ (by simp) letters eq
    simp only [List.sum_cons,List.length_cons]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.add_comm,iterate_add_apply,step,dest]
    · rw [oddCount_add,step,cn,count,Nat.add_comm]
    · intro i hi
      by_cases h : i<e
      · cases i with
        | zero => exact start
        | succ i => exact inside _ (by omega) h
      · obtain ⟨t,ht⟩ : ∃ t, i=t+e := ⟨i-e,by omega⟩
        rw [ht,iterate_add_apply,step]
        exact early t (by omega)

theorem word_gain {M x : ℕ} {w : List ℕ} (mo : M%2=1) (ac : Acyclic M)
    (xp : 0<x) (letters : ∀ e ∈ w, 1 ≤ e) (eq : 3^w.length*x+off w=2^w.sum*M) :
    2^w.sum*M ≤ 2^1220*(3^w.length*x) := by
  obtain ⟨hit,count,early⟩ := realize mo ac w x letters eq
  have ordered {i j : ℕ} (hi : i<j) (hj : j<w.sum)
      (same : shortcut^[i] x=shortcut^[j] x) : False := by
    let s := w.sum-j
    have sj : s+j=w.sum := by dsimp [s]; omega
    have si : s+i<w.sum := by dsimp [s]; omega
    have t := congrArg (shortcut^[s]) same
    simp only [←iterate_add_apply,sj,hit] at t
    exact early _ si t
  have inj : Set.InjOn (fun i => (shortcut^[i]) x) (Set.Iio w.sum) := by
    intro i hi j hj same
    rcases lt_trichotomy i j with h|h|h
    · exact (ordered h hj same).elim
    · exact h
    · exact (ordered h hi same.symm).elim
  simpa only [hit,count] using finite_gain x w.sum xp inj

#print axioms word_gain
end FiniteDistortion
