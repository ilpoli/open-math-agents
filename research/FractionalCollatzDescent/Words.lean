import OMAStatements.S_arxiv_2006_11634

namespace FractionalWords
open OMA.S_arxiv_2006_11634

noncomputable def upper (x : ℝ) : Bool := decide (1/2 ≤ Int.fract x)
noncomputable def digit (x : ℝ) (i : ℕ) := upper (step^[i] x)
noncomputable def seed (x : ℝ) (j : ℕ) := x+j/2

theorem upper_add (x : ℝ) (m : ℕ) : upper (x+m) = upper x := by simp [upper]

theorem half_flip (x : ℝ) : upper (x+1/2) = !(upper x) := by
  have pos := Int.fract_nonneg x
  have small := Int.fract_lt_one x
  by_cases h : 1/2 ≤ Int.fract x
  · have eq : Int.fract (x+1/2) = Int.fract x-1/2 := Int.fract_eq_iff.mpr
      ⟨by linarith, by linarith, ⟨⌊x⌋+1,by push_cast; unfold Int.fract; ring⟩⟩
    simp only [upper,eq,decide_eq_true h,decide_eq_false (show ¬1/2 ≤ Int.fract x-1/2 by linarith), Bool.not_true]
  · have eq : Int.fract (x+1/2) = Int.fract x+1/2 := Int.fract_eq_iff.mpr
      ⟨by linarith, by linarith, ⟨⌊x⌋,by unfold Int.fract; ring⟩⟩
    simp only [upper,eq,decide_eq_false h,decide_eq_true (show 1/2 ≤ Int.fract x+1/2 by linarith), Bool.not_false]

theorem transport (t k c : ℕ) (hc : Odd c) (x : ℝ) :
    ∃ b : ℕ, Odd b ∧ step^[t] (x+2^(t+k)*c/2)=step^[t] x+2^k*b/2 := by
  induction t generalizing x c with
  | zero => exact ⟨c,hc,by simp⟩
  | succ t ih =>
    let m := 2^(t+k)*c
    have hm : (m:ℝ)=2^(t+k)*c := by simp [m]
    have eq : x+2^(t+1+k)*(c:ℝ)/2=x+m := by rw [hm,show t+1+k=t+k+1 by omega,pow_succ]; ring
    rw [eq,Function.iterate_succ_apply,Function.iterate_succ_apply]
    by_cases h : Int.fract x < 1/2
    · have hstep : step (x+m)=step x+2^(t+k)*c/2 := by simp only [step,Int.fract_add_natCast,if_pos h]; rw [hm]; ring
      rw [hstep]; exact ih c hc (step x)
    · have hstep : step (x+m)=step x+2^(t+k)*(3*c:ℕ)/2 := by
        simp only [step,Int.fract_add_natCast,if_neg h]; rw [hm]; push_cast; ring
      rw [hstep]; exact ih (3*c) ((by decide : Odd 3).mul hc) (step x)

theorem pair_digit (x : ℝ) (j n i : ℕ) (hi : i ≤ n) :
    digit (seed x (j+2^n)) i =
      if i=n then !(digit (seed x j) i) else digit (seed x j) i := by
  let k := n-i
  have hk : i+k=n := by dsimp [k];omega
  obtain ⟨b,⟨v,hb⟩,h⟩ := transport i k 1 (by decide) (seed x j)
  have he : seed x (j+2^n) = seed x j + 2^(i+k)*(1:ℝ)/2 := by simp [seed,hk];ring
  unfold digit
  simp only [Nat.cast_one] at h
  rw [he,h]
  by_cases eq : i=n
  · have h0 : k=0 := by dsimp [k];omega
    have hb' : (b:ℝ)=2*(v:ℝ)+1 := by exact_mod_cast hb
    rw [if_pos eq,h0,pow_zero,one_mul,hb',
        show step^[i] (seed x j)+(2*(v:ℝ)+1)/2=(step^[i] (seed x j)+1/2)+v by ring,
        upper_add,half_flip]
  · obtain ⟨l,hl⟩ : ∃ l, k=l+1 := ⟨k-1,by dsimp [k]; omega⟩
    rw [if_neg eq,hl,pow_succ]
    have heq : (2:ℝ)^l*2*(b:ℝ)/2=(↑(2^l*b:ℕ):ℝ) := by push_cast;ring
    rw [heq,upper_add]

def Matches (x : ℝ) (bits : ℕ → Bool) (n j : ℕ) : Prop :=
  ∀ i < n, digit (seed x j) i = bits i

private theorem previous_digits (x : ℝ) (bits : ℕ → Bool) (n j : ℕ) :
    Matches x bits n (j+2^n) ↔ Matches x bits n j := by
  unfold Matches
  constructor <;> intro H i hi
  · have := H i hi
    simpa only [pair_digit x j n i hi.le, if_neg hi.ne] using this
  · simpa only [pair_digit x j n i hi.le,if_neg hi.ne] using H i hi

/-- All words of length n occur exactly once among 2^n successive half-integer translations. -/
theorem unique_word (x : ℝ) (bits : ℕ → Bool) (n : ℕ) :
    ∃! j : ℕ, j<2^n ∧ Matches x bits n j := by
  induction n with
  | zero =>
    exact ⟨0,⟨by decide,by intro i hi; omega⟩,by intro j hj; have := hj.1; simp at this; omega⟩
  | succ n ih =>
    obtain ⟨j,⟨hj,hm⟩,unique⟩ := ih
    let P := 2^n
    have split (t : ℕ) : Matches x bits (n+1) t ↔ Matches x bits n t ∧ digit (seed x t) n = bits n := by
      constructor
      · intro H; exact ⟨fun i hi => H i (by omega),H n (by omega)⟩
      · rintro ⟨H,hn⟩ i hi
        by_cases e : i=n
        · simpa [e] using hn
        · exact H i (by omega)
    have cases' (t : ℕ) (ht : t<2^(n+1)) (h : Matches x bits n t) : t=j ∨ t=j+P := by
      rw [pow_succ] at ht
      by_cases hlt : t<P
      · exact Or.inl (unique t ⟨hlt,h⟩)
      · have ht' : t-P+P=t := by omega
        have h' : Matches x bits n (t-P+P) := by rwa [ht']
        have e := unique (t-P) ⟨by dsimp [P] at *;omega,(previous_digits x bits n (t-P)).mp h'⟩
        omega
    have flip : digit (seed x (j+P)) n = !(digit (seed x j) n) := by simpa [P] using pair_digit x j n n le_rfl
    have ht1 : j<2^(n+1) := by rw [pow_succ];omega
    have ht2 : j+P<2^(n+1) := by dsimp [P];rw [pow_succ];omega
    by_cases keep : digit (seed x j) n = bits n
    · refine ⟨j,⟨ht1,(split j).mpr ⟨hm,keep⟩⟩,?_⟩
      rintro t ⟨ht,hs⟩
      obtain ⟨h0,h1⟩ := (split t).mp hs
      rcases cases' t ht h0 with e|e
      · exact e
      · rw [e,flip,keep] at h1; cases bits n <;> simp_all
    · have yes : digit (seed x (j+P)) n = bits n := by
        rw [flip]; exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ keep
      refine ⟨j+P,⟨ht2,(split _).mpr ⟨(previous_digits x bits n j).mpr hm,yes⟩⟩,?_⟩
      rintro t ⟨ht,hs⟩
      obtain ⟨h0,h1⟩ := (split t).mp hs
      rcases cases' t ht h0 with e|e
      · exact (keep (e ▸ h1)).elim
      · exact e

end FractionalWords
#print axioms FractionalWords.unique_word
