import Cerda
import OMAReductions.R_oeis_a401314_R1
import OMAReductions.R_oeis_a401314_R3

/-!
Quantitative ingredients of the elementary dyadic case of K. Monks,
"The Sufficiency of Arithmetic Progressions for the 3x+1 Conjecture".
They are applied here to the integer/half-integer iteration of A401314.
-/
namespace Cerda
open Function
open CollatzConjecture (collatzStep)
open OMA.S_oeis_a401314 (step)

/-- The ordinary basin of 1 is forward invariant, including all three
members of the cycle through 1. -/
theorem move_iff (x : ℕ) : Hits collatzStep x 1 ↔ Hits collatzStep (collatzStep x) 1 := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => change x = 1 at h; subst x; exact ⟨2, by decide⟩
    | succ k => exact ⟨k,by simpa only [iterate_succ_apply] using h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,by simpa only [iterate_succ_apply] using h⟩

theorem travel_iff {x y : ℕ} (p : Hits collatzStep x y) :
    Hits collatzStep x 1 ↔ Hits collatzStep y 1 := by
  obtain ⟨k,rfl⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (move_iff _)

def grow (x : ℕ) := 4*x+1

theorem grow_iff (x : ℕ) (hx : x%2=1) :
    Hits collatzStep (grow x) 1 ↔ Hits collatzStep x 1 := by
  have p : Hits collatzStep (grow x) (3*x+1) := by
    refine ⟨3,?_⟩
    simp only [iterate_succ_apply,iterate_zero_apply,collatzStep,grow,Nat.even_iff]
    split_ifs <;> omega
  have q : Hits collatzStep x (3*x+1) := by
    refine ⟨1,?_⟩
    simp [collatzStep,Nat.even_iff,show ¬ x%2=0 by omega]
  exact (travel_iff p).trans (travel_iff q).symm

theorem grow_iter (x j : ℕ) (hx : x%2=1) :
    x ≤ grow^[j] x ∧ grow^[j] x % 2 = 1 ∧
      (Hits collatzStep (grow^[j] x) 1 ↔ Hits collatzStep x 1) := by
  induction j with
  | zero => exact ⟨le_rfl,hx,Iff.rfl⟩
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ⟨by change x ≤ 4*(grow^[j] x)+1; omega, by change (4*(grow^[j] x)+1)%2=1; omega, (grow_iff _ ih.2.1).trans ih.2.2⟩

theorem growBlock (k : ℕ) : ∃ w : ℕ, ∀ x : ℕ,
    grow^[3^k] x = x + (3*x+1)*(3^k)*(3*w+1) := by
  induction k with
  | zero => exact ⟨0,fun x => by simp [grow]; omega⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    let a := 3^k*(3*w+1)
    refine ⟨w+(3*w+1)*(a+a^2),fun x => ?_⟩
    rw [show 3^(k+1)=3^k+(3^k+3^k) by rw [pow_succ]; omega,
      iterate_add_apply,iterate_add_apply,hw,hw,hw]
    dsimp [a]; ring

private theorem nextDigit (k x : ℕ) :
    (grow^[3^k] x) % (3^k) = x % (3^k) ∧
    ((grow^[3^k] x) / 3^k)%3 = (x / 3^k + 1)%3 := by
  obtain ⟨w,hw⟩ := growBlock k
  rw [hw]
  rw [show (3*x+1)*3^k*(3*w+1) = 3^k*((3*x+1)*(3*w+1)) by ring]
  constructor
  · simp
  · rw [Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.add_mod (x/3^k),Nat.mul_mod]
    simp [Nat.add_mod]

/-- Every orbit of x ↦ 4x+1 modulo a ternary power meets every residue. -/
theorem grow_surjective_mod (k x b : ℕ) : ∃ i : ℕ, grow^[i] x % 3^k = b % 3^k := by
  induction k with
  | zero => exact ⟨0,by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    let D := 3^k
    let u := grow^[i] x
    let v := grow^[D] u
    let z := grow^[D] v
    have hu : u%D=b%D := hi
    have hv : v%D=u%D ∧ (v/D)%3=(u/D+1)%3 := nextDigit k u
    have hz : z%D=v%D ∧ (z/D)%3=(v/D+1)%3 := nextDigit k v
    have combine {a : ℕ} (h : a%D=b%D) (h' : (a/D)%3=(b/D)%3) :
        a % 3^(k+1)=b % 3^(k+1) := by
      change a % (D*3)=b % (D*3)
      simp only [Nat.mod_mul, h, h']
    by_cases q : (u/D)%3=(b/D)%3
    · exact ⟨i,combine hu q⟩
    by_cases q' : (v/D)%3=(b/D)%3
    · exact ⟨D+i,by rw [iterate_add_apply]; exact combine (hv.1.trans hu) q'⟩
    exact ⟨D+(D+i),by rw [iterate_add_apply,iterate_add_apply];
                       exact combine (hz.1.trans (hv.1.trans hu)) (by change (z/D)%3=(b/D)%3; omega)⟩

/-- After reading k parities, the images of one dyadic class contain
a complete progression with modulus a power of three. -/
theorem translate_class (k s b : ℕ) : ∃ c v : ℕ, ∀ j : ℕ,
    Hits collatzStep (2^k*3^s*j+b) (3^c*j+v) := by
  induction k generalizing s b with
  | zero => exact ⟨s,b,fun j => ⟨0,by simp⟩⟩
  | succ k ih =>
    by_cases h : b%2=0
    · obtain ⟨c,v,H⟩ := ih s (b/2)
      refine ⟨c,v,fun j => append ?_ (H j)⟩
      refine ⟨1,?_⟩
      rw [iterate_one,collatzStep]
      rw [show 2^(k+1)*3^s*j+b = 2*(2^k*3^s*j)+b by rw [pow_succ]; ring]
      split_ifs <;> simp only [Nat.even_iff] at * <;> omega
    · obtain ⟨c,v,H⟩ := ih (s+1) ((3*b+1)/2)
      refine ⟨c,v,fun j => append ?_ (H j)⟩
      refine ⟨2,?_⟩
      rw [show 2^(k+1)*3^s*j+b = 2*(2^k*3^s*j)+b by rw [pow_succ]; ring,
        show 2^k*3^(s+1)*j=3*(2^k*3^s*j) by rw [pow_succ]; ring]
      simp only [iterate_succ_apply,iterate_zero_apply,collatzStep,Nat.even_iff]
      split_ifs <;> omega

theorem sufficient_dyadic (k r : ℕ) :
    (∀ j, Hits step (2*(2^k*j+r)) 2) ↔ type_of% @CollatzConjecture.collatz_conjecture := by
  constructor
  · intro test
    obtain ⟨c,v,H⟩ := translate_class k 1 (3*r+1)
    have tail (j : ℕ) : Hits collatzStep (3^c*j+v) 1 := by
      have h := (pointwise _).mp (test j)
      have hs : collatzStep (3*(2*(2^k*j+r))+2)=2^k*3^1*j+(3*r+1) := by
        have hr : 3*(2*(2^k*j+r))+2=2*(3*(2^k*j+r)+1) := by ring
        rw [hr,collatzStep,if_pos (even_two_mul _),Nat.mul_div_cancel_left _ (by decide : 0<2)]
        ring
      exact (travel_iff (H j)).mp (hs ▸ (move_iff _).mp h)
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases ev : x%2=0
      · have hs : collatzStep x=x/2 := by simp [collatzStep,Nat.even_iff,ev]
        exact (move_iff x).mpr (hs ▸ ih (x/2) (by omega) (by omega))
      have odd : x%2=1 := by omega
      let a := grow^[v] x
      have ha := grow_iter x v odd
      have inc (j : ℕ) : j ≤ grow^[j] x := by
        induction j with
        | zero => omega
        | succ j ih =>
          rw [iterate_succ_apply']
          change j+1 ≤ 4*(grow^[j] x)+1
          omega
      obtain ⟨i,hi⟩ := grow_surjective_mod c a v
      have hb := grow_iter a i ha.2.1
      let b := grow^[i] a
      have hle : v ≤ b := (inc v).trans hb.1
      have hdiv : 3^c ∣ b-v := (Nat.modEq_iff_dvd' hle).mp hi.symm
      obtain ⟨j,hj⟩ := hdiv
      have he : 3^c*j+v=b := by omega
      have hbterm : Hits collatzStep b 1 := he ▸ tail j
      exact ha.2.2.mp (hb.2.2.mp hbterm)
  · intro h j; exact (pointwise _).mpr (h _ (by omega))

theorem tail_iff : OMA.R_oeis_a401314_R1.H2 ↔ type_of% @CollatzConjecture.collatz_conjecture := by
  constructor
  · intro h
    apply (sufficient_dyadic 0 1000).mp
    intro j
    apply h
    omega
  · intro h n _; exact (pointwise _).mpr (h _ (by omega))

theorem first_class_iff : OMA.R_oeis_a401314_R2.H1 ↔ type_of% @CollatzConjecture.collatz_conjecture := by
  exact sufficient_dyadic 2 2

theorem second_class_iff : OMA.R_oeis_a401314_R2.H2 ↔ type_of% @CollatzConjecture.collatz_conjecture := by
  exact sufficient_dyadic 4 15

theorem main_iff : (type_of% @OMA.S_oeis_a401314.main) ↔
    type_of% @CollatzConjecture.collatz_conjecture := by
  constructor
  · exact fun h => first_class_iff.mp (fun j => h (4*j+2))
  · exact fun h n => (pointwise _).mpr (h _ (by omega))

theorem odd_start_iff {n : ℕ} (h : Odd n) :
    Hits step (2*n) 2 ↔ Hits collatzStep n 1 := by
  rw [pointwise,move_iff (3*(2*n)+2),move_iff n]
  have ho : n%2=1 := Nat.odd_iff.mp h
  have he : collatzStep (3*(2*n)+2)=3*n+1 := by
    simp only [collatzStep,Nat.even_iff]; split_ifs <;> omega
  rw [he]
  simp [collatzStep,Nat.even_iff,show ¬ n%2=0 by omega]

/-- Transfer a published or independently certified finite Collatz range.
For an odd input, only that input itself needs to lie in the range. -/
theorem finite_transfer (B : ℕ) (known : ∀ m : ℕ, 0 < m → m < B → Hits collatzStep m 1)
    (n : ℕ) (lo : 3*n+1 < B ∨ (Odd n ∧ n < B)) : Hits step (2*n) 2 := by
  rcases lo with h | ⟨ho,hn⟩
  · apply (pointwise _).mpr
    apply (move_iff _).mpr
    have hs : collatzStep (3*(2*n)+2)=3*n+1 := by
      simp only [collatzStep,Nat.even_iff]; split_ifs <;> omega
    rw [hs]
    exact known _ (by omega) h
  · exact (odd_start_iff ho).mpr (known n (by obtain ⟨u,hu⟩ := ho; omega) hn)

theorem r3_even_iff : OMA.R_oeis_a401314_R3.H1 ↔ type_of% @CollatzConjecture.collatz_conjecture := by
  constructor
  · intro h
    apply (sufficient_dyadic 8 2).mp
    intro j
    apply h
    rw [show (2^8*j+2)%256=2 by omega]
    decide
  · intro h n _; exact (pointwise _).mpr (h _ (by omega))

theorem r3_odd_iff : OMA.R_oeis_a401314_R3.H2 ↔ type_of% @CollatzConjecture.collatz_conjecture := by
  constructor
  · intro h
    apply (sufficient_dyadic 8 63).mp
    intro j
    apply h
    rw [show (2^8*j+63)%256=63 by omega]
    decide
  · intro h n _; exact (pointwise _).mpr (h _ (by omega))

#print axioms finite_transfer
#print axioms pointwise
#print axioms odd_start_iff
#print axioms main_iff
#print axioms tail_iff
#print axioms first_class_iff
#print axioms second_class_iff
#print axioms sufficient_dyadic
#print axioms r3_even_iff
#print axioms r3_odd_iff
end Cerda
