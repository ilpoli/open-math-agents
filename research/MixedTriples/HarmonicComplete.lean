import Rigidity
import PostComplete

namespace MixedTriple.Harmonic
open CollatzConjecture Function Finset
open scoped Classical

theorem fixed_density : OMA.R_CollatzConjecture_collatz_conjecture_R3.H2 := by
  intro a _ ha
  obtain ⟨d,N,hd,h⟩ := PostDescent.ordinary_endpoint a ha
  refine ⟨d,N,hd,?_⟩
  intro X hx
  apply (h X hx).trans (Nat.mul_le_mul_left d (card_le_card ?_))
  intro n hn
  obtain ⟨hi,_,hr⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,hr⟩

theorem collatz_iff_harmonic :
    (∀ n : ℕ, n>0 → ∃ t : ℕ, collatzStep^[t] n=1) ↔
      OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 := by
  constructor
  · intro solves
    refine ⟨1,fun N => ?_⟩
    have nohit (t : ℕ) : collatzStep^[t] 0=0 := by
      induction t with
      | zero => rfl
      | succ t ih => rw [iterate_succ_apply',ih]; rfl
    have nozero : ¬∃ t : ℕ, collatzStep^[t] 0=1 := by
      rintro ⟨t,ht⟩
      rw [nohit] at ht
      contradiction
    calc _ = 0 := by
           apply sum_eq_zero
           intro n _
           apply if_neg
           cases n with
           | zero => intro h; exact nozero (h.1.mpr (solves 1 (by decide)))
           | succ n => intro h; exact h.2 ⟨fun _ => solves _ (by omega),fun _ => solves _ (by omega)⟩
         _ ≤ (1:ℝ) := by norm_num
  · intro mass
    apply OMA.R_CollatzConjecture_collatz_conjecture_R3.main _ fixed_density
    apply OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.main _ mass OMA.rigidity_solution
    exact fixed_density 1 (by decide) (by decide)

#print axioms collatz_iff_harmonic
end MixedTriple.Harmonic
