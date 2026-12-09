import OMAStatements.S_oeis_a401314
import OMAStatements.S_oeis_a324037
import OMAReductions.R_oeis_a401314_R2
import FormalConjectures.Wikipedia.CollatzConjecture

/-!
Comparison of OEIS A401314 with Vaillant and Delarue's map (A324245)
and with the standard Collatz map. The odd return rule is described in
Cerdá's paper (doi:10.5281/zenodo.23490957) and in OEIS A324036.
-/
namespace Cerda
open Function
open OMA.S_oeis_a401314 (step)
open OMA.S_oeis_a324037 (f)
open CollatzConjecture (collatzStep)

def Hits (F : ℕ → ℕ) (x y : ℕ) := ∃ k : ℕ, F^[k] x = y

theorem append {F x y z} (a : Hits F x y) (b : Hits F y z) : Hits F x z := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact ⟨j+i, by rw [iterate_add_apply, hi, hj]⟩

theorem stays {F : ℕ → ℕ} {S : ℕ → Prop} (stab : ∀ x, S x → S (F x))
    {x : ℕ} (hx : S x) (t : ℕ) : S (F^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [iterate_succ_apply']; exact stab _ ih

/-- Each accelerated step advances the original clock by at least one. -/
theorem liftClock {F G h : ℕ → ℕ}
    (lift : ∀ x, ∃ d : ℕ, 0 < d ∧ F^[d] (h x) = h (G x)) (x k : ℕ) :
    ∃ t ≥ k, F^[t] (h x) = h (G^[k] x) := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, he⟩ := ih
    obtain ⟨d, hd, he'⟩ := lift (G^[k] x)
    exact ⟨d+t, by omega, by rw [iterate_add_apply, he, he', iterate_succ_apply']⟩

/-- Starting at 3x+2, these two or three standard steps give the next
visit to residue 2 modulo 3. -/
theorem ordinaryBlock (x : ℕ) :
    ∃ d : ℕ, 0 < d ∧ collatzStep^[d] (3*x+2) = 3*f x+2 := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · by_cases h : x%4=0
    · refine ⟨3, by decide, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, collatzStep, Nat.even_iff, f]
      split_ifs <;> omega
    · refine ⟨2, by decide, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, collatzStep, Nat.even_iff, f]
      split_ifs <;> omega
  · refine ⟨2, by decide, ?_⟩
    simp only [iterate_succ_apply, iterate_zero_apply, collatzStep, Nat.even_iff, f]
    split_ifs <;> omega

theorem encodedBlock (x : ℕ) : ∃ d : ℕ, 0 < d ∧ step^[d] x = f x := by
  by_cases ho : x%2=1
  · refine ⟨2, by decide, ?_⟩
    simp only [iterate_succ_apply, iterate_zero_apply, step, f]
    split_ifs <;> omega
  · by_cases h : x%4=0
    · refine ⟨2, by decide, ?_⟩
      simp only [iterate_succ_apply, iterate_zero_apply, step, f]
      split_ifs <;> omega
    · refine ⟨1, by decide, ?_⟩
      simp [step, f, ho, h]

private theorem ordinaryCycle (x : ℕ) (h : x=1 ∨ x=2 ∨ x=4) :
    collatzStep x=1 ∨ collatzStep x=2 ∨ collatzStep x=4 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem encodedCycle (x : ℕ) (h : x=0 ∨ x=2) : step x=0 ∨ step x=2 := by
  rcases h with rfl | rfl <;> decide

theorem ordinary_iff (x : ℕ) : Hits collatzStep (3*x+2) 1 ↔ Hits f x 0 := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht,he⟩ := liftClock (h := fun a => 3*a+2) ordinaryBlock x k
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm, iterate_add_apply, hk] at he
    have hc := stays ordinaryCycle (x := 1) (Or.inl rfl) u
    exact ⟨k, by omega⟩
  · rintro ⟨k,hk⟩
    obtain ⟨t,_,he⟩ := liftClock (h := fun a => 3*a+2) ordinaryBlock x k
    exact append ⟨t, by simpa [hk] using he⟩ (show Hits collatzStep 2 1 from ⟨1, by decide⟩)

theorem encoded_iff (x : ℕ) : Hits step x 2 ↔ Hits f x 0 := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht,he⟩ := liftClock (h := id) encodedBlock x k
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [id_eq] at he
    rw [add_comm, iterate_add_apply, hk] at he
    have hc := stays encodedCycle (x := 2) (Or.inr rfl) u
    rw [he] at hc
    rcases hc with h0 | h2
    · exact ⟨k,h0⟩
    · exact append ⟨k,h2⟩ (show Hits f 2 0 from ⟨1, by decide⟩)
  · rintro ⟨k,hk⟩
    obtain ⟨t,_,he⟩ := liftClock (h := id) encodedBlock x k
    change step^[t] x = f^[k] x at he
    exact append ⟨t, he.trans hk⟩ (show Hits step 0 2 from ⟨1, by decide⟩)

theorem pointwise (x : ℕ) : Hits step x 2 ↔ Hits collatzStep (3*x+2) 1 :=
  (encoded_iff x).trans (ordinary_iff x).symm

end Cerda
