import OrbitReciprocals

namespace OrbitBlocks
open Finset Function

def high (a t k : ℕ) := (range t).filter fun i => 32^k ≤ T^[i] a

def highMass (a t k : ℕ) : ℚ := ∑ i ∈ high a t k, ((T^[i] a : ℕ) : ℚ)⁻¹

def tailBound (k : ℕ) : ℚ := (23040/13:ℚ)*(243/256:ℚ)^k

theorem split_mass (a t k : ℕ) :
    highMass a t k = mass a t k + highMass a t (k+1) := by
  have eqv : high a t k = band a t k ∪ high a t (k+1) := by
    ext i
    have le : 32^k ≤ 32^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [high,band,mem_filter,mem_union]
    constructor
    · rintro ⟨hit,hlo⟩
      by_cases hhi : T^[i] a < 32^(k+1)
      · exact Or.inl ⟨hit,hlo,hhi⟩
      · exact Or.inr ⟨hit,Nat.le_of_not_gt hhi⟩
    · rintro (⟨hit,hlo,_⟩ | ⟨hit,hhi⟩)
      · exact ⟨hit,hlo⟩
      · exact ⟨hit,le.trans hhi⟩
  have dis : Disjoint (band a t k) (high a t (k+1)) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge (mem_filter.mp hj).2) (mem_filter.mp hi).2.2
  change (∑ i ∈ high a t k, _) = _
  rw [eqv, sum_union dis]
  rfl

theorem uniform_tail {a t : ℕ} (distinct : Set.InjOn (fun i => T^[i] a) (range t : Set ℕ))
    (k : ℕ) : highMass a t k ≤ tailBound k := by
  have finite_bound (k m : ℕ) : highMass a t k ≤
      tailBound k - tailBound (k+m) + highMass a t (k+m) := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      have one : tailBound k = 90*(243/256:ℚ)^k + tailBound (k+1) := by
        unfold tailBound
        rw [pow_succ]; ring
      rw [split_mass a t k]
      have h := ih (k+1)
      rw [show k+1+m=k+(m+1) by omega] at h
      linarith [band_bound distinct k]
  let m := ∑ i ∈ range t, T^[i] a
  have empty : high a t (k+m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := mem_filter.mp hi
    have hsum : T^[i] a ≤ m := single_le_sum (f:=fun i => T^[i] a) (fun _ _ => Nat.zero_le _) h.1
    have h2 : k+m < 2^(k+m) := Nat.lt_two_pow_self
    have h32 : 2^(k+m) ≤ 32^(k+m) := Nat.pow_le_pow_left (by decide) _
    omega
  have h := finite_bound k m
  have z : highMass a t (k+m)=0 := by simp [highMass,empty]
  have pos : 0 ≤ tailBound (k+m) := by unfold tailBound; positivity
  linarith

#print axioms uniform_tail
end OrbitBlocks
