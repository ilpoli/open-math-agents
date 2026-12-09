import LTSReverse.ShevelevCount

namespace Shevelev
open Finset Function

def survivors (d a s : ℕ) :=
  (range (3^d)).filter fun i => 3^d ≤ 2^exponent d (a+s*i)

theorem sparse_cylinders (d a s : ℕ) (hs : s%3≠0) :
    (survivors d a s).card^4 ≤ (3^d)^3 := by
  let k := (84*d+52)/53
  let S := survivors d a s
  have point {i} (hi : i ∈ S) : k ≤ exponent d (a+s*i) := by
    have hh := (mem_filter.mp hi).2
    have low : (2^84:ℕ)^d ≤ (3^53)^d := Nat.pow_le_pow_left (by decide +kernel) d
    have upper := Nat.pow_le_pow_left hh 53
    have z : (2:ℕ)^(84*d) ≤ 2^(exponent d (a+s*i)*53) := by
      rw [pow_mul,pow_mul]
      exact low.trans (by simpa only [←pow_mul,Nat.mul_comm 53 d] using upper)
    have z' := (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp z
    dsimp [k]; omega
  have mass : S.card*3^k ≤ 13^d := calc
    S.card*3^k = ∑ _i ∈ S, 3^k := by simp
    _ ≤ ∑ i ∈ S, 3^exponent d (a+s*i) := by
      exact sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide) (point hi)
    _ ≤ ∑ i ∈ range (3^d), 3^exponent d (a+s*i) := sum_le_sum_of_subset (filter_subset _ _)
    _ = 13^d := by simpa using cylinder_moment d a s 3 hs
  have hk : 336*d ≤ k*212 := by dsimp [k]; omega
  have last : (S.card^4)^53*3^(336*d) ≤ (3^(3*d))^53*3^(336*d) := calc
    (S.card^4)^53*3^(336*d) ≤ S.card^212*(3^k)^212 := by
      rw [←pow_mul,←pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    _ = (S.card*3^k)^212 := (mul_pow ..).symm
    _ ≤ (13^d)^212 := Nat.pow_le_pow_left mass _
    _ = (13^212)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm d]
    _ ≤ (3^495)^d := Nat.pow_le_pow_left (by decide +kernel) d
    _ = (3^(3*d))^53*3^(336*d) := by rw [←pow_mul,←pow_mul,←pow_add]; congr 1; omega
  have z := (mul_le_mul_iff_left₀ (by positivity : 0<3^(336*d))).mp last
  have result := (Nat.pow_le_pow_iff_left (by decide : 53≠0)).mp z
  simpa only [←pow_mul,Nat.mul_comm d 3] using result

/-- All starts in this progression that have never strictly descended in the
first d return steps are contained in the sparse cylinder cover. -/
theorem positions_bound (d a s : ℕ) (ha : 0<a) (hs : s%3≠0) :
    ((range (3^d)).filter fun i => a+s*i ≤ R^[d] (a+s*i)).card^4 ≤ (3^d)^3 := by
  apply le_trans _ (sparse_cylinders d a s hs)
  apply Nat.pow_le_pow_left
  apply card_le_card
  intro i hi
  obtain ⟨hb,h⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨hb,?_⟩
  have eq := (Nat.mul_le_mul_left (3^d) h).trans (affine_bound d (a+s*i))
  exact (mul_le_mul_iff_left₀ (by omega : 0 < a+s*i)).mp eq

end Shevelev
#print axioms Shevelev.positions_bound
