import OrbitSparsity

namespace OrbitBlocks
open Finset Function

def band (a t k : ℕ) := (range t).filter fun i => 32^k ≤ T^[i] a ∧ T^[i] a < 32^(k+1)

def mass (a t k : ℕ) : ℚ := ∑ i ∈ band a t k, ((T^[i] a : ℕ) : ℚ)⁻¹

theorem band_bound {a t : ℕ} (distinct : Set.InjOn (fun i => T^[i] a) (range t : Set ℕ))
    (k : ℕ) : mass a t k ≤ 90*(243/256 : ℚ)^k := by
  let c := (band a t k).card
  have sub : band a t k ⊆ (range t).filter (fun i => T^[i] a < 32^(k+1)) := by
    intro i hi
    have h := mem_filter.mp hi
    exact mem_filter.mpr ⟨h.1,h.2.2⟩
  have h0 := (Nat.mul_le_mul_left (8^(k+1)) (card_le_card sub)).trans (path_sparse distinct (k+1))
  have h1 : (8:ℚ)^(k+1)*c ≤ 2*216^(k+1)+243^(k+1)+8^(k+1)*(5*(k+1:ℚ)) := by
    exact_mod_cast h0
  have small : mass a t k ≤ c/(32:ℚ)^k := by
    unfold mass
    calc
      _ ≤ ∑ _i ∈ band a t k, ((32:ℚ)^k)⁻¹ := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2.1
        apply inv_anti₀ (by positivity)
        exact_mod_cast h
      _ = _ := by simp [c,div_eq_mul_inv]
  have coeff : (c:ℚ)/(32:ℚ)^k ≤
      54*(27/32:ℚ)^k + (243/8:ℚ)*(243/256:ℚ)^k + 5*(((k:ℚ)+1)/(32:ℚ)^k) := by
    calc
      (c:ℚ)/32^k ≤ (2*216^(k+1)+243^(k+1)+8^(k+1)*(5*(k+1:ℚ))) / (32^k * 8^(k+1)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (32:ℚ)^k)]
      _ = _ := by
        simp only [pow_succ, div_pow]
        rw [show (216:ℚ)^k=8^k*27^k by rw [← mul_pow]; norm_num,
          show (256:ℚ)^k=8^k*32^k by rw [← mul_pow]; norm_num]
        field_simp
        <;> ring
  have hlin : (k:ℚ)+1 ≤ 2^k := by exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  have lini : ((k:ℚ)+1)/32^k ≤ (1/16:ℚ)^k := by
    calc
      _ ≤ (2:ℚ)^k/32^k := div_le_div_of_nonneg_right hlin (by positivity)
      _ = _ := by rw [← div_pow]; norm_num
  have h27 := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 27/32) (by norm_num : (27/32:ℚ) ≤ 243/256) k
  have h16 := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/16) (by norm_num : (1/16:ℚ) ≤ 243/256) k
  calc
    _ ≤ _ := small.trans coeff
    _ ≤ 54*(243/256:ℚ)^k + (243/8:ℚ)*(243/256:ℚ)^k + 5*(243/256:ℚ)^k := by
      gcongr <;> first | exact h27 | exact lini.trans h16
    _ ≤ _ := by linarith [show (0:ℚ) ≤ (243/256:ℚ)^k by positivity]

end OrbitBlocks
