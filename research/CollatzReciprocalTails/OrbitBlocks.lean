import Mathlib

namespace OrbitBlocks
open Finset Function

def T (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2

def odds (j n : ℕ) := ∑ i ∈ range j, (T^[i] n)%2

lemma odds_succ (j n : ℕ) : odds (j+1) n = odds j n + (T^[j] n)%2 := by
  simp [odds,sum_range_succ]

/-- At time j an initial displacement of 2^j times q becomes 3^o times q. -/
theorem lift_block (j x q : ℕ) :
    odds j (x+2^j*q) = odds j x ∧ T^[j] (x+2^j*q) = T^[j] x + 3^(odds j x)*q := by
  induction j generalizing q with
  | zero => simp [odds]
  | succ j ih =>
    obtain ⟨hc,hy⟩ := ih (2*q)
    rw [show 2^(j+1)*q=2^j*(2*q) by ring]
    have hm : (T^[j] (x+2^j*(2*q)))%2 = (T^[j] x)%2 := by rw [hy]; ring_nf; omega
    constructor
    · simp only [odds_succ,hc,hm]
    · rw [iterate_succ_apply',iterate_succ_apply',hy,odds_succ]
      generalize T^[j] x = y
      generalize odds j x = c
      by_cases he : y%2=0
      · have : (y+3^c*(2*q))%2=0 := by ring_nf; omega
        simp [T,he,this]; ring_nf; omega
      · have hodd : y%2=1 := by omega
        have hbad : (y+3^c*(2*q))%2≠0 := by ring_nf; omega
        simp [T,hbad,hodd,pow_succ]; ring_nf; omega

theorem moment (j : ℕ) : ∑ x ∈ range (2^j), 2^(odds j x) = 3^j := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    rw [show 2^(j+1) = 2^j+2^j by ring,sum_range_add,← sum_add_distrib]
    have pair (x : ℕ) : 2^odds (j+1) x + 2^odds (j+1) (2^j+x) = 3 * 2^odds j x := by
      obtain ⟨hc,hy⟩ := lift_block j x 1
      simp only [mul_one] at hc hy
      rw [add_comm (2^j) x,odds_succ,odds_succ,hc,hy,pow_add,pow_add]
      obtain ⟨z,hz⟩ := (show Odd (3^odds j x : ℕ) from (by decide : Odd (3:ℕ)).pow)
      by_cases he : (T^[j] x)%2=0
      · rw [he,show (T^[j] x+3^odds j x)%2=1 by omega]; ring
      · rw [show (T^[j] x)%2=1 by omega,show (T^[j] x+3^odds j x)%2=0 by omega]; ring
    simp_rw [pair]
    rw [← mul_sum,ih,pow_succ']

theorem iterate_bound (j x : ℕ) :
    2^j * T^[j] x ≤ 3^odds j x * (x+2^j) := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    rw [iterate_succ_apply',odds_succ,pow_succ 2]
    generalize hy : T^[j] x = y at *
    by_cases h : y%2=0
    · simp only [T,h,if_pos,add_zero]
      have h₀ : 2*(y/2) ≤ y := by omega
      have h₁ := Nat.mul_le_mul_left (2^j) h₀
      nlinarith [Nat.zero_le (3^(odds j x)*2^j)]
    · have he : y%2=1 := by omega
      simp only [T,he,Nat.one_ne_zero,if_false,pow_succ]
      have h₀ : 2*((3*y+1)/2) ≤ 3*y+1 := by omega
      have h₁ := Nat.mul_le_mul_left (2^j) h₀
      have h₂ : 1 ≤ 3^(odds j x) := Nat.one_le_pow _ _ (by decide)
      calc
        _ ≤ 2^j*(3*y+1) := by simpa [Nat.mul_assoc] using h₁
        _ = 3*(2^j*y)+2^j := by ring
        _ ≤ 3*(3^odds j x*(x+2^j)) + 2^j*(3^odds j x) :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (by simpa using Nat.mul_le_mul_left (2^j) h₂)
        _ ≤ _ := by nlinarith [Nat.zero_le (2^j*(3^odds j x))]

end OrbitBlocks
