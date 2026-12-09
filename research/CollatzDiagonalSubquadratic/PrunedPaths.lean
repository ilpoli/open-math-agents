import OMAStatements.S_oeis_a066861
namespace DiagonalGrowth
open OMA.S_oeis_a066861 Function Finset

/-- Count the paths with at least s odd moves. -/
def pruned : ℕ → ℕ → ℕ → ℕ
  | 0, s, y => if s=0 ∧ y%3≠0 then 1 else 0
  | k+1, s, y => pruned k s (2*y) + if y%3=2 then pruned k (s-1) ((2*y-1)/3) else 0

theorem pruned_paths (k s y : ℕ) (hy : 0<y) :
    ∃ S : Finset ℕ, S.card = pruned k s y ∧
      ∀ x ∈ S, 0 < x ∧ x%3≠0 ∧ f^[k] x=y ∧ 3^s*x ≤ 2^k*y := by
  induction k generalizing s y with
  | zero =>
    by_cases h : s=0 ∧ y%3≠0
    · obtain ⟨rfl,hm⟩ := h
      exact ⟨{y},by simp [pruned,hm],by simpa using And.intro hy hm⟩
    · exact ⟨∅,by simp [pruned,h],by simp⟩
  | succ k ih =>
    have evenstep : f (2*y) = y := by simp [f]
    obtain ⟨A,hA,hAx⟩ := ih s (2*y) (by omega)
    have evenmem : ∀ x ∈ A, 0<x ∧ x%3≠0 ∧ f^[k+1] x=y ∧ 3^s*x ≤ 2^(k+1)*y := by
      intro x hx
      obtain ⟨hp,hu,hit,hsize⟩ := hAx x hx
      refine ⟨hp,hu,by rw [iterate_succ_apply',hit,evenstep],?_⟩
      convert hsize using 1 <;> ring
    by_cases h : y%3=2
    · let z := (2*y-1)/3
      have hz : 0<z := by dsimp [z]; omega
      have hzodd : z%2=1 := by dsimp [z]; omega
      have hzval : 3*z+1=2*y := by dsimp [z]; omega
      have oddstep : f z=y := by simp [f,show z%2≠0 by omega,hzval]
      obtain ⟨B,hB,hBx⟩ := ih (s-1) z hz
      have hd : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb => by
        have a := (hAx x ha).2.2.1
        have b := (hBx x hb).2.2.1
        omega
      refine ⟨A∪B, by simp [card_union_of_disjoint hd,hA,hB,pruned,h,z], ?_⟩
      intro x hx
      rcases mem_union.mp hx with ha|hb
      · exact evenmem x ha
      obtain ⟨hp,hu,hit,hsize⟩ := hBx x hb
      refine ⟨hp,hu,by rw [iterate_succ_apply',hit,oddstep],?_⟩
      have p : 3^s ≤ 3*3^(s-1) := by cases s <;> simp [pow_succ,mul_comm]
      calc
        3^s*x ≤ (3*3^(s-1))*x := by gcongr
        _ = 3*(3^(s-1)*x) := by ring
        _ ≤ 3*(2^k*z) := by gcongr
        _ ≤ 2^(k+1)*y := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (2^k) (show 3*z ≤ 2*y by omega)]
    · exact ⟨A,by simpa [pruned,h] using hA,evenmem⟩
end DiagonalGrowth
