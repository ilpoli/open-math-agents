import UniformBounds
namespace DiagonalGrowth
open OMA.S_oeis_a066861 Function Finset

abbrev fan := 14168
abbrev stretch := 18620326

theorem branches (y : ℕ) (hu : y%3 ≠ 0) :
    ∃ B : Finset ℕ, fan ≤ B.card ∧
      ∀ z ∈ B, 0<z ∧ z%3≠0 ∧ f^[40] z=y ∧ z ≤ stretch*y := by
  obtain ⟨B,hB,mem⟩ := pruned_paths 40 10 y (by omega)
  refine ⟨B,hB ▸ block40 y hu,?_⟩
  intro z hz
  obtain ⟨hp,hr,hit,size⟩ := mem z hz
  refine ⟨hp,hr,hit,?_⟩
  norm_num at size
  dsimp [stretch]
  omega

theorem many (d y : ℕ) (hu : y%3≠0) :
    ∃ S : Finset ℕ, fan^d ≤ S.card ∧
      ∀ x ∈ S, 0<x ∧ f^[40*d] x=y ∧ x ≤ stretch^d*y := by
  classical
  induction d generalizing y with
  | zero => exact ⟨{y},by simp,by simp [show 0<y by omega]⟩
  | succ d ih =>
    obtain ⟨B,hB,mem⟩ := branches y hu
    have H (z : ℕ) : ∃ S : Finset ℕ, z∈B →
        fan^d ≤ S.card ∧ ∀ x∈S, 0<x ∧ f^[40*d] x=z ∧ x ≤ stretch^d*z := by
      by_cases h : z∈B
      · obtain ⟨S,hS⟩ := ih z (mem z h).2.1
        exact ⟨S,fun _ => hS⟩
      · exact ⟨∅,by simp [h]⟩
    choose S hS using H
    have disj : (B : Set ℕ).PairwiseDisjoint S := by
      intro z hz w hw hne
      exact Finset.disjoint_left.mpr fun x hx hx' =>
        hne (((hS z hz).2 x hx).2.1.symm.trans (((hS w hw).2 x hx').2.1))
    refine ⟨B.biUnion S,?_,?_⟩
    · rw [card_biUnion disj,pow_succ]
      calc
        fan^d*fan ≤ fan^d*B.card := by gcongr
        _ = ∑ _ ∈ B, fan^d := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun z hz => (hS z hz).1)
    · intro x hx
      obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
      obtain ⟨hp,hit,bound⟩ := (hS z hz).2 x hx
      obtain ⟨_,_,endpt,hzsize⟩ := mem z hz
      refine ⟨hp,?_,?_⟩
      · rw [show 40*(d+1)=40+40*d by omega,iterate_add_apply,hit,endpt]
      · rw [pow_succ,mul_assoc]
        exact bound.trans (Nat.mul_le_mul_left _ hzsize)

/-- An all-index bound for the actual sequence. -/
theorem quantile {n : ℕ} (hn : 0<n) :
    a n ≤ (80*Nat.clog fan n+4)*stretch^(Nat.clog fan n) := by
  classical
  let d := Nat.clog fan n
  let N := (80*d+4)*stretch^d
  have cap (y : ℕ) (unit : y%3≠0) (hy : y≤80*d+4)
      (transfer : ∀ x, 0<x → f^[40*d] x=y → T x) : a n ≤ N := by
    obtain ⟨S,hS,hs⟩ := many d y unit
    have incl : S ⊆ (Finset.range (N+1)).filter T := by
      intro x hx
      obtain ⟨hp,he,hle⟩ := hs _ hx
      have hb : x ≤ N := hle.trans (by dsimp [N]; rw [mul_comm (80*d+4)]; gcongr)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),transfer x hp he⟩
    have hc : n ≤ Nat.count T (N+1) := by
      rw [Nat.count_eq_card_filter_range]
      exact (Nat.le_pow_clog (by decide : 1<fan) n).trans (hS.trans (Finset.card_le_card incl))
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p:=T) (show n-1 < Nat.count T (N+1) by omega))
  by_cases h : (40*d+1)%3=0
  · apply cap (80*d+4) (by omega) (by omega)
    intro x hpos hit
    refine ⟨hpos,40*d+2,by omega,?_⟩
    rw [show 40*d+2-1=40*d+1 by omega,iterate_succ_apply',hit]
    simp only [f]; split <;> omega
  · apply cap (40*d+1) h (by omega)
    intro x hpos hit
    exact ⟨hpos,40*d+1,by omega,by simpa using hit⟩

theorem exponent_bound : stretch^125 < fan^219 := by decide +kernel
end DiagonalGrowth
#print axioms DiagonalGrowth.block25
#print axioms DiagonalGrowth.quantile
#print axioms DiagonalGrowth.exponent_bound
