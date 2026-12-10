import PositiveReplay

/-! A block of bounded-odd-cost predecessors needs an expansion factor at
least the block length near the ternary reference 1. -/
namespace TargetIntervals.CostFloor
open Function TwoRunClock TwoRunClock.Replay TernaryAncestors

private theorem residue_in_block (x L M : ℕ) (large : L+1<M) :
    ∃ i≤L, (x+i)%M=0 ∨ L+1≤(x+i)%M := by
  by_cases done : x%M=0 ∨ L+1≤x%M
  · exact ⟨0,Nat.zero_le _,by simpa using done⟩
  let i := L+1-x%M
  have eq : x%M+i=L+1 := by dsimp [i];omega
  have lt : i<M := by dsimp [i];omega
  refine ⟨i,by dsimp [i];omega,Or.inr ?_⟩
  rw [Nat.add_mod,Nat.mod_eq_of_lt lt,eq,Nat.mod_eq_of_lt large]

/-- Visitor times are arbitrary. Only the number of odd departures is bounded. -/
theorem one_expensive_or_large (x L K r t : ℕ) (width : L+1<3^r) :
    let y := 1+3^(K+r)*t
    ∃ i≤L, ∀ j, (T^[j]) (x+i)=y → K<odds j (x+i) ∨ (L+1)*y≤x+i := by
  let M := 3^r
  obtain ⟨i,hi,res⟩ := residue_in_block x L M width
  refine ⟨i,hi,?_⟩
  intro j hit
  by_cases many : K<odds j (x+i)
  · exact Or.inl many
  right
  let o := odds j (x+i)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (by omega : o≤K)
  let q := M*(3^s*t)
  have shape : 3^(K+r)*t=3^o*q := by rw [hs];dsimp [q,M];rw [pow_add,pow_add];ring
  obtain ⟨p,pp,_,lift,gain⟩ := pull (f:=1) (by decide) (by rw [←shape];exact hit :
    (T^[j]) (x+i)=1+3^(odds j (x+i))*q)
  have rem : (x+i)%M=p%M := by
    rw [lift,show 2^j*q=M*(2^j*(3^s*t)) by dsimp [q];ring,Nat.add_mul_mod_self_left]
  rw [rem] at res
  have big : L+1≤p := by
    by_contra! h
    have pe : p%M=p := Nat.mod_eq_of_lt (by omega)
    rw [pe] at res;omega
  have factor : (L+1)*3^o≤2^j := by
    have h := Nat.mul_le_mul_left (3^o) big
    change 3^o*p≤2^j*1 at gain
    rw [Nat.mul_one] at gain
    rw [Nat.mul_comm];exact h.trans gain
  change (L+1)*(1+3^(K+r)*t)≤x+i
  rw [shape,lift]
  nlinarith only [big,Nat.mul_le_mul_right q factor]

#print axioms one_expensive_or_large
end TargetIntervals.CostFloor
