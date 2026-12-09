import TwoOdd

namespace TwoOdd
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified : (List.range 1025).all checkShape = true := by decide +kernel

theorem classification {q m y a b : ℕ} (hq : Odd q) (hm : Odd m) (hy : Odd y) (hlt : m < y)
    (u : q*m+1=2^a*y) (v : q*y+1=2^b*m) (bound : a+b ≤ 1024) :
    (q=5 ∧ m=1 ∧ y=3) ∨ (q=181 ∧ m=27 ∧ y=611) ∨ (q=181 ∧ m=35 ∧ y=99) := by
  have ok := List.all_eq_true.mp verified (a+b) (List.mem_range.mpr (by omega))
  have hl := checked hq hm hlt u v ok
  simp only [listed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hl
  have cap := (shape hq.pos hm.pos hlt u v).2.2
  have small : a < 8 := by
    by_contra! h
    have hh : 256 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  obtain ⟨z,hz⟩ := hy
  rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> interval_cases a <;> norm_num at u ⊢ <;> omega

theorem five_cycle : OMA.S_mo_456471.hasNontrivialCycle 5 :=
  actual_cycle (q:=5) (m:=1) (y:=3) (a:=1) (b:=4) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem one_eighty_one_cycle : OMA.S_mo_456471.hasNontrivialCycle 181 :=
  actual_cycle (q:=181) (m:=27) (y:=611) (a:=3) (b:=12) (by decide) (by decide)
    (by decide) (by decide) (by decide)

#print axioms classification
#print axioms five_cycle
#print axioms one_eighty_one_cycle
end TwoOdd
