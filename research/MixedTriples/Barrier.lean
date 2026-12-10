import Clocks

namespace MixedTriple
open Function Finset

def MeetBy (H x y : ℕ) : Prop := ∃ i ≤ H, ∃ j ≤ H, shortcut^[i] x=shortcut^[j] y

def Resolved (H n : ℕ) : Prop := MeetBy H (2*n+1) (2*n) ∨ MeetBy H (2*n+1) (2*n+2)

open scoped Classical in
theorem resolved_per_class (h q L : ℕ) (f : ¬Fuse h (16+27*q) (16+27*q+1)) :
    ((range L).filter (fun u => Resolved (7+h) (37+64*q+64*2^h*u))).card ≤
      2*(7+h+1)^2 := by
  classical
  let H := 7+h
  let n := 37+64*q
  have unresolved : BothOpen H n := (cylinder h q).mpr f
  let S (y : ℕ) := (range L).filter (fun u => MeetBy H (2*n+1+2^H*u) (y+2^H*u))
  have small {y : ℕ} (hy : ¬ Fuse H (2*n+1) y) : (S y).card ≤ (H+1)^2 :=
    exceptional_lifts hy _ (fun u hu => (mem_filter.mp hu).2)
  have incl : (range L).filter (fun u => Resolved (7+h) (37+64*q+64*2^h*u)) ⊆ S (2*n) ∪ S (2*n+2) := by
    intro u hu
    obtain ⟨hl,hit⟩ := mem_filter.mp hu
    have e : 2*(37+64*q+64*2^h*u)=2*n+2^H*u := by
      dsimp [n,H]; rw [pow_add]; ring
    simp only [Resolved,e,show 2*n+2^H*u+1=2*n+1+2^H*u by omega,
      show 2*n+2^H*u+2=2*n+2+2^H*u by omega] at hit
    rcases hit with a|b
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,b⟩)
  have card := (card_le_card incl).trans (card_union_le _ _)
  have both := Nat.add_le_add (small unresolved.1) (small unresolved.2)
  exact (card.trans both).trans_eq (by dsimp [H]; omega)

private theorem constant {b : ℕ → Prop} (inv : ∀ x, b x ↔ b (shortcut x)) (h x : ℕ) :
    b x ↔ b (shortcut^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (inv x).trans (ih _)

/-- The actual labels, including the convergence label, on this slice reduce
to one adjacent pair on a fixed progression modulo 27. -/
theorem mixed_labels (b : ℕ → Prop) (inv : ∀ x, b x ↔ b (shortcut x)) (q : ℕ) :
    ((b (74+128*q) ↔ b (76+128*q)) ∧ ¬ (b (74+128*q) ↔ b (75+128*q))) ↔
      ¬ (b (17+27*q) ↔ b (16+27*q)) := by
  have A := (shortcut_dyadic_shift_with_count 7 74 q).1
  have B := (shortcut_dyadic_shift_with_count 7 75 q).1
  have C := (shortcut_dyadic_shift_with_count 7 76 q).1
  change shortcut^[7] (74+128*q) = 17+27*q at A
  change shortcut^[7] (75+128*q) = 16+27*q at B
  change shortcut^[7] (76+128*q) = 17+27*q at C
  rw [constant inv 7 (74+128*q),constant inv 7 (75+128*q),constant inv 7 (76+128*q),A,B,C]
  simp

#print axioms resolved_per_class
#print axioms mixed_labels
end MixedTriple
