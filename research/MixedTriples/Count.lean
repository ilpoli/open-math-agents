import Barrier

namespace MixedTriple
open Finset
open scoped Classical

/-- Count unsolved two-clock comparisons in a rectangular block of lifts.
The parameter q runs through a complete binary residue system; u runs through
L successive lifts. Distinct (q,u) give different starting triples. -/
theorem unresolved_block (h L : ℕ) :
    ((univ : Finset (Fin (2^h))).filter (fun x => ¬ Fuse h x.val (x.val+1))).card *
      (L-2*(7+h+1)^2) ≤
    ∑ q : Fin (2^h), ((range L).filter
      (fun u => ¬ Resolved (7+h) (37+64*q.val+64*2^h*u))).card := by
  classical
  let Q := (univ : Finset (Fin (2^h))).filter (fun q => BothOpen (7+h) (37+64*q.val))
  rw [← cylinder_count h]
  change Q.card * _ ≤ _
  rw [← Nat.nsmul_eq_mul,← Finset.sum_const]
  apply le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  intro q hq
  have f := (cylinder h q.val).mp (Finset.mem_filter.mp hq).2
  have bound := resolved_per_class h q.val L f
  have part := Finset.card_filter_add_card_filter_not (s:=range L)
    (fun u => Resolved (7+h) (37+64*q.val+64*2^h*u))
  rw [Finset.card_range] at part
  omega

#print axioms unresolved_block
end MixedTriple
