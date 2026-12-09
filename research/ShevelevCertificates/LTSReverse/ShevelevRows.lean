import LTSReverse.Shevelev
import OMAReductions.R_oeis_a342842_R1

namespace Shevelev
open Function
local notation "A" => OMA.S_oeis_a342842.step

/-- Two of the ternary branches trace an A342842 row. The third is
exactly where that row encounters a multiple of three. -/
theorem row_walk {v : ℕ} (hv : 0<v) (hit : Reaches R 0 v) :
    ∃ k, 3 ∣ A^[k] (2*v+1) := by
  obtain ⟨k,hk⟩ := hit
  induction k generalizing v with
  | zero => change v=0 at hk; omega
  | succ k ih =>
    by_cases h : v%3=1
    · exact ⟨0,by change 3 ∣ 2*v+1; omega⟩
    rw [iterate_succ_apply] at hk
    have pos : 0<R v := by unfold R; split_ifs <;> omega
    obtain ⟨j,hj⟩ := ih pos hk
    by_cases h0 : v%3=0
    · have eq : A^[2] (2*v+1)=2*R v+1 := by
        change A (A (2*v+1))=2*R v+1
        unfold OMA.S_oeis_a342842.step R
        split_ifs <;> omega
      exact ⟨j+2,by rwa [iterate_add_apply,eq]⟩
    · have eq : A (2*v+1)=2*R v+1 := by
        unfold OMA.S_oeis_a342842.step R; split_ifs <;> omega
      exact ⟨j+1,by rwa [iterate_succ_apply,eq]⟩

/-- Shevelev's conjecture suffices for row finiteness in Air-crypto's
A342842 reduction. -/
theorem row_finiteness (h : type_of% @OMA.S_oeis_a261690.main) :
    OMA.R_oeis_a342842_R1.H1 := by
  intro p hp
  have pos : 0<4*p-2 := by omega
  obtain ⟨j,hj⟩ := row_walk pos (exact_reformulation.mp h (4*p-2))
  have eq : A^[2] (6*p-2)=2*(4*p-2)+1 := by
    change A (A (6*p-2))=2*(4*p-2)+1
    unfold OMA.S_oeis_a342842.step; split_ifs <;> omega
  exact ⟨j+2,by change 3 ∣ A^[j+2] (6*p-2); rwa [iterate_add_apply,eq]⟩

end Shevelev
#print axioms Shevelev.row_finiteness
