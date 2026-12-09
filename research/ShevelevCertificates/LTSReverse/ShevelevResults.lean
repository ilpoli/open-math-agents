import LTSReverse.ShevelevFinite
import LTSReverse.ShevelevClock

namespace Shevelev
open Function OMA.S_oeis_a261690

theorem raw_cycle_cutoff {p n : ℕ} (hp : 0<p) (hn : ¬3 ∣ n)
    (hbig : 4<n) (cycle : step^[p] n=n) :
    190537 ≤ divisions p n ∧ 492531 ≤ p :=
  raw_period_of_range through_ten_billion hp hn hbig cycle

theorem finite_original {n : ℕ} (hn : ¬ 3 ∣ n) (hb : n<15*10^9) :
    Reaches step 1 n := by
  by_cases h : n%3=1
  · have eq : n=E (n/3) := by unfold E; omega
    exact eq ▸ (iff_return _).mpr (through_ten_billion _ (by omega))
  · have eq : step n=E (2*n/3) := by unfold step E; split_ifs <;> omega
    obtain ⟨t,ht⟩ := (iff_return _).mpr (through_ten_billion (2*n/3) (by omega))
    exact ⟨t+1,by rw [iterate_succ_apply,eq]; exact ht⟩

end Shevelev
#print axioms Shevelev.raw_cycle_cutoff
#print axioms Shevelev.finite_original
