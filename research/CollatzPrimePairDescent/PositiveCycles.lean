import CycleBounds
import SieveMinimum
namespace A340420Search
open Function OMA.S_oeis_a340420

theorem positive_period {n p : ℕ} (hn : 0<n) (hp : 0<p) (cyc : jump^[p] n=n) :
    401≤p ∧ 253≤growthCount n p := by
  classical
  have H : IsPeriodicPt jump p n := cyc
  have fixed0 : IsFixedPt jump 0 := by decide +kernel
  have zeroP := fixed0.isPeriodicPt p
  have never0 (i : ℕ) : jump^[i] n ≠ 0 := by
    induction i with
    | zero => exact hn.ne'
    | succ i ih =>
      rw [iterate_succ_apply']
      intro hit
      exact ih ((H.apply_iterate i).eq_of_apply_eq_same zeroP hp (hit.trans fixed0.eq.symm))
  let P (v : ℕ) := ∃ i, jump^[i] n=v
  have hP : ∃ v, P v := ⟨n,0,rfl⟩
  let m := Nat.find hP
  obtain ⟨j,hj⟩ := Nat.find_spec hP
  change jump^[j] n=m at hj
  have hm0 := never0 j
  have hm1 : jump^[j] n≠1 := by
    intro eq
    apply never0 (j+1)
    rw [iterate_succ_apply',eq]
    decide +kernel
  have big : 1 < m := hj ▸ (show 1 < jump^[j] n by omega)
  have low (i : ℕ) : m ≤ jump^[i] m :=
    Nat.find_min' hP ⟨i+j,by rw [iterate_add_apply,hj]⟩
  have mlarge := minimum_large big low
  exact small_cycle hp cyc (fun i _ => (Nat.le_of_lt mlarge).trans (Nat.find_min' hP ⟨i,rfl⟩))

theorem through_100000 {n : ℕ} (hn : 0<n) (bound : n ≤ 100000) : reaches n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,by simpa using one⟩
    rcases descent_or_candidate (by omega : 1 < n) with ⟨i,pos,lt⟩|⟨k,rfl,c⟩
    · exact iter_back i n (ih _ lt pos (lt.le.trans bound))
    obtain ⟨i,lt⟩ := pair_drop (by omega) c
    by_cases pos : 0<jump^[i] (4*k+3)
    · exact iter_back i _ (ih _ lt pos (lt.le.trans bound))
    · have zero : jump^[i] (4*k+3)=0 := by omega
      have before (j x : ℕ) (hx : 0<x) (ended : jump^[j] x=0) : reaches x := by
        induction j generalizing x with
        | zero => exact False.elim (hx.ne' ended)
        | succ j ih =>
          by_cases h : x=1
          · exact ⟨0,by simpa using h⟩
          · exact jump_back (ih _ (jump_pos (by omega)) (by simpa only [iterate_succ_apply] using ended))
      exact before i _ (by omega) zero

end A340420Search
#print axioms A340420Search.positive_period
#print axioms A340420Search.through_100000
