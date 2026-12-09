import LeastFailure
namespace A340420Search
open OMA.S_oeis_a340420 Function
def possible (x : ℕ) : Bool :=
  if x≤31 then decide (up x)
  else decide (x%2=1 ∧ Nat.gcd x (Nat.factorial 31)=1)

theorem possible_of_up {x : ℕ} (h : up x) : possible x=true := by
  unfold possible
  split
  · exact decide_eq_true h
  · rename_i hx
    apply decide_eq_true
    exact ⟨h.1,h.2.coprime_iff_not_dvd.mpr (fun bad => hx (h.2.dvd_factorial.mp bad))⟩

/-- At a residue that might be prime, both possible continuations must drop. -/
def branchesDrop (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x<n)
  | j+1, x => decide (x<n) || (branchesDrop n j (x/2) &&
      (!possible x || branchesDrop n j ((3*x+1)/2)))

theorem branches_sound {n j x : ℕ} (h : branchesDrop n j x=true) :
    ∃ i : ℕ, jump^[i] x<n := by
  induction j generalizing x with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ j ih =>
    rw [branchesDrop,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,of_decide_eq_true h⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨hD,hU⟩ := h
    have H : branchesDrop n j (jump x)=true := by
      by_cases prime : up x
      · simpa [jump,prime,possible_of_up prime] using hU
      · simpa [jump,prime] using hD
    obtain ⟨i,hit⟩ := ih H
    exact ⟨i+1,by simpa only [iterate_succ_apply] using hit⟩

def goodKey (k : ℕ) : Bool :=
  !(possible (4*k+3) && possible (6*k+5)) || branchesDrop (4*k+3) 32 (4*k+3)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite_test : (List.range 25000).all goodKey = true := by decide +kernel

theorem pair_drop {k : ℕ} (hk : k<25000) (c : candidate k) :
    ∃ i, jump^[i] (4*k+3)<4*k+3 := by
  have t := List.all_eq_true.mp finite_test k (List.mem_range.mpr hk)
  have p := possible_of_up (show up (4*k+3) from ⟨by omega,c.1⟩)
  have q := possible_of_up (show up (6*k+5) from ⟨by omega,c.2.1⟩)
  exact branches_sound (by simpa [goodKey,p,q] using t : branchesDrop (4*k+3) 32 (4*k+3)=true)

theorem minimum_large {n : ℕ} (hn : 1<n) (low : ∀ i, n ≤ jump^[i] n) : 100000<n := by
  by_contra! h
  rcases descent_or_candidate hn with ⟨i,_,hlt⟩|⟨k,rfl,c⟩
  · exact (low i).not_gt hlt
  obtain ⟨i,hlt⟩ := pair_drop (by omega) c
  exact (low i).not_gt hlt
end A340420Search
#print axioms A340420Search.minimum_large
