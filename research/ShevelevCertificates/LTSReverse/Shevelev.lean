import OMAStatements.S_oeis_a261690

/-! First-return coordinates for Shevelev's deterministic inverse iteration. -/
namespace Shevelev
open Function
open OMA.S_oeis_a261690 (step)

def R (v : ℕ) : ℕ :=
  if v%3=0 then 4*(v/3) else if v%3=1 then v/3 else 2*(v/3)+1

def E (v : ℕ) := 3*v+1

def clock (v : ℕ) := if v%3=0 then 3 else if v%3=1 then 1 else 2

def Reaches (f : ℕ → ℕ) (b x : ℕ) := ∃ k, f^[k] x=b

theorem returns (v : ℕ) : step^[clock v] (E v)=E (R v) := by
  by_cases h : v%3=0
  · simp only [clock,h,if_true,R,E]
    change step (step (step (3*v+1)))=3*(4*(v/3))+1
    unfold step
    split_ifs <;> omega
  by_cases h1 : v%3=1
  · rw [show clock v=1 by unfold clock; split_ifs <;> omega,iterate_one]
    unfold step R E
    split_ifs <;> omega
  · rw [show clock v=2 by unfold clock; split_ifs <;> omega]
    change step (step (3*v+1))=3*(R v)+1
    unfold step R
    split_ifs <;> omega

theorem before {v i : ℕ} (hv : 0<v) (hi : i<clock v) : step^[i] (E v)≠1 := by
  by_cases h0 : v%3=0
  · have hi' : i<3 := by simpa [clock,h0] using hi
    have e : step (E v)=2*(3*v+1) := by unfold step E; split_ifs <;> omega
    interval_cases i
    · change 3*v+1≠1; omega
    · rw [iterate_one,e]; omega
    · change step (step (E v))≠1
      rw [e]; unfold step; split_ifs <;> omega
  · by_cases h1 : v%3=1
    · have eq : i=0 := by unfold clock at hi; split_ifs at hi <;> omega
      subst i; change 3*v+1≠1; omega
    · have lt : i<2 := by unfold clock at hi; split_ifs at hi <;> omega
      interval_cases i
      · change 3*v+1≠1; omega
      · rw [iterate_one]; unfold step E; split_ifs <;> omega

theorem iff_return (v : ℕ) : Reaches step 1 (E v) ↔ Reaches R 0 v := by
  constructor
  · rintro ⟨k,h⟩
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hz : v=0
      · exact ⟨0,hz⟩
      have le : clock v ≤ k := by by_contra! hh; exact before (by omega) hh h
      have pos : 0<clock v := by unfold clock; split_ifs <;> decide
      have tail : step^[k-clock v] (E (R v))=1 := by
        rw [←returns,←iterate_add_apply,Nat.sub_add_cancel le]
        exact h
      obtain ⟨t,ht⟩ := ih (k-clock v) (by omega) (R v) tail
      exact ⟨t+1,by simpa only [iterate_succ_apply] using ht⟩
  · rintro ⟨k,h⟩
    induction k generalizing v with
    | zero =>
      change v=0 at h
      exact ⟨0,by simp [h,E]⟩
    | succ k ih =>
      rw [iterate_succ_apply] at h
      obtain ⟨t,ht⟩ := ih _ h
      exact ⟨t+clock v,by rw [iterate_add_apply,returns]; exact ht⟩

theorem exact_reformulation : (type_of% @OMA.S_oeis_a261690.main) ↔ ∀ v, Reaches R 0 v := by
  constructor
  · intro h v
    exact (iff_return v).mp (h (E v) (by unfold E; omega))
  · intro h n hn
    by_cases h1 : n%3=1
    · have eq : n=E (n/3) := by unfold E; omega
      exact eq ▸ (iff_return _).mpr (h _)
    · have eq : step n=E (2*n/3) := by unfold step E; split_ifs <;> omega
      obtain ⟨t,ht⟩ := (iff_return _).mpr (h (2*n/3))
      exact ⟨t+1,by rw [iterate_succ_apply,eq]; exact ht⟩

end Shevelev

#print axioms Shevelev.exact_reformulation
