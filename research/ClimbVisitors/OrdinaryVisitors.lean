import Visitors
import FormalConjectures.Wikipedia.CollatzConjecture

/-! Bounded smaller-visitor searches measured on the registered ordinary Collatz map. -/

namespace ClimbVisitors
open CollatzConjecture Function

def ordinaryOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => (if n%2=0 then 0 else 1) + ordinaryOddCount t (collatzStep n)

private theorem ordinary_even {m : ℕ} (h : m%2=0) :
    collatzStep m = m/2 := by simp [collatzStep,Nat.even_iff,h]

private theorem ordinary_odd {m : ℕ} (h : m%2≠0) :
    collatzStep m = 3*m+1 := by simp [collatzStep,Nat.even_iff,h]

private theorem two_steps {m : ℕ} (h : m%2≠0) :
    collatzStep (collatzStep m) = shortcut m := by
  rw [ordinary_odd h, ordinary_even (show (3*m+1)%2=0 by omega)]
  simp [shortcut,h]

private theorem compress (t m : ℕ) (odd : (collatzStep^[t] m)%2=1) :
    ∃ k, shortcut^[k] m=collatzStep^[t] m ∧ oddCount k m=ordinaryOddCount t m := by
  induction t using Nat.strong_induction_on generalizing m with
  | h t ih =>
    cases t with
    | zero => exact ⟨0,rfl,rfl⟩
    | succ t =>
      by_cases hm : m%2=0
      · have eq : shortcut m=collatzStep m := by simp [shortcut,hm,ordinary_even hm]
        rw [iterate_succ_apply] at odd ⊢
        obtain ⟨k,hk,hc⟩ := ih t (by omega) _ odd
        exact ⟨k+1,by rw [iterate_succ_apply,eq,hk],by simpa [oddCount,ordinaryOddCount,hm,eq] using hc⟩
      cases t with
      | zero => rw [iterate_one,ordinary_odd hm] at odd; omega
      | succ t =>
        have even : (collatzStep m)%2=0 := by rw [ordinary_odd hm]; omega
        rw [iterate_succ_apply,iterate_succ_apply,two_steps hm] at odd ⊢
        obtain ⟨k,hk,hc⟩ := ih t (by omega) _ odd
        exact ⟨k+1,by rw [iterate_succ_apply,hk],by
          simp only [oddCount,ordinaryOddCount,if_neg hm,if_pos even,zero_add,two_steps hm,hc]⟩

/-- On arbitrarily long prefixes satisfying the two registered residue filters, no smaller
positive start can join an observed odd state within a fixed excess odd-step budget. -/
theorem ordinary_witnesses (H D : ℕ) : ∃ n : ℕ,
    2^(H+5) ≤ n+1 ∧ n+1 < 2^(H+5)*3^(D+2) ∧ n%32=31 ∧ n%9=1 ∧
    ∀ j ≤ H, n ≤ collatzStep^[2*j] n ∧ (collatzStep^[2*j] n)%2=1 ∧
      ∀ m < n, ∀ t, collatzStep^[t] m = collatzStep^[2*j] n → j+D < ordinaryOddCount t m := by
  obtain ⟨n,lo,hi,r2,r3,sites⟩ := witnesses H D
  have clock (j : ℕ) (hj : j ≤ H) : collatzStep^[2*j] n=shortcut^[j] n := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ho := (sites j (by omega)).2.1
      rw [show 2*(j+1)=(2*j+1)+1 by omega,iterate_succ_apply',iterate_succ_apply',ih (by omega),
          two_steps (by omega),iterate_succ_apply']
  refine ⟨n,lo,hi,r2,r3,fun j hj => ?_⟩
  rw [clock j hj]
  obtain ⟨floor,odd,protectedAt⟩ := sites j hj
  refine ⟨floor,odd,fun m hm t hit => ?_⟩
  obtain ⟨k,hk,hc⟩ := compress t m (hit ▸ odd)
  rw [←hc]
  exact protectedAt m hm k (hk.trans hit)

#print axioms ordinary_witnesses
end ClimbVisitors
