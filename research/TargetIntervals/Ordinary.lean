import BlockDelay
import Root

/-! Block descent and the impossibility of a uniform forward deadline,
both stated for the ordinary Collatz map. -/
namespace TargetIntervals
open Function TejonasGao TwoRunClock

private def commonState (w : ℕ) := if w%2=0 then w/2 else w

private theorem synchronize (k n : ℕ) :
    ∃ j≤k+1, T^[j] n=commonState (collatz^[k] n) := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    cases k with
    | zero =>
      by_cases ev : n%2=0
      · exact ⟨1,by omega,by simp [commonState,T,ev]⟩
      · exact ⟨0,by omega,by simp [commonState,ev]⟩
    | succ k =>
      by_cases ev : n%2=0
      · obtain ⟨j,le,eq⟩ := ih k (by omega) (collatz n)
        exact ⟨j+1,by omega,by rw [iterate_succ_apply,iterate_succ_apply];simpa [T,collatz,ev] using eq⟩
      · have pe : (3*n+1)%2=0 := by omega
        have first : collatz n=3*n+1 := by simp [collatz,ev]
        cases k with
        | zero => exact ⟨1,by omega,by simp [commonState,T,first,ev,pe]⟩
        | succ k =>
          obtain ⟨j,le,eq⟩ := ih k (by omega) (collatz (3*n+1))
          refine ⟨j+1,by omega,?_⟩
          rw [iterate_succ_apply T,iterate_succ_apply collatz,iterate_succ_apply collatz,first]
          simpa [T,collatz,ev,pe] using eq

private theorem expand_steps (k n : ℕ) : ∃ t, collatz^[t] n=T^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨t,eq⟩ := ih (T n)
    by_cases ev : n%2=0
    · exact ⟨t+1,by rw [iterate_succ_apply,iterate_succ_apply];simpa [T,collatz,ev] using eq⟩
    · have pe : (3*n+1)%2=0 := by omega
      refine ⟨(t+1)+1,?_⟩
      rw [iterate_succ_apply,iterate_succ_apply,iterate_succ_apply]
      simpa [T,collatz,ev,pe] using eq

theorem ordinary_block_delay (L K low : ℕ) :
    ∃ x : ℕ, low < x ∧ (∀ i≤L, Reaches (x+i) 1) ∧
      ∀ z, 0<z → z<x → ∃ i≤L, ∀ j u, u≤L → ∀ k≤K, collatz^[j] (z+i)≠collatz^[k] (x+u) := by
  obtain ⟨x,large,conv,late⟩ := unrestricted_block_delay L (K+1) low
  refine ⟨x,large,?_,?_⟩
  · intro i hi
    obtain ⟨k,hit⟩ := conv i hi
    obtain ⟨t,eq⟩ := expand_steps k (x+i)
    exact ⟨t,eq.trans hit⟩
  · intro z zp zx
    obtain ⟨i,hi,miss⟩ := late z zp zx
    refine ⟨i,hi,?_⟩
    intro j u hu k hk eq
    obtain ⟨p,_,left⟩ := synchronize j (z+i)
    obtain ⟨q,qt,right⟩ := synchronize k (x+u)
    exact miss p u hu q (by omega) (left.trans ((congrArg commonState eq).trans right.symm))

private theorem extends_to_one {v : ℕ} (hit : Reaches v 1) (j : ℕ) :
    Reaches (collatz^[j] v) 1 := by
  obtain ⟨h,hh⟩ := hit
  have cycle (k : ℕ) : collatz^[3*k] 1=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih];decide
  refine ⟨3*j+h-j,?_⟩
  rw [←iterate_add_apply,Nat.sub_add_cancel (by omega),iterate_add_apply,hh,cycle]

theorem ordinary_block_criterion (L : ℕ) :
    (∀ n, 0<n → Reaches n 1) ↔
      ∀ x, 1<x → ∃ z, 0<z ∧ z<x ∧ ∀ i≤L, ∃ u≤L, ∃ j k,
        collatz^[j] (z+i)=collatz^[k] (x+u) := by
  constructor
  · intro all x hx
    refine ⟨1,by decide,hx,?_⟩
    intro i hi
    obtain ⟨j,one⟩ := all (1+i) (by omega)
    obtain ⟨k,other⟩ := all x (by omega)
    exact ⟨0,Nat.zero_le _,j,k,by simpa using one.trans other.symm⟩
  · intro step
    apply bounded_gaps_iff.mpr
    refine ⟨L,0,?_⟩
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro pos
      by_cases first : x=1
      · exact ⟨0,Nat.zero_le _,0,by simp [first]⟩
      obtain ⟨z,zp,zx,cover⟩ := step x (by omega)
      obtain ⟨i,hi,one⟩ := ih z zx zp
      obtain ⟨u,hu,j,k,eq⟩ := cover i hi
      obtain ⟨t,tail⟩ := extends_to_one one j
      refine ⟨u,hu,t+k,?_⟩
      rw [iterate_add_apply,←eq,tail]

#print axioms ordinary_block_delay
#print axioms ordinary_block_criterion
end TargetIntervals
