import SmallSource
import CostFloor

/-! No common forward deadline works for descent on blocks of consecutive
starts, even with arbitrary time on the smaller block's trajectories. -/
namespace TargetIntervals
open Function TwoRunClock TwoRunClock.Replay TernaryAncestors TejonasGao

private theorem to_shortcut (b : ℕ) (odd : b%2=1) (H : ℕ) :
    ∀ x, collatz^[H] x=b → ∃ j, T^[j] x=b := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    intro x hit
    cases H with
    | zero => exact ⟨0,hit⟩
    | succ k =>
      rw [iterate_succ_apply] at hit
      by_cases ev : x%2=0
      · obtain ⟨j,hj⟩ := ih k (by omega) (collatz x) hit
        exact ⟨j+1,by rw [iterate_succ_apply]; simpa [T,collatz,ev] using hj⟩
      · have pe : (3*x+1)%2=0 := by omega
        have first : collatz x=3*x+1 := by simp [collatz,ev]
        cases k with
        | zero => simp [first] at hit;omega
        | succ k =>
          rw [iterate_succ_apply,first] at hit
          obtain ⟨j,hj⟩ := ih k (by omega) (collatz (3*x+1)) hit
          exact ⟨j+1,by rw [iterate_succ_apply]; simpa [T,collatz,ev,pe] using hj⟩

private theorem cycle (s : ℕ) : T^[s] 1=1 ∨ T^[s] 1=2 := by
  induction s with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with H|H <;> rw [H]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- Every smaller block has a member whose orbit misses every member of
the chosen block through original date K, for every visitor clock. -/
theorem unrestricted_block_delay (L K low : ℕ) :
    ∃ x : ℕ, low < x ∧ (∀ i ≤ L, ∃ t, T^[t] (x+i)=1) ∧
      ∀ z, 0 < z → z < x → ∃ i ≤ L, ∀ j u, u ≤ L → ∀ k ≤ K, T^[j] (z+i) ≠ T^[k] (x+u) := by
  classical
  let time (n : ℕ) := if h : ∃ t, T^[t] n=1 then Nat.find h else 0
  let B := (Finset.range (low+1)).sup time
  obtain ⟨C,J,cost⟩ := uniform_cost L
  obtain ⟨h,t,m,jm,ybig,shape,mp,mu,odd,gain,path⟩ := cheap_source (K+B) (C+1) (by omega)
  let y := 2^h
  obtain ⟨a,H,size,_,run⟩ := cost m mu
  have asmall : a+L < y := by
    change (C+1)*m < y at gain
    rw [Nat.add_mul,one_mul] at gain;omega
  have apos : 0 < a := by
    have := run 0 (Nat.zero_le _)
    by_cases start : H=0
    · simpa [start] using (show 0 < collatz^[H] (a+0) from this.1.symm ▸ mp)
    · have h0 := this.2 0 (by omega);simpa using (mp.trans h0)
  let reaches (n : ℕ) := ∃ j, T^[j] n=y
  let block (n : ℕ) := 0 < n ∧ ∀ i ≤ L, reaches (n+i)
  have ex : ∃ a, block a := by
    refine ⟨a,apos,?_⟩
    intro i hi
    obtain ⟨j,ends⟩ := to_shortcut m odd H _ (run i hi).1
    exact ⟨jm+j,by rw [iterate_add_apply,ends,path]⟩
  let x := Nat.find ex
  have good : block x := Nat.find_spec ex
  have xl : x+L < y := by
    have le : x ≤ a := Nat.find_min' ex (show block a from ⟨apos,fun i hi => by
      obtain ⟨j,ends⟩ := to_shortcut m odd H _ (run i hi).1
      exact ⟨jm+j,by rw [iterate_add_apply,ends,path]⟩⟩)
    omega
  have late (u i : ℕ) (hu : u ≤ L) (hit : T^[i] (x+u)=y) : K+B < i := by
    obtain ⟨v,hv,safe⟩ := CostFloor.one_expensive_or_large (x+u) 0 (K+B) 1 t (by decide)
    have h0 : v=0 := by omega
    rw [h0,Nat.add_zero,←shape] at safe
    rcases safe i hit with many|large
    · exact many.trans_le (odds_le _ _)
    · simp only [Nat.zero_add,Nat.one_mul] at large
      change x+L < 2^h at xl;omega
  have conv (i : ℕ) (hi : i ≤ L) : ∃ j, T^[j] (x+i)=1 := by
    obtain ⟨k,ends⟩ := good.2 i hi
    exact ⟨h+k,by rw [iterate_add_apply,ends];simpa [y] using halvings h 1⟩
  have aboveLow : low < x := by
    by_contra! less
    have c0 : ∃ j, T^[j] x=1 := by simpa using conv 0 (Nat.zero_le _)
    have end1 : T^[time x] x=1 := by simpa [time,c0] using Nat.find_spec c0
    have early : time x ≤ B := Finset.le_sup (f:=time) (Finset.mem_range.mpr (by omega : x < low+1))
    obtain ⟨i,hi⟩ := good.2 0 (Nat.zero_le _)
    have li := late 0 i (Nat.zero_le _) hi
    simp only [Nat.add_zero] at hi
    have after : T^[i-time x] 1=y := by
      rw [←end1,←iterate_add_apply,Nat.sub_add_cancel (by omega),hi]
    have small := cycle (i-time x)
    change 2 < y at ybig;omega
  refine ⟨x,aboveLow,conv,?_⟩
  intro z zp zx
  by_contra! all
  apply Nat.find_min ex zx
  refine ⟨zp,?_⟩
  intro i hi
  obtain ⟨j,u,hu,k,hk,equal⟩ := all i hi
  obtain ⟨v,hit⟩ := good.2 u hu
  have time_lt := late u v hu hit
  refine ⟨(v-k)+j,?_⟩
  rw [iterate_add_apply,equal,←iterate_add_apply,Nat.sub_add_cancel (by omega),hit]

#print axioms unrestricted_block_delay
end TargetIntervals
