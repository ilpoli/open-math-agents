import PowerTargets
import Quick

/-! No common forward deadline suffices, even on terminating survivor seeds
and even with unlimited time for every smaller coprime visitor. -/
namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Sieve TwoRunClock.Replay CollatzOrbitIntersection

private theorem small_times (low : ℕ) :
    ∃ B, ∀ n ≤ low, (∃ t, (T^[t]) n=1) → ∃ t ≤ B, (T^[t]) n=1 := by
  induction low with
  | zero =>
    by_cases h : ∃ t, (T^[t]) 0=1
    · obtain ⟨t,ht⟩ := h; exact ⟨t,fun n hn _ => ⟨t,le_rfl,by simpa [show n=0 by omega] using ht⟩⟩
    · exact ⟨0,fun n hn hit => False.elim (h (by simpa [show n=0 by omega] using hit))⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : ∃ t, (T^[t]) (k+1)=1
    · obtain ⟨t,ht⟩ := h
      refine ⟨B+t,?_⟩
      intro n hn hit
      by_cases last : n=k+1
      · exact ⟨t,by omega,last ▸ ht⟩
      · obtain ⟨u,hu,eq⟩ := hB n (by omega) hit; exact ⟨u,by omega,eq⟩
    · refine ⟨B,?_⟩
      intro n hn hit
      by_cases last : n=k+1
      · exact (h (last ▸ hit)).elim
      · exact hB n (by omega) hit

private theorem cycle_bound (t : ℕ) : (T^[t]) 1=1 ∨ (T^[t]) 1=2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

private theorem follows {n y j i : ℕ} (hit : (T^[j]) n=y) (hi : i≤j) :
    (T^[j-i]) ((T^[i]) n)=y := by
  rw [←iterate_add_apply,Nat.sub_add_cancel hi,hit]

/-- The selected source reaches a power of two after more than K odd steps.
Through that date it has no intersection with any smaller coprime source. -/
def Protected (n K : ℕ) : Prop :=
  (∃ t, (T^[t]) n=1) ∧ ∃ j h : ℕ, 2 < 2^h ∧ K < odds j n ∧ (T^[j]) n=2^h ∧
    ∀ i≤j, ∀ m < n, m%3≠0 → ∀ b : ℕ, (T^[b]) m≠(T^[i]) n

theorem convergent_survivor (K low : ℕ) :
    ∃ n : ℕ, low < n ∧ n%4608∈survivors ∧ Protected n K := by
  classical
  obtain ⟨B,early⟩ := small_times low
  obtain ⟨h,gt,⟨m,jm,mp,less,mu,k⟩,floor⟩ := by
    exact power_target (K+B+9)
  let y := 2^h
  let ancestor := fun x : ℕ => 0 < x ∧ x%3≠0 ∧ ∃ t, (T^[t]) x=y
  have witnesses : ∃ x, ancestor x := ⟨m,mp,mu,_,k⟩
  let n := Nat.find witnesses
  obtain ⟨np,unit,j,arrive⟩ := Nat.find_spec witnesses
  change 0 < n at np
  change n%3≠0 at unit
  change (T^[j]) n=y at arrive
  have smaller : n < y := lt_of_le_of_lt (Nat.find_min' witnesses (show ancestor m from ⟨mp,mu,_,k⟩)) less
  have expensive := floor n smaller unit j arrive
  have jl := odds_le j n
  have first : ∀ i≤j, ∀ m < n, m%3≠0 → ∀ b : ℕ, (T^[b]) m≠(T^[i]) n := by
    intro i hi x lt xu b meets
    apply Nat.find_min witnesses lt
    refine ⟨by omega,xu,j-i+b,?_⟩
    rw [iterate_add_apply T (j-i) b,meets]; exact follows arrive hi
  have stop : ∃ t, (T^[t]) n=1 := by
    refine ⟨h+j,?_⟩
    rw [iterate_add_apply T h j,arrive]; simpa [y] using halvings h 1
  have delay : ∀ i ≤ j, (T^[i]) n≠1 := by
    intro i hi one
    have e := follows arrive hi
    rw [one] at e
    rcases cycle_bound (j-i) with h1|h2 <;> change 2<y at gt <;> omega
  have big : 1<n := by have := delay 0 (Nat.zero_le _); change n≠1 at this; omega
  have high : low<n := by
    by_contra! hlow
    obtain ⟨t,ht,eq⟩ := early n hlow stop
    exact delay t (by omega) eq
  have mem : n%4608∈survivors := by
    by_contra out
    obtain ⟨x,i,b,hi,_,lt,xu,meet⟩ := quick_outside big unit out
    exact first i (by omega) x lt xu b (by simpa only [upstream_orbit] using meet.symm)
  exact ⟨n,high,mem,stop,j,h,gt,by omega,arrive,first⟩

private theorem finite_choice {P : ℕ → ℕ → Prop} (rows : List ℕ)
    (down : ∀ r k l, k≤l → P r l → P r k)
    (hits : ∀ k, ∃ r∈rows, P r k) : ∃ r∈rows, ∀ k, P r k := by
  induction rows with
  | nil => simpa using hits 0
  | cons a rest ih =>
    by_cases all : ∀ k, P a k
    · exact ⟨a,by simp,all⟩
    push Not at all
    obtain ⟨bad,miss⟩ := all
    have left (k : ℕ) : ∃ r∈rest, P r k := by
      obtain ⟨r,mem,h⟩ := hits (k+bad)
      rcases List.mem_cons.mp mem with rfl|ok
      · exact (miss (down _ bad _ (by omega) h)).elim
      · exact ⟨r,ok,down _ k _ (by omega) h⟩
    obtain ⟨r,hm,h⟩ := ih left
    exact ⟨r,List.mem_cons_of_mem _ hm,h⟩

theorem fixed_survivor :
    ∃ r∈survivors, ∀ K, ∃ n : ℕ, K < n ∧ n%4608=r ∧ Protected n K := by
  apply finite_choice survivors
  · intro r k l hl h
    obtain ⟨n,nl,eq,stop,j,t,gt,odds,hit,no⟩ := h
    exact ⟨n,by omega,eq,stop,j,t,gt,by omega,hit,no⟩
  · intro k
    obtain ⟨n,hi,mem,p⟩ := convergent_survivor k k
    exact ⟨n%4608,mem,n,hi,rfl,p⟩

#print axioms convergent_survivor
#print axioms fixed_survivor
end TernaryAncestors
