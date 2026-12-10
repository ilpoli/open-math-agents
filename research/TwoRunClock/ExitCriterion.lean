import TwoRunClock
import CollatzOrbitIntersection

namespace TwoRunClock
open Function
namespace Sieve

theorem upstream_orbit (k n : ℕ) :
    CollatzOrbitIntersection.orbit k n = (T^[k]) n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [CollatzOrbitIntersection.orbit,ih,iterate_succ_apply']; rfl

theorem run (k q : ℕ) (hq : 0<q) :
    (T^[k]) (2^k*q-1) = 3^k*q-1 := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hp := Nat.mul_pos (Nat.pow_pos (by decide : 0 < (2 : ℕ)) : 0 < 2 ^ k) hq
    have h2 : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ]; ring
    have hs : T (2 ^ (k + 1) * q - 1) = 2 ^ k * (3 * q) - 1 := by
      rw [h2, show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ring]
      unfold T
      split <;> omega
    rw [iterate_succ_apply, hs, ih (3*q) (by omega), pow_succ]
    congr 1
    ring

theorem first_odd {k n u : ℕ} (hu : 0<u) (hn : n+1=2^k*u) :
    ∀ i<k, ((T^[i]) n)%2≠0 := by
  intro i hi
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show i+1≤k by omega)
  have he : n+1=2^i*(2*(2^s*u)) := by rw [hn,hs,pow_add,pow_succ]; ring
  have pos : 0<2^s*u := by positivity
  have state := run i (2*(2^s*u)) (by omega)
  rw [←he] at state
  simp only [Nat.add_sub_cancel] at state
  have A : 0<3^i := by positivity
  have B : 3^i*(2*(2^s*u)) = 2*(3^i*(2^s*u)) := by ring
  rw [B] at state
  have C : 0<3^i*(2^s*u) := by positivity
  omega

/-- The good exit supplies a coprime smaller source, including when the
first, half-sized companion itself is a multiple of three. -/
theorem good_exit_scaled {k u : ℕ} (hk : 2≤k) (hu : 0<u) (good : (3^k*u)%4=1) :
    ∃ b, 0<b ∧ b<2^k*u-1 ∧ b%3=2 ∧ 4*(b+1)=3*(2^k*u) ∧
      (T^[k]) b = (T^[k+2]) (2^k*u-1) := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
  let a := 2^s*u
  let v := 3^(s+1)*u
  have ha : 0<a := by dsimp [a]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have N : 2^k*u=4*a := by rw [hs,pow_add]; dsimp [a]; ring
  have P : 3^k*u=3*v := by rw [hs,pow_add]; dsimp [v]; rw [pow_succ]; ring
  have p := run k u hu
  rw [P] at p good
  have m := run (s+1) u hu
  rw [show 2^(s+1)*u=2*a by dsimp [a]; rw [pow_succ]; ring] at m
  change (T^[s+1]) (2*a-1)=v-1 at m
  have s1 : T (2*a-1) = 3*a-1 := by unfold T; split <;> omega
  rw [iterate_succ_apply,s1] at m
  have tail : (T^[2]) (3*v-1) = (T^[2]) (v-1) := by
    change T (T (3*v-1))=T (T (v-1))
    have ev : (3*v-1)%2=0 := by omega
    have ev' : (v-1)%2=0 := by omega
    simp only [T,ev,ev',if_true]
    split <;> split <;> omega
  refine ⟨3*a-1,by omega,by omega,by omega,by omega,?_⟩
  calc
    (T^[k]) (3*a-1) = (T^[2]) ((T^[s]) (3*a-1)) := by rw [hs,iterate_add_apply]
    _ = (T^[2]) (3*v-1) := by rw [m,tail]
    _ = (T^[k+2]) (2^k*u-1) := by rw [Nat.add_comm k 2,iterate_add_apply,p]

theorem good_exit {k u : ℕ} (hk : 2≤k) (hu : 0<u) (good : (3^k*u)%4=1) :
    ∃ b, 0<b ∧ b<2^k*u-1 ∧ b%3=2 ∧
      (T^[k]) b = (T^[k+2]) (2^k*u-1) := by
  obtain ⟨b,hb,lt,unit,_,hit⟩ := good_exit_scaled hk hu good
  exact ⟨b,hb,lt,unit,hit⟩

theorem good_intersection {k u : ℕ} (hk : 2≤k) (hu : 0<u) (good : (3^k*u)%4=1) :
    CollatzOrbitIntersection.MeetsSmaller (2^k*u-1) := by
  obtain ⟨b,hb,lt,unit,hit⟩ := good_exit hk hu good
  exact ⟨b,k+2,k,hb,lt,by omega,by simpa only [upstream_orbit] using hit.symm⟩

/-- For an exact initial climb, the second post-climb state is reachable
by a smaller source within its own date precisely at the good exit. -/
theorem second_date_iff {k u : ℕ} (hk : 2≤k) (hu : 0<u) (odd : u%2=1) :
    (∃ m < 2^k*u-1, ∃ j≤k+2, (T^[j]) m=(T^[k+2]) (2^k*u-1)) ↔ (3^k*u)%4=1 := by
  let n := 2^k*u-1
  have hp : 0<2^k*u := by positivity
  have hn : n+1=2^k*u := by dsimp [n]; omega
  have h3 : 3^k%2=1 := by simp [Nat.pow_mod]
  have hodd : (3^k*u)%2=1 := by rw [Nat.mul_mod,h3,odd]
  have hpos : 0<3^k*u := by positivity
  have state : (T^[k]) n=3^k*u-1 := run k u hu
  have turn : ((T^[k]) n)%2=0 := by rw [state]; omega
  constructor
  · rintro ⟨m,hm,j,hj,hit⟩
    by_contra bad
    have rise : ∀ s<1, ((T^[k+1+s]) n)%2≠0 := by
      intro s hs
      have ez : s=0 := by omega
      rw [ez,Nat.add_zero,iterate_succ_apply',state]
      unfold T; split <;> omega
    exact one_even_clock hk (first_odd hu hn) turn rise m hm j hj hit
  · intro good
    obtain ⟨b,_,lt,_,meet⟩ := good_exit hk hu good
    exact ⟨b,lt,k,by omega,meet⟩

theorem convergence_from_remaining
    (h : ∀ n, n%4608 ∈ CollatzOrbitIntersection.survivors →
      (∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1) →
      CollatzOrbitIntersection.MeetsSmaller n) :
    ∀ n : ℕ, 0<n → ∃ t, CollatzOrbitIntersection.ordinaryOrbit t n=1 := by
  apply CollatzOrbitIntersection.convergence_from_survivors
  intro n hn
  by_cases exc : ∀ k u : ℕ, 2≤k → 0<u → n+1=2^k*u → (3^k*u)%4≠1
  · exact h n hn exc
  · push Not at exc
    obtain ⟨k,u,hk,hu,eq,good⟩ := exc
    have en : n=2^k*u-1 := by omega
    rw [en]
    exact good_intersection hk hu good

#print axioms second_date_iff
#print axioms convergence_from_remaining
end Sieve
end TwoRunClock
