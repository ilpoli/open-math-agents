import Verifier
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1

/-! Ordinary Collatz time, shortcut time and the registered obstruction to boundedness. -/
namespace TerrasOrder
open OMA.S_oeis_a126241 Function CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1

def clock (n k : ℕ) := k + oddSteps n k

def departures (p n t : ℕ) := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = p)).card

theorem departures_succ (p n t : ℕ) : departures p n (t+1) =
    departures p n t + (if collatzStep^[t] n % 2=p then 1 else 0) := by
  by_cases h : collatzStep^[t] n % 2 = p <;> simp [h,departures, Finset.range_add_one, Finset.filter_insert]

theorem clock_zero (n : ℕ) : clock n 0 = 0 := by simp [clock,oddSteps]

theorem clock_succ (n k : ℕ) : clock n (k+1) =
    clock n k + 1 + (if T^[k] n % 2=1 then 1 else 0) := by
  unfold clock
  rw [OMA.A126241H1.oddSteps_succ]
  omega

theorem clock_mono (n : ℕ) : StrictMono (clock n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [clock_succ]
  omega

theorem clock_spec (n k : ℕ) :
    collatzStep^[clock n k] n = T^[k] n ∧
    departures 0 n (clock n k) = k ∧ departures 1 n (clock n k) = oddSteps n k := by
  induction k with
  | zero => simp [clock_zero,departures,oddSteps]
  | succ k ih =>
    obtain ⟨vx, evs, ods⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with ev | od
    · simp only [clock_succ, Nat.add_zero, departures_succ, iterate_succ_apply', vx,
        OMA.A126241H1.oddSteps_succ, ev, if_true, evs, ods, collatzStep_even ev, T,
        Nat.zero_ne_one, if_false, and_self]
    · have ne : ¬T^[k] n % 2=0 := by omega
      have mid : collatzStep^[clock n k + 1] n = 3*T^[k] n + 1 := by
        rw [iterate_succ_apply',vx,collatzStep_odd od]
      have midEven : (3*T^[k] n + 1)%2=0 := by omega
      rw [clock_succ,if_pos od]
      constructor
      · rw [iterate_succ_apply',mid,collatzStep_even midEven,iterate_succ_apply']
        simp [T,ne]
      · simp only [departures_succ, mid, midEven, vx, od, if_true, if_false,
          evs, ods, Nat.add_zero, OMA.A126241H1.oddSteps_succ, and_self, Nat.one_ne_zero, Nat.zero_ne_one]

theorem clock_covers (n t : ℕ) : ∃ k, t=clock n k ∨
    (t=clock n k+1 ∧ T^[k] n % 2=1) := by
  induction t with
  | zero => exact ⟨0,Or.inl (clock_zero n).symm⟩
  | succ t ih =>
    obtain ⟨k, a | ⟨b,od⟩⟩ := ih
    · by_cases od : T^[k] n % 2=1
      · exact ⟨k,Or.inr ⟨by omega,od⟩⟩
      · exact ⟨k+1,Or.inl (by simp [clock_succ, a, od])⟩
    · exact ⟨k+1,Or.inl (by simp [clock_succ,b,od])⟩

def hard (n : ℕ) : Prop :=
  n%128=27 ∨ n%128=31 ∨ n%128=39 ∨ n%128=47 ∨ n%128=63 ∨ n%128=71 ∨
  n%128=79 ∨ n%128=91 ∨ n%128=95 ∨ n%128=103 ∨ n%128=111 ∨ n%128=123 ∨ n%128=127

theorem ordinary_floor {n d : ℕ} (h : ∀ i≤d, n≤T^[i] n) :
    ∀ s≤clock n d, n≤collatzStep^[s] n := by
  intro s hs
  obtain ⟨i,eq | ⟨eq,od⟩⟩ := clock_covers n s
  · rw [eq,(clock_spec n i).1]
    exact h i ((clock_mono n).le_iff_le.mp (by omega))
  · have low := h i ((clock_mono n).le_iff_le.mp (by omega))
    rw [eq,iterate_succ_apply',(clock_spec n i).1,collatzStep_odd od]
    omega

theorem ordinary_obstruction_iff_bounded : H2 ↔
    ∃ M : ℕ, 10000≤M ∧ ∀ u n, n ∈ exceptions u → hard n → n<M := by
  constructor
  · rintro ⟨M,base,exclude⟩
    refine ⟨M,base,?_⟩
    intro u n mem residue
    by_contra! large
    obtain ⟨hn,first,_,miss⟩ := mem_exceptions.mp mem
    let d := depth u
    let t := clock n d
    have low : ∀ s≤t, n≤collatzStep^[s] n := by
      apply ordinary_floor
      intro i hi
      rcases lt_or_eq_of_le hi with lt | rfl
      · by_cases z : i=0
        · simp [z]
        · exact ((OMA.A126241H1.main n hn d).2 first).2 i (by omega) lt
      · exact miss
    obtain ⟨_,ev,od⟩ := clock_spec n d
    have hit : 3^departures 1 n t < 2^departures 0 n t := by
      change 3^departures 1 n (clock n d) < 2^departures 0 n (clock n d)
      rw [ev,od]
      exact first.1
    apply exclude n t large residue low hit
    have p := upper_prefix_bound n t low
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (low t le_rfl)).trans p) (by omega)
  · rintro ⟨M,base,small⟩
    refine ⟨M,base,?_⟩
    intro n t large residue low
    dsimp only
    intro hit _
    change 3^departures 1 n t < 2^departures 0 n t at hit
    obtain ⟨k,ck,contract⟩ : ∃ k, clock n k≤t ∧ 3^oddSteps n k<2^k := by
      obtain ⟨k,eq | ⟨eq,od⟩⟩ := clock_covers n t
      · exact ⟨k,by omega,by simpa only [eq,(clock_spec n k).2.1,(clock_spec n k).2.2] using hit⟩
      · have ne : ¬ T^[k] n % 2=0 := by omega
        rw [eq,departures_succ,departures_succ,(clock_spec n k).1,if_pos od,if_neg ne,
          Nat.add_zero,(clock_spec n k).2.1,(clock_spec n k).2.2,pow_succ] at hit
        simp only [Nat.add_zero] at hit
        exact ⟨k,by omega,by omega⟩
    have ex : ∃ j, 3^oddSteps n j<2^j := ⟨k,contract⟩
    let j := Nat.find ex
    have first : IsCoefTime n j :=
      ⟨Nat.find_spec ex, fun e he => le_of_not_gt (Nat.find_min ex he)⟩
    have hj : j≤k := Nat.find_min' ex contract
    have floor := low (clock n j) (((clock_mono n).monotone hj).trans ck)
    rw [(clock_spec n j).1] at floor
    let u := oddSteps n j
    have hd : j=depth u := crossing_depth first
    have mem : n ∈ exceptions u := mem_exceptions.mpr (by rw [←hd]; exact ⟨by omega,first,rfl,floor⟩)
    exact (Nat.not_lt.mpr large) (small u n mem residue)

#print axioms ordinary_obstruction_iff_bounded
end TerrasOrder
