import OMAStatements.S_oeis_a264811
import OMAStatements.S_oeis_a265221

namespace Alternation
open OMA.S_oeis_a264811 OMA.S_oeis_a265221

def Repeats {α : Type*} (f : α → α) (x : α) : Prop :=
  ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x

theorem shift {α : Type*} (f : α → α) (x : α) (a : ℕ) :
    Repeats f (f^[a] x) ↔ Repeats f x := by
  constructor
  · rintro ⟨i,j,h,e⟩
    exact ⟨i+a,j+a,by omega,by simpa only [Function.iterate_add_apply] using e⟩
  · rintro ⟨i,j,h,e⟩
    refine ⟨i,j,h,?_⟩
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm i a,
      Nat.add_comm j a, Function.iterate_add_apply, Function.iterate_add_apply, e]

theorem samples {α : Type*} {f : α → α} {x : α} (rep : Repeats f x) (t : ℕ → ℕ) :
    ∃ i j : ℕ, i < j ∧ f^[t i] x = f^[t j] x := by
  obtain ⟨i,j,h,e⟩ := rep
  have bound (k : ℕ) : ∃ q : Fin j, f^[k] x = f^[(q : ℕ)] x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < j
      · exact ⟨⟨k,hk⟩,rfl⟩
      obtain ⟨q,hq⟩ := ih (k-j+i) (by omega)
      refine ⟨q,?_⟩
      calc f^[k] x = f^[k-j+j] x := by congr 1; omega
           _ = f^[k-j+i] x := by simp only [Function.iterate_add_apply, e]
           _ = _ := hq
  choose q hq using bound
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => q (t k))
  have eqv : f^[t a] x = f^[t b] x := (hq _).trans (he ▸ (hq _).symm)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h,eqv⟩
  · exact ⟨b,a,h,eqv.symm⟩

def burst (n : ℕ) (b : Bool) := (if b then 5 else 3) * oddPart n + 1

theorem burst_reached (n : ℕ) (hn : 0 < n) (b : Bool) :
    ∃ t : ℕ, 0 < t ∧ step^[t] (n,b) = (burst n b,!b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨t,ht,et⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨t+1,by omega,?_⟩
      have es : step (n,b) = (n/2,b) := by simp [step,even_iff_two_dvd,he]
      have ep : oddPart n = oddPart (n/2) := by rw [oddPart]; simp [he, Nat.ne_of_gt hn]
      simpa only [Function.iterate_succ_apply, es, burst,ep] using et
    · refine ⟨1,by decide,?_⟩
      have ep : oddPart n = n := by rw [oddPart]; simp [he]
      cases b <;> simp [burst,ep,step,even_iff_two_dvd,he]

theorem round_reached (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ step^[t] (n,true) = (T n,true) := by
  obtain ⟨a,ha,ea⟩ := burst_reached n hn true
  obtain ⟨b,hb,eb⟩ := burst_reached (burst n true) (by simp [burst]) false
  refine ⟨b+a,by omega,?_⟩
  rw [Function.iterate_add_apply,ea]
  exact eb

private noncomputable def duration (n : ℕ) : ℕ :=
  if h : 0 < n then (round_reached n h).choose else 1

private noncomputable def clock (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => duration (T^[k] n) + clock n k

theorem round_iff (n : ℕ) (hn : 0 < n) :
    Repeats T n ↔ Repeats step (n,true) := by
  have pos (k : ℕ) : 0 < T^[k] n := by
    induction k with
    | zero => exact hn
    | succ k _ => rw [Function.iterate_succ_apply']; simp [T]
  have dur (k : ℕ) := (round_reached _ (pos k)).choose_spec
  have sample_eq (k : ℕ) : step^[clock n k] (n,true) = (T^[k] n,true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [clock,Function.iterate_add_apply,ih,Function.iterate_succ_apply']
      simpa [duration,pos] using (dur k).2
  have inc : StrictMono (clock n) := strictMono_nat_of_lt_succ fun k => by
    have hh := (dur k).1
    simp only [clock,duration,dif_pos (pos k)]
    omega
  constructor
  · rintro ⟨i,j,h,e⟩
    exact ⟨_,_,inc h,by rw [sample_eq,sample_eq,e]⟩
  · intro h
    obtain ⟨i,j,hi,eq⟩ := samples h (clock n)
    exact ⟨i,j,hi,by simpa only [sample_eq,Prod.mk.injEq,and_true] using eq⟩

end Alternation
