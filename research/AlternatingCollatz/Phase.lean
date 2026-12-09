import Alternation

namespace Alternation
open OMA.S_oeis_a264811 OMA.S_oeis_a265221

def Good3 (n : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ term n k = 1) ∨
  ∃ N P : ℕ, 0 < P ∧ ∀ k ≥ N, term n (k+P) = term n k

theorem one_repeats (b : Bool) : Repeats step (1,b) := by
  cases b
  · exact ⟨6,12,by decide,by decide +kernel⟩
  · exact ⟨3,9,by decide,by decide +kernel⟩

theorem good3_iff (n : ℕ) : Good3 n ↔ Repeats step (n,false) := by
  constructor
  · rintro (⟨k,_,hk⟩ | ⟨N,P,hP,he⟩)
    · apply (shift step _ k).mp
      change (step^[k] (n,false)).1 = 1 at hk
      generalize h : step^[k] (n,false) = s at *
      obtain ⟨v,b⟩ := s
      change v = 1 at hk
      subst v
      exact one_repeats b
    · let state (k : ℕ) := step^[N+k*P] (n,false)
      have val (k : ℕ) : (state k).1 = term n N := by
        change term n (N+k*P) = term n N
        induction k with
        | zero => simp
        | succ k ih => simpa [Nat.succ_mul,←Nat.add_assoc] using
                        (he (N+k*P) (by omega)).trans ih
      obtain ⟨a,b,hab,hs⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (state k).2
      have es : state a = state b := Prod.ext ((val a).trans (val b).symm) hs
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨_,_,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hP) N,es⟩
      · exact ⟨_,_,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hP) N,es.symm⟩
  · rintro ⟨i,j,h,e⟩
    refine Or.inr ⟨i,j-i,by omega,?_⟩
    intro k hk
    unfold term
    apply congrArg Prod.fst
    calc step^[k+(j-i)] (n,false) = step^[k-i+j] (n,false) := by congr 1; omega
         _ = step^[k-i+i] (n,false) := by simp only [Function.iterate_add_apply,e]
         _ = _ := by congr 1; omega

theorem halve_to_odd (n : ℕ) (hn : 0 < n) (b : Bool) :
    ∃ t : ℕ, step^[t] (n,b) = (oddPart n,b) ∧ 0 < oddPart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨t,et,hp⟩ := ih (n/2) (by omega) (by omega)
      have ep : oddPart n = oddPart (n/2) := by rw [oddPart]; simp [he,Nat.ne_of_gt hn]
      have es : step (n,b) = (n/2,b) := by simp [step,even_iff_two_dvd,he]
      exact ⟨t+1,by simpa only [Function.iterate_succ_apply,es,ep] using et,ep ▸ hp⟩
    · have ep : oddPart n = n := by rw [oddPart]; simp [he]
      exact ⟨0,by simp [ep],by simpa only [ep] using hn⟩

theorem odd_iff (n : ℕ) (hn : 0 < n) (b : Bool) :
    Repeats step (n,b) ↔ Repeats step (oddPart n,b) := by
  obtain ⟨t,h,_⟩ := halve_to_odd n hn b
  simpa only [h] using (shift step (n,b) t).symm

theorem other_phase (n : ℕ) (hn : 0 < n) (b : Bool) :
    Repeats step (n,b) ↔ Repeats step (burst n b,!b) := by
  obtain ⟨t,_,e⟩ := burst_reached n hn b
  simpa only [e] using (shift step (n,b) t).symm

theorem five_to_three (n : ℕ) (hn : 0 < n) :
    Repeats T n ↔ Good3 (oddPart (5*oddPart n+1)) :=
  (round_iff n hn).trans (((other_phase n hn true).trans
    (odd_iff (5*oddPart n+1) (by omega) false)).trans (good3_iff _).symm)

theorem three_to_five (n : ℕ) (hn : 0 < n) :
    Good3 n ↔ Repeats T (3*oddPart n+1) :=
  (good3_iff n).trans ((other_phase n hn false).trans (round_iff _ (by simp [burst])).symm)

theorem roots_equivalent :
    (type_of% @OMA.S_oeis_a265221.main) ↔ (type_of% @OMA.S_oeis_a264811.main) := by
  constructor
  · intro h n hn
    exact (three_to_five n hn).mpr (h _ (by omega))
  · intro h n hn
    apply (five_to_three n hn).mpr
    exact h _ (halve_to_odd _ (by omega) false).choose_spec.2

#print axioms roots_equivalent
end Alternation
