import OMAStatements.S_oeis_a276202

/-!
For the Collatz semiprime problem A276202, a different prime ancestor for each
terminating prime at least five suffices. Section 3, equation (1), of
https://rstation.ai/problems/collatz/papers/233/v1 is a candidate analytic
input when D=1. The source assumes ordinary RH for the prime estimates.
The arithmetic estimates remain explicit hypotheses of the Lean theorems below.

The first-arrival and suffix-count lemmas are reused from the research
accompanying https://github.com/lefttosolve2/open-math-agents/pull/229799.
The suffix observation was recorded by @perturbedmuffin and @sbkoth.
-/


namespace CollatzSemiprimeCounts

open OMA.S_oeis_a276202 ArithmeticFunction Finset Function

def count (x t : ℕ) : ℕ :=
  ((range t).filter fun i => cardFactors (collatz^[i] x) = 2).card

def firstHit (x t : ℕ) : Prop :=
  collatz^[t] x = 1 ∧ ∀ i < t, collatz^[i] x ≠ 1

theorem count_tail (x t : ℕ) :
    count x (t + 1) = count (collatz x) t + if cardFactors x = 2 then 1 else 0 := by
  simp only [count, card_filter, sum_range_succ', iterate_succ_apply, iterate_zero_apply]
  rfl

theorem count_append (x s t : ℕ) :
    count x (s + t) = count x s + count (collatz^[s] x) t := by
  simp only [count, card_filter, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm s i, iterate_add_apply]

theorem realizes_below {x t n : ℕ} (hx : 0 < x) (h : firstHit x t) (hn : n ≤ count x t) :
    ∃ k, 0 < k ∧ HasSemiprimeCount k n := by
  induction t generalizing x with
  | zero =>
    have hn0 : n = 0 := by simpa [count] using hn
    exact ⟨x, hx, 0, h.1, h.2, by simp [hn0]⟩
  | succ t ih =>
    by_cases he : n = count x (t+1)
    · exact ⟨x, hx, t+1, h.1, h.2, he.symm⟩
    have hp : 0 < collatz x := by unfold collatz; split <;> omega
    have ht : firstHit (collatz x) t := by
      refine ⟨?_, fun i hi => ?_⟩
      · simpa only [iterate_succ_apply] using h.1
      · simpa only [iterate_succ_apply] using h.2 (i+1) (by omega)
    apply ih hp ht
    rw [count_tail] at hn he
    split at hn <;> split at he <;> omega

theorem unbounded_iff_all :
    (∀ n, ∃ x t, 0 < x ∧ firstHit x t ∧ n ≤ count x t) ↔
      (∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ HasSemiprimeCount k n) := by
  constructor
  · intro hu n
    obtain ⟨x,t,hx,ht,hn⟩ := hu n
    exact realizes_below hx ht hn
  · intro ha n
    obtain ⟨x,hx,t,ht,hmin,hcount⟩ := ha n
    exact ⟨x,t,hx,⟨ht,hmin⟩,le_of_eq hcount.symm⟩

private theorem from_one (i : ℕ) :
    collatz^[i] 1 = 1 ∨ collatz^[i] 1 = 4 ∨ collatz^[i] 1 = 2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

theorem firstHit_append {x a s t : ℕ} (ha : 4 < a) (hs : collatz^[s] x = a)
    (ht : firstHit a t) : firstHit x (s+t) := by
  have append (u : ℕ) : collatz^[s+u] x = collatz^[u] a := by
    rw [Nat.add_comm s u, iterate_add_apply, hs]
  refine ⟨(append t).trans ht.1, ?_⟩
  intro i hi hone
  by_cases his : i < s
  · have hh : collatz^[s-i] 1 = a := by
      rw [← hone, ← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ s), hs]
    rcases from_one (s-i) with h | h | h <;> omega
  · have hi' : i = s+(i-s) := by omega
    exact ht.2 (i-s) (by omega) ((append (i-s)).symm.trans (hi' ▸ hone))

end CollatzSemiprimeCounts

/-!
Prime ancestors and semiprime counts on ordinary Collatz trajectories.
The hypothesis uses the shortcut clock. It is needed only for primes
at least five whose ordinary trajectory reaches one.
-/
namespace CollatzPrimeAncestors
open OMA.S_oeis_a276202 CollatzSemiprimeCounts Function ArithmeticFunction

def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3*n+1)/2

private theorem lift_shortcut (n t : ℕ) :
    ∃ j, collatz^[j] n = shortcut^[t] n := by
  induction t generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨j,hj⟩ := ih (shortcut n)
    rw [iterate_succ_apply]
    by_cases h : n%2=0
    · exact ⟨j+1, by simpa [iterate_succ_apply, collatz, shortcut, h] using hj⟩
    · have h2 : (3*n+1)%2=0 := by omega
      have hh : collatz (collatz n) = shortcut n := by simp [collatz,shortcut,h,h2]
      exact ⟨(j+1)+1, by simpa only [iterate_succ_apply,hh] using hj⟩

private theorem double_path {p q : ℕ} (hp : p%2=1) (hne : q ≠ p)
    (reach : ∃ t, shortcut^[t] q=p) :
    ∃ j, 0<j ∧ collatz^[j] (2*q)=2*p := by
  obtain ⟨t,ht⟩ := reach
  obtain ⟨j,hj⟩ := lift_shortcut q t
  have h := hj.trans ht
  cases j with
  | zero => exact (hne h).elim
  | succ j =>
    rw [iterate_succ_apply'] at h
    have preimage (x : ℕ) (e : collatz x = p) : x = 2*p := by
      unfold collatz at e
      split at e <;> omega
    have prev := preimage _ h
    refine ⟨j+1,by omega,?_⟩
    simpa [iterate_succ_apply, collatz] using prev

theorem all_counts_of_prime_ancestors
    (anc : ∀ p : ℕ, p.Prime → 5 ≤ p → (∃ t, firstHit p t) →
      ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ≠ p ∧ ∃ t, shortcut^[t] q = p) :
    ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ HasSemiprimeCount k n := by
  have build (n : ℕ) : ∃ p t : ℕ, p.Prime ∧ 5 ≤ p ∧
      firstHit (2*p) t ∧ n ≤ count (2*p) t := by
    induction n with
    | zero =>
      refine ⟨5,6,by decide,by decide,⟨by decide,?_⟩,Nat.zero_le _⟩
      intro i hi
      interval_cases i <;> decide
    | succ n ih =>
      obtain ⟨p,t,hp,h5,ht,hn⟩ := ih
      have first : ∃ s, firstHit p s := by
        cases t with
        | zero => have h := ht.1; simp at h
        | succ s =>
          have he : collatz (2*p) = p := by simp [collatz]
          exact ⟨s,by simpa only [iterate_succ_apply,he] using ht.1,
            fun i hi => by simpa only [iterate_succ_apply,he] using ht.2 (i+1) (by omega)⟩
      obtain ⟨q,hq,hq5,hne,hreach⟩ := anc p hp h5 first
      have odd := hp.odd_of_ne_two (by omega)
      obtain ⟨j,hj,hpath⟩ := double_path (Nat.odd_iff.mp odd) hne hreach
      have sem : cardFactors (2*q) = 2 := by
        rw [cardFactors_mul (by decide) hq.ne_zero,
          cardFactors_apply_prime Nat.prime_two,cardFactors_apply_prime hq]
      refine ⟨q,j+t,hq,hq5,firstHit_append (by omega) hpath ht,?_⟩
      rw [count_append,hpath]
      cases j with
      | zero => omega
      | succ j => rw [count_tail,if_pos sem]; omega
  apply unbounded_iff_all.mp
  intro n
  obtain ⟨p,t,_,h5,ht,hn⟩ := build n
  exact ⟨2*p,t,by omega,ht,hn⟩

open Filter
open scoped Topology
noncomputable section
open Classical

/-- All starts in (X, 2X] whose shortcut trajectory visits p. -/
def visits (p X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter (fun m => ∃ j, shortcut^[j] m = p)

def integerMass (p X : ℕ) : ℝ := ((visits p X).card : ℝ) / X

def primeMass (p X : ℕ) : ℝ :=
  Real.log X / X * (((visits p X).filter Nat.Prime).card : ℝ)

/-- Only subsequential positive integer mass and a vanishing prime sampling
error are required. The latter is the fixed-target, D=1 use of equation (1)
of "Prime factors of Collatz predecessors". -/
theorem all_counts_of_sampling
    (positive : ∀ p : ℕ, p.Prime → 5 ≤ p → (∃ t, firstHit p t) →
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ X : ℕ in atTop, c ≤ integerMass p X)
    (sample : ∀ p : ℕ, p.Prime → 5 ≤ p → (∃ t, firstHit p t) →
      Tendsto (fun X => primeMass p X - integerMass p X) atTop (𝓝 0)) :
    type_of% @OMA.S_oeis_a276202.main := by
  apply all_counts_of_prime_ancestors
  intro p hp h5 hit
  obtain ⟨c,hc,many⟩ := positive p hp h5 hit
  have close := (tendsto_order.mp (sample p hp h5 hit)).1 (-c) (by linarith)
  obtain ⟨X,⟨hlarge,hpos⟩,hlower⟩ :=
    ((many.and_eventually (eventually_ge_atTop p)).and_eventually close).exists
  have mass : 0 < primeMass p X := by linarith
  have nonempty : ((visits p X).filter Nat.Prime).Nonempty := by
    by_contra h
    simp [primeMass,Finset.not_nonempty_iff_eq_empty.mp h] at mass
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨hvisit,hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrange,hpath⟩ := Finset.mem_filter.mp hvisit
  have hx := (Finset.mem_Ioc.mp hrange).1
  exact ⟨q,hprime,by omega,by omega,hpath⟩

/-- Predecessor density at a single cutoff, on the same shortcut clock. -/
def cumulative (p X : ℕ) : ℝ :=
  (((Finset.Ioc 0 X).filter (fun m => ∃ j, shortcut^[j] m = p)).card : ℝ) / X

private theorem octave_identity (p X : ℕ) (hX : 0 < X) :
    integerMass p X = 2*cumulative p (2*X) - cumulative p X := by
  let f := fun m => ∃ j, shortcut^[j] m = p
  have split : (Finset.Ioc 0 (2*X)).filter f =
      (Finset.Ioc 0 X).filter f ∪ (Finset.Ioc X (2*X)).filter f := by
    rw [← Finset.filter_union,Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
  have disj : Disjoint ((Finset.Ioc 0 X).filter f) ((Finset.Ioc X (2*X)).filter f) :=
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have size := congrArg Finset.card split
  rw [Finset.card_union_of_disjoint disj] at size
  change (((Finset.Ioc X (2*X)).filter f).card : ℝ) / X =
    2 * ((((Finset.Ioc 0 (2*X)).filter f).card : ℝ) / (2*X : ℕ)) -
    (((Finset.Ioc 0 X).filter f).card : ℝ) / X
  rw [size]
  push_cast
  field_simp
  ring

/-- With positive natural densities for fixed prime targets, the sole extra
input is the fixed-target error estimate for prime sampling. -/
theorem all_counts_of_fixed_target_limits
    (density : ∀ p : ℕ, p.Prime → 5 ≤ p → (∃ t, firstHit p t) →
      ∃ d : ℝ, 0 < d ∧ Tendsto (cumulative p) atTop (𝓝 d))
    (sample : ∀ p : ℕ, p.Prime → 5 ≤ p → (∃ t, firstHit p t) →
      Tendsto (fun X => primeMass p X - integerMass p X) atTop (𝓝 0)) :
    type_of% @OMA.S_oeis_a276202.main := by
  apply all_counts_of_sampling _ sample
  intro p hp h5 hit
  obtain ⟨d,hd,lim⟩ := density p hp h5 hit
  have doubling : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun X h => by omega⟩
  have oct : Tendsto (integerMass p) atTop (𝓝 d) := by
    have h := ((lim.comp doubling).const_mul 2).sub lim
    rw [show 2*d-d=d by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact (octave_identity p X hX).symm
  exact ⟨d/2, by positivity, ((tendsto_order.mp oct).1 (d/2) (by linarith)).frequently.mono
    (fun _ hx => hx.le)⟩

end
#print axioms all_counts_of_prime_ancestors
#print axioms all_counts_of_sampling
#print axioms all_counts_of_fixed_target_limits
end CollatzPrimeAncestors
