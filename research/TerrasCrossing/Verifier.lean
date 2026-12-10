import Order

namespace TerrasOrder
open OMA.S_oeis_a126241 Function

structure Trace where
  value : ℕ
  odds : ℕ
  clear : Bool

def trace (n : ℕ) : ℕ → Trace
  | 0 => ⟨n, 0, true⟩
  | k+1 =>
    let s := trace n k
    ⟨T s.value, s.odds + (if s.value%2=1 then 1 else 0),
     s.clear && decide (2^k ≤ 3^s.odds)⟩

theorem trace_spec (n k : ℕ) :
    (trace n k).value = T^[k] n ∧ (trace n k).odds = oddSteps n k ∧
    ((trace n k).clear = true ↔ ∀ e<k, 2^e ≤ 3^oddSteps n e) := by
  induction k with
  | zero => simp [trace, oddSteps]
  | succ k ih =>
    obtain ⟨vx, ox, cx⟩ := ih
    simp only [trace, vx, ox, iterate_succ_apply', OMA.A126241H1.oddSteps_succ,
      Bool.and_eq_true, decide_eq_true_eq, cx, Nat.forall_lt_succ_right, true_and]

def limit (u : ℕ) := min (ceiling u) (2^79*u^17/3)

def badAt (n u : ℕ) : Bool :=
  let d := depth u
  let s := trace n d
  decide (2≤n) && s.clear && decide (s.odds=u) && decide (3^u<2^d) && decide (n ≤ s.value)

def exceptions (u : ℕ) : Finset ℕ :=
  (Finset.range (limit u+1)).filter (fun n => badAt n u = true)

theorem mem_exceptions {n u : ℕ} : n ∈ exceptions u ↔
    2≤n ∧ IsCoefTime n (depth u) ∧ oddSteps n (depth u)=u ∧ n≤T^[depth u] n := by
  obtain ⟨vx,ox,cx⟩ := trace_spec n (depth u)
  simp only [exceptions, Finset.mem_filter, Finset.mem_range, badAt, Bool.and_eq_true,
    decide_eq_true_eq, vx, ox, cx]
  constructor
  · rintro ⟨_, ⟨⟨⟨hn, clear⟩, hu⟩, hit⟩, miss⟩
    exact ⟨hn, ⟨by simpa only [hu] using hit, clear⟩, hu, miss⟩
  · rintro ⟨hn, first, hu, miss⟩
    obtain ⟨_, small, poly⟩ := counterexample_bound hn first miss
    rw [hu] at small poly
    have cap : n≤limit u := le_min small (by omega)
    exact ⟨by omega, ⟨⟨⟨hn, first.2⟩, hu⟩, by simpa only [hu] using first.1⟩, miss⟩

theorem bounded_scan (u : ℕ) : limit u ≤ 2^79*u^17/3 := min_le_right _ _

theorem terras_iff_empty : (type_of% @OMA.S_oeis_a126241.main) ↔ ∀ u, exceptions u = ∅ := by
  constructor
  · intro h u
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn, first, _, miss⟩ := mem_exceptions.mp hn
    exact (Nat.not_lt.mpr miss) (((h n hn _).mpr first).2.1)
  · intro empty
    have drops : ∀ n, 2≤n → ∀ d, IsCoefTime n d → T^[d] n < n := by
      intro n hn d first
      by_contra! miss
      let u := oddSteps n d
      have hd : d=depth u := crossing_depth first
      have mem : n ∈ exceptions u := mem_exceptions.mpr (by rw [←hd]; exact ⟨hn,first,rfl,miss⟩)
      simpa [empty] using mem
    intro n hn d
    constructor
    · intro drop
      have hit := (OMA.A126241H1.main n hn d).1 drop
      have ex : ∃ k, 3^oddSteps n k < 2^k := ⟨d,hit⟩
      have first : IsCoefTime n (Nat.find ex) :=
        ⟨Nat.find_spec ex, fun e he => le_of_not_gt (Nat.find_min ex he)⟩
      have le := Nat.find_min' ex hit
      have eq : Nat.find ex = d := by
        by_contra ne
        have prior := drop.2.2 _ (((OMA.A126241H1.main n hn _).2 first).1) (by omega)
        exact (Nat.not_lt.mpr prior) (drops n hn _ first)
      rwa [←eq]
    · intro first
      obtain ⟨pos, before⟩ := (OMA.A126241H1.main n hn d).2 first
      exact ⟨pos, drops n hn d first, before⟩

#print axioms terras_iff_empty
end TerrasOrder
