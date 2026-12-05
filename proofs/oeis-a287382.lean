import OMAStatements.S_oeis_a287382

/- Kimberling's A287382 conjecture, statement #30673. The first proof (#31224)
   supplies the block decomposition and the cut before a one. The D and C
   blocks always appear as a pair. Combining them makes the length recurrence
   hold on each individual substitution block. -/
namespace BlockLength
open OMA.S_oeis_a287382

inductive Tok
  | A | B | DC | E | F | G

open Tok

def flatU : Tok → List Bool
  | A => [true, false, false, false]
  | B => [true, false, false, false, true, false, false, true]
  | DC => [true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true]
  | E => [true, false, false, false, false, false, true]
  | F => [true, false, false, false, false, false, true, false, true, false, false, true]
  | G => [true, false, false, false, false, false, true, false, false, true, false, true, false, false, true]

def children : Tok → List Tok
  | A => [E]
  | B => [F]
  | DC => [A, E, DC]
  | E => [A, B]
  | F => [A, G]
  | G => [A, DC]

def flat (ts : List Tok) := ts.flatMap flatU
def mu (ts : List Tok) := ts.flatMap children

/-- The tail 1000. -/
def T : List Bool := [true, false, false, false]

theorem step_00 (r : List Bool) :
    step (false :: false :: r) = true :: false :: false :: false :: step r := rfl

theorem step_10 (r : List Bool) :
    step (true :: false :: r) = false :: false :: true :: step r := rfl

theorem step_01 (r : List Bool) : step (false :: true :: r) = false :: step (true :: r) := rfl

theorem step_11 (r : List Bool) : step (true :: true :: r) = true :: step (true :: r) := rfl

/-- A cut just before a letter 1 is respected by the mapping. -/
theorem step_app : ∀ (xs r : List Bool), step (xs ++ true :: r) = step xs ++ step (true :: r)
  | [], _ => rfl
  | [false], _ => rfl
  | [true], _ => rfl
  | false :: false :: xs, r => by
    show step (false :: false :: (xs ++ true :: r)) =
      true :: false :: false :: false :: (step xs ++ step (true :: r))
    rw [step_00, step_app xs r]
  | true :: false :: xs, r => by
    show step (true :: false :: (xs ++ true :: r)) =
      false :: false :: true :: (step xs ++ step (true :: r))
    rw [step_10, step_app xs r]
  | false :: true :: xs, r => by
    have h : step (true :: (xs ++ true :: r)) = step (true :: xs) ++ step (true :: r) :=
      step_app (true :: xs) r
    show step (false :: true :: (xs ++ true :: r)) =
      false :: (step (true :: xs) ++ step (true :: r))
    rw [step_01, h]
  | true :: true :: xs, r => by
    have h : step (true :: (xs ++ true :: r)) = step (true :: xs) ++ step (true :: r) :=
      step_app (true :: xs) r
    show step (true :: true :: (xs ++ true :: r)) =
      true :: (step (true :: xs) ++ step (true :: r))
    rw [step_11, h]

theorem head_true : ∀ ts : List Tok, ∃ r, flat ts ++ T = true :: r
  | [] => ⟨[false, false, false], rfl⟩
  | x :: ts => by
    cases x <;> exact ⟨_, rfl⟩

theorem key : ∀ ts : List Tok,
    step (flat ts ++ T) = false :: false :: true :: (flat (mu ts) ++ T)
  | [] => rfl
  | x :: ts => by
    obtain ⟨r, hr⟩ := head_true ts
    have h2 : flat (x :: ts) ++ T = flatU x ++ true :: r := by
      rw [← hr]
      exact List.append_assoc (flatU x) (flat ts) T
    rw [h2, step_app (flatU x) r, ← hr, key ts]
    cases x <;> rfl

/-- The two forms of the iterates: flat ts T, and 001 flat ts T. -/
def word : Bool → List Tok → List Bool
  | true, ts => flat ts ++ T
  | false, ts => false :: false :: true :: (flat ts ++ T)

def nx : Bool × List Tok → Bool × List Tok
  | (true, ts) => (false, mu ts)
  | (false, ts) => (true, Tok.B :: mu ts)

theorem keyW (s : Bool × List Tok) : step (word s.1 s.2) = word (nx s).1 (nx s).2 := by
  obtain ⟨p, ts⟩ := s
  cases p with
  | true => exact key ts
  | false =>
    obtain ⟨r, hr⟩ := head_true ts
    show step (false :: false :: true :: (flat ts ++ T)) =
      true :: false :: false :: false :: true :: false :: false :: true :: (flat (mu ts) ++ T)
    rw [step_00, hr, step_11, ← hr, key ts]

def st : ℕ → Bool × List Tok
  | 0 => (true, [])
  | n + 1 => nx (st n)

theorem w_rep : ∀ n : ℕ, w (n + 1) = word (st n).1 (st n).2
  | 0 => rfl
  | n + 1 => by
    show step (w (n + 1)) = word (nx (st n)).1 (nx (st n)).2
    rw [w_rep n, keyW]


def total (v : Tok → ℤ) (ts : List Tok) : ℤ := (ts.map v).sum

def weight : ℕ → Tok → ℤ
  | 0, t => (flatU t).length
  | k+1, t => total (weight k) (children t)

def boundary : ℕ → Bool → ℤ
  | 0, true => 4
  | 0, false => 7
  | k+1, true => boundary k false
  | k+1, false => boundary k true + weight k B

def size (k : ℕ) (s : Bool × List Tok) := boundary k s.1 + total (weight k) s.2

theorem transfer (k : ℕ) (ts : List Tok) :
    total (weight k) (mu ts) = total (weight (k+1)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [mu, total, weight] using ih

theorem total_cons (v : Tok → ℤ) (t : Tok) (ts : List Tok) :
    total v (t :: ts) = v t + total v ts := rfl

theorem next_size (k : ℕ) (s : Bool × List Tok) :
    size k (nx s) = size (k+1) s := by
  obtain ⟨b,ts⟩ := s
  cases b <;> simp [size, nx, boundary, total_cons, transfer, add_assoc]

theorem base (s : Bool × List Tok) : ((word s.1 s.2).length : ℤ) = size 0 s := by
  obtain ⟨b,ts⟩ := s
  have h : ((flat ts).length : ℤ) = total (weight 0) ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (((flatU t ++ flat ts).length : ℕ) : ℤ) = (flatU t).length + total (weight 0) ts
      simp [ih]
  cases b <;> simp [word, T, size, boundary, h] <;> omega

theorem later (n k : ℕ) : ((w (n+1+k)).length : ℤ) = size k (st n) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero, w_rep, base]
  | succ k ih =>
    rw [show n+1+(k+1) = (n+1)+1+k by omega, ih, st, next_size]

theorem recurrence (s : Bool × List Tok) :
    size 5 s = size 4 s + size 3 s - size 2 s + size 1 s + size 0 s := by
  obtain ⟨b,ts⟩ := s
  have hb : boundary 5 b = boundary 4 b + boundary 3 b - boundary 2 b +
      boundary 1 b + boundary 0 b := by cases b <;> decide
  have ht : total (weight 5) ts = total (weight 4) ts + total (weight 3) ts -
      total (weight 2) ts + total (weight 1) ts + total (weight 0) ts := by
    induction ts with
    | nil => decide
    | cons t ts ih =>
      have h : weight 5 t = weight 4 t + weight 3 t - weight 2 t + weight 1 t +
          weight 0 t := by cases t <;> decide
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      omega
  unfold size
  dsimp only
  omega

end BlockLength

open OMA.S_oeis_a287382 BlockLength in
theorem OMA.solution : type_of% @OMA.S_oeis_a287382.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
    rw [A287525]
    repeat rw [← ih _ (by omega)]
    exact (later m 5).trans (by
      rw [recurrence, ← later, ← later, ← later, ← later, ← later])
