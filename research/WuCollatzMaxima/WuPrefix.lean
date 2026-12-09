import WuWindows
namespace WuMaxima
open Function

def half (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

private theorem scale (s : ℕ) (hs : 2 ≤ s) : 3^s+2 ≤ 4^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ,pow_succ]; omega

-- Count odd inputs in the prefix. At each positive even input the
-- decrease in x+1 cancels at least one odd-step increase.
def oddCount (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => oddCount y t + (half^[t] y)%2

private theorem half_pos {x : ℕ} (h : 0 < x) : 0 < half x := by
  unfold half; split <;> omega

theorem balance (t y : ℕ) (hy : 0 < y) :
    let a := oddCount y t
    2^a*3^(t-a)*(half^[t] y+1) ≤ 3^a*2^(t-a)*(y+1) := by
  dsimp only
  have pos (i : ℕ) : 0 < half^[i] y := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [iterate_succ_apply']; exact half_pos ih
  have cnt (i : ℕ) : oddCount y i ≤ i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [oddCount]; omega
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    let x := half^[t] y
    let a := oddCount y t
    let e := t-a
    have H : 2^a*3^e*(x+1) ≤ 3^a*2^e*(y+1) := ih
    have ha : a ≤ t := cnt t
    have hx : 0 < x := pos t
    rw [iterate_succ_apply', oddCount]
    change 2^(a+x%2)*3^(t+1-(a+x%2))*(half x+1) ≤ 3^(a+x%2)*2^(t+1-(a+x%2))*(y+1)
    rcases Nat.mod_two_eq_zero_or_one x with he|ho
    · have hstep : 3*(half x+1) ≤ 2*(x+1) := by simp [half,he]; omega
      rw [he,Nat.add_zero,show t+1-a=e+1 by dsimp [e];omega,pow_succ,pow_succ]
      calc
        _ = (2^a*3^e)*(3*(half x+1)) := by ring
        _ ≤ (2^a*3^e)*(2*(x+1)) := Nat.mul_le_mul_left _ hstep
        _ = 2*(2^a*3^e*(x+1)) := by ring
        _ ≤ 2*(3^a*2^e*(y+1)) := Nat.mul_le_mul_left _ H
        _ = _ := by ring
    · have hstep : 2*(half x+1) ≤ 3*(x+1) := by simp [half,ho]; omega
      rw [ho,show t+1-(a+1)=e by dsimp [e];omega,pow_succ,pow_succ]
      calc
        _ = (2^a*3^e)*(2*(half x+1)) := by ring
        _ ≤ (2^a*3^e)*(3*(x+1)) := Nat.mul_le_mul_left _ hstep
        _ = 3*(2^a*3^e*(x+1)) := by ring
        _ ≤ 3*(3^a*2^e*(y+1)) := Nat.mul_le_mul_left _ H
        _ = _ := by ring

private theorem budget (k f t : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (ht : t ≤ 7*((k-2)/10)) :
    3^t*(f*3^k+2) ≤ 2^t*(f*4^k) := by
  let q := (k-2)/10
  let s := (k-2)%10+2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have he : k = 10*q+s := by dsimp [s,q]; omega
  have margin : (3^7*3^10)^q ≤ ((2:ℕ)^7*4^10)^q :=
    Nat.pow_le_pow_left (by decide) _
  have small : f*3^s+2 ≤ f*4^s := by
    have := Nat.mul_le_mul_left f (scale s hs)
    nlinarith
  have bound : 3^(7*q)*(f*3^k+2) ≤ 2^(7*q)*(f*4^k) := by
    rw [he, pow_add 3 (10*q) s, pow_add 4 (10*q) s, pow_mul 3 10 q, pow_mul 4 10 q, pow_mul 3 7 q, pow_mul 2 7 q]
    have widen : f*((3^10)^q*3^s)+2 ≤ (3^10)^q*(f*3^s+2) := by
      have hh : 1 ≤ (3^10)^q := Nat.one_le_pow _ _ (by decide)
      nlinarith
    calc
      _ ≤ (3^7)^q*((3^10)^q*(f*3^s+2)) := Nat.mul_le_mul_left _ widen
      _ = (3^7*3^10)^q*(f*3^s+2) := by rw [mul_pow]; ring
      _ ≤ ((2:ℕ)^7*4^10)^q*(f*4^s) := Nat.mul_le_mul margin small
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ht
  change 7*q=t+d at hd
  rw [hd,pow_add,pow_add] at bound
  have first : 3^t*(f*3^k+2) ≤ 2^t*(f*4^k) := by
    have a : (2:ℕ)^d*(3^t*(f*3^k+2)) ≤ 3^d*(3^t*(f*3^k+2)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
    have b : 2^d*(3^t*(f*3^k+2)) ≤ 2^d*(2^t*(f*4^k)) := by
      apply a.trans; simpa only [mul_assoc,mul_left_comm,mul_comm] using bound
    exact Nat.le_of_mul_le_mul_left b (by positivity)
  exact first

/-- Only prefixes with a linear excess of odd over even half-steps
can produce a counterexample, however long the prefix is. -/
theorem balanced_peaks (k f t : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f)
    (hb : oddCount (f*3^k+1) t - (t-oddCount (f*3^k+1) t) ≤ 7*((k-2)/10)) :
    3*half^[t] (f*3^k+1)+1 ≤ 3*f*4^k+4 := by
  let y := f*3^k+1
  let a := oddCount y t
  let e := t-a
  let x := half^[t] y
  have h : 2^a*3^e*(x+1) ≤ 3^a*2^e*(y+1) := balance t y (by dsimp [y];omega)
  have bd := budget k f (a-e) hk hf hb
  have base : x+1 ≤ f*4^k := by
    by_cases hn : e ≤ a
    · have ha : a = e+(a-e) := by omega
      have l : (2^e*3^e)*(2^(a-e)*(x+1)) ≤ (2^e*3^e)*(3^(a-e)*(y+1)) := by
        calc
          _ = 2^a*3^e*(x+1) := by
            conv_rhs => rw [ha,pow_add]
            ring
          _ ≤ _ := h
          _ = _ := by
            conv_lhs => rw [ha,pow_add]
            ring
      have h' := Nat.le_of_mul_le_mul_left l (by positivity)
      exact Nat.le_of_mul_le_mul_left (h'.trans bd) (by positivity)
    · have he : e=a+(e-a) := by omega
      have slope : 3^a*2^e ≤ 2^a*3^e := by
        conv_lhs => rw [he,pow_add]
        conv_rhs => rw [he,pow_add]
        calc
          _ = (2^a*3^a)*2^(e-a) := by ring
          _ ≤ (2^a*3^a)*3^(e-a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
          _ = _ := by ring
      have h' := h.trans (Nat.mul_le_mul_right (y+1) slope)
      have xle := Nat.le_of_mul_le_mul_left h' (by positivity)
      have yb := budget k f 0 hk hf (by omega)
      simp only [pow_zero,one_mul] at yb
      exact xle.trans yb
  change 3*x+1 ≤ 3*f*4^k+4
  rw [mul_assoc]; omega

#print axioms balanced_peaks
end WuMaxima
