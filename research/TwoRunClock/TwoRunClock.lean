import Mathlib

namespace TwoRunClock
open Function

def T (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def height (n : ℕ) : ℚ := n + 1
def ceiling (n i : ℕ) : ℚ := (3/2 : ℚ)^i * height n

def Uncaught (n i y : ℕ) : Prop :=
  ∀ m < n, ∀ j ≤ i, (T^[j]) m ≠ y

private theorem even_edge {x : ℕ} (h : x%2=0) : 2*T x=x := by
  simp only [T,h,if_true]; omega

private theorem odd_edge {x : ℕ} (h : x%2≠0) : 2*T x=3*x+1 := by
  simp only [T,h,if_false]; omega

private theorem odd_height {x : ℕ} (h : x%2≠0) :
    height (T x) = (3/2)*height x := by
  have e : (2:ℚ)*(T x) = 3*x+1 := by exact_mod_cast odd_edge h
  unfold height
  linarith

private theorem even_height {x : ℕ} (h : x%2=0) :
    height (T x) = (height x+1)/2 := by
  have e : (2:ℚ)*(T x) = x := by exact_mod_cast even_edge h
  unfold height
  linarith

private theorem max_gain (x : ℕ) : height (T x) ≤ (3/2)*height x := by
  by_cases h : x%2=0
  · rw [even_height h]; unfold height; linarith [Nat.cast_nonneg (α := ℚ) x]
  · exact (odd_height h).le

private theorem envelope (x j : ℕ) : height ((T^[j]) x) ≤ ceiling x j := by
  induction j with
  | zero => simp [ceiling]
  | succ j ih =>
    rw [iterate_succ_apply',ceiling,pow_succ]
    have := max_gain ((T^[j]) x)
    unfold ceiling at ih
    linarith

private theorem smaller_envelope {m n j i : ℕ} (hm : m < n) (hj : j ≤ i) :
    height ((T^[j]) m) < ceiling n i := by
  have hpos : (0:ℚ)<(3/2:ℚ)^j := by positivity
  have hmn : height m < height n := by unfold height; exact_mod_cast Nat.succ_lt_succ hm
  have hpow : (3/2:ℚ)^j ≤ (3/2:ℚ)^i := pow_le_pow_right₀ (by norm_num) hj
  exact (envelope m j).trans_lt ((mul_lt_mul_of_pos_left hmn hpos).trans_le
    (mul_le_mul_of_nonneg_right hpow (by unfold height; positivity)))

private theorem pure (n k : ℕ) (h : ∀ i<k, ((T^[i]) n)%2≠0) :
    height ((T^[k]) n) = ceiling n k := by
  induction k with
  | zero => simp [ceiling]
  | succ k ih =>
    rw [iterate_succ_apply',odd_height (h k (by omega)),ih (fun i hi => h i (by omega))]
    unfold ceiling
    rw [pow_succ]; ring

/-- After one halving, the additive term in the shifted height keeps the
even alternative predecessor above the growth envelope of smaller seeds. -/
private theorem extend_odd {n i y : ℕ} (hy : n≤y) (ho : y%2≠0)
    (margin : ceiling n i + 1 ≤ 3 * height y) (hu : Uncaught n i y) :
    n ≤ T y ∧ ceiling n (i+1) + 1 ≤ 3 * height (T y) ∧ Uncaught n (i+1) (T y) := by
  have ey := odd_edge ho
  refine ⟨by omega,?_,?_⟩
  · rw [odd_height ho]
    unfold ceiling at *
    rw [pow_succ]; linarith
  · intro m hm j hj hit
    cases j with
    | zero => simp at hit; omega
    | succ j =>
      rw [iterate_succ_apply'] at hit
      let x := (T^[j]) m
      change T x = T y at hit
      by_cases he : x%2=0
      · have ex := even_edge he
        have eq : x=3*y+1 := by omega
        have small := smaller_envelope hm (show j ≤ i by omega)
        change height x < _ at small
        rw [eq] at small
        unfold height at small margin
        push_cast at small
        linarith
      · have ex := odd_edge he
        exact hu m hm j (by omega) (show x = y by omega)

/-- On any feasible word O^k E O^r with k at least two, a smaller start
cannot reach the endpoint with a clock at most k+1+r. -/
theorem one_even_clock {n k r : ℕ} (hk : 2≤k)
    (climb : ∀ i<k, ((T^[i]) n)%2≠0)
    (turn : ((T^[k]) n)%2=0)
    (rise : ∀ s<r, ((T^[k+1+s]) n)%2≠0) :
    Uncaught n (k+1+r) ((T^[k+1+r]) n) := by
  let p := (T^[k]) n
  have eq : height p = ceiling n k := pure n k climb
  have ep := even_edge turn
  have size : n ≤ T p := by
    have sc : (3/2:ℚ)^2 ≤ (3/2:ℚ)^k := pow_le_pow_right₀ (by norm_num) hk
    have he := mul_le_mul_of_nonneg_right sc (show 0≤height n by unfold height; positivity)
    have ef := even_height (x:=p) turn
    unfold ceiling at eq
    rw [←eq] at he
    unfold height at ef he
    norm_num at he
    exact_mod_cast (show (n:ℚ)≤T p by linarith)
  have p3 : p%3=2 := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    dsimp [p]
    rw [hs,iterate_succ_apply']
    have o := odd_edge (climb s (by omega))
    omega
  have base : Uncaught n (k+1) (T p) := by
    intro m hm j hj hit
    cases j with
    | zero => simp at hit; omega
    | succ j =>
      rw [iterate_succ_apply'] at hit
      let x := (T^[j]) m
      change T x = T p at hit
      change 2*T p=p at ep
      by_cases he : x%2=0
      · have ex := even_edge he
        have hxp : x=p := by omega
        have sm := smaller_envelope hm (show j ≤ k by omega)
        change height x < _ at sm
        rw [hxp,eq] at sm; exact lt_irrefl _ sm
      · have ex := odd_edge he
        omega
  have margin : ceiling n (k+1)+1 ≤ 3*height (T p) := by
    rw [even_height (x:=p) turn,eq]
    unfold ceiling
    rw [pow_succ]; linarith
  have allStates : n ≤ (T^[k+1+r]) n ∧
      ceiling n (k+1+r)+1 ≤ 3*height ((T^[k+1+r]) n) ∧
      Uncaught n (k+1+r) ((T^[k+1+r]) n) := by
    induction r with
    | zero => simpa [iterate_succ_apply',p] using And.intro size (And.intro margin base)
    | succ r ih =>
      obtain ⟨sz,mar,unc⟩ := ih (fun s hs => rise s (by omega))
      exact (by simpa only [Nat.add_succ,iterate_succ_apply' T (k+1+r)] using
        extend_odd sz (rise r (by omega)) mar unc)
  exact allStates.2.2

#print axioms one_even_clock
end TwoRunClock
