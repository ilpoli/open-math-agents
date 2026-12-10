import TwoRunClock
namespace TwoRunClock.Replay
open Function

def c : ℚ := 3/2

def branch (m : ℕ) (x : ℚ) : ℚ :=
  if m%2=0 then x/2 else (3*x+1)/2

def follow : ℕ → ℕ → ℚ → ℚ
  | 0, _, x => x
  | j+1, m, x => follow j (T m) (branch m x)

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, m => odds j (T m) + (if m%2=0 then 0 else 1)

def slope (j m : ℕ) : ℚ := 3^(odds j m)/2^j

theorem odds_le (j m : ℕ) : odds j m ≤ j := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih => have := ih (T m); unfold odds; split <;> omega

theorem odds_add (p j m : ℕ) :
    odds (p+j) m = odds p m + odds j ((T^[p]) m) := by
  induction p generalizing m with
  | zero => simp [odds]
  | succ p ih =>
    rw [Nat.succ_add,odds,odds,ih,iterate_succ_apply]
    omega

theorem odds_pure (k m : ℕ) (h : ∀ i<k, ((T^[i]) m)%2≠0) : odds k m=k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [odds,if_neg (show m%2≠0 from h 0 (by omega)),ih (T m) (fun i hi => by
      simpa only [←iterate_succ_apply] using h (i+1) (by omega))]

theorem follow_add (p j m : ℕ) (x : ℚ) :
    follow (p+j) m x = follow j ((T^[p]) m) (follow p m x) := by
  induction p generalizing m x with
  | zero => simp [follow]
  | succ p ih => rw [Nat.succ_add,follow,follow,iterate_succ_apply,ih]

theorem follow_nat (j m : ℕ) : follow j m m = (T^[j]) m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [follow,iterate_succ_apply]
    have eq : branch m m = (T m:ℚ) := by
      unfold branch T
      split <;> rename_i h
      · have : m=2*(m/2) := by omega
        exact (by exact_mod_cast (show (m:ℚ)/2=(m/2:ℕ) by
          have a : (m:ℚ)=2*(m/2:ℕ) := by exact_mod_cast this
          linarith))
      · have a : (3:ℚ)*m+1=2*((3*m+1)/2:ℕ) := by
          exact_mod_cast (show 3*m+1=2*((3*m+1)/2) by omega)
        linarith
    rw [eq,ih]

theorem slope_succ (j m : ℕ) :
    slope (j+1) m = slope j (T m) * (if m%2=0 then 1/2 else 3/2) := by
  by_cases h : m%2=0 <;> simp [slope,odds,h,pow_succ] <;> ring

theorem affine (j m : ℕ) (x y : ℚ) :
    follow j m x - follow j m y = slope j m*(x-y) := by
  induction j generalizing m x y with
  | zero => simp [slope,follow,odds]
  | succ j ih =>
    rw [follow,follow,ih]
    rw [slope_succ]
    by_cases h : m%2=0 <;> simp [branch,h] <;> ring

theorem lower (j m : ℕ) (x : ℚ) : slope j m*(x+1) ≤ follow j m x+1 := by
  induction j generalizing m x with
  | zero => simp [slope,follow,odds]
  | succ j ih =>
    rw [follow]
    apply le_trans _ (ih (T m) (branch m x))
    rw [slope_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold slope; positivity)
    by_cases h : m%2=0 <;> simp [branch,h] <;> linarith

theorem upper (j m : ℕ) {x y : ℚ} (h : x≤y) (hy : 0≤y) :
    follow j m x+1 ≤ c^j*(y+1) := by
  induction j generalizing m x y with
  | zero => simpa [follow] using h
  | succ j ih =>
    rw [follow,pow_succ]
    have hh : branch m x ≤ (3*y+1)/2 := by unfold branch; split <;> linarith
    have prev := ih (T m) hh (show 0≤(3*y+1)/2 by linarith)
    calc _ ≤ _ := prev
         _ = _ := by unfold c; ring

/-- An integral nonpositive reference stays nonpositive as long as it
shares enough binary digits with the actual starting state. -/
theorem prefix_nonpos (p m : ℕ) (z q : ℤ) (hz : z≤0) (eq : (m:ℤ)=z+2^p*q) :
    ∃ a : ℤ, a≤0 ∧ follow p m z=a := by
  induction p generalizing m z q with
  | zero => exact ⟨z,hz,rfl⟩
  | succ p ih =>
    rw [follow]
    have pow : (2:ℤ)^(p+1)*q=2*(2^p*q) := by rw [pow_succ]; ring
    rw [pow] at eq
    by_cases par : m%2=0
    · have e : 2*(T m:ℤ)=m := by
        exact_mod_cast (show 2*T m=m by simp only [T,par,if_true]; omega)
      let b := (T m:ℤ)-2^p*q
      have be : 2*b=z := by dsimp [b]; omega
      have bb : branch m z = (b:ℚ) := by
        simp only [branch,par,if_true]
        have br : 2*(b:ℚ)=z := by exact_mod_cast be
        linarith
      rw [bb]
      exact ih (T m) b q (by omega) (by dsimp [b]; ring)
    · have e : 2*(T m:ℤ)=3*m+1 := by
        exact_mod_cast (show 2*T m=3*m+1 by simp only [T,par,if_false]; omega)
      let b := (T m:ℤ)-2^p*(3*q)
      have be : 2*b=3*z+1 := by dsimp [b]; linarith
      have bb : branch m z = (b:ℚ) := by
        simp only [branch,par,if_false]
        have br : 2*(b:ℚ)=3*z+1 := by exact_mod_cast be
        linarith
      rw [bb]
      exact ih (T m) b (3*q) (by omega) (by dsimp [b]; ring)

theorem odd_trace (k n : ℕ) (climb : ∀ i<k, ((T^[i]) n)%2≠0) (x : ℚ) :
    follow k n x+1 = c^k*(x+1) := by
  induction k generalizing n x with
  | zero => simp [follow]
  | succ k ih =>
    rw [follow]
    have h : n%2≠0 := climb 0 (by omega)
    rw [ih (T n) (fun i hi => by
      simpa only [←iterate_succ_apply] using climb (i+1) (by omega)),branch,if_neg h,pow_succ]
    unfold c; ring

theorem one_even_trace {n k r : ℕ} (climb : ∀ i<k, ((T^[i]) n)%2≠0)
    (turn : ((T^[k]) n)%2=0) (rise : ∀ s<r, ((T^[k+1+s]) n)%2≠0) (x : ℚ) :
    follow (k+1+r) n x+1 = (c^(k+r)/2)*(x+1+(2/3:ℚ)^k) := by
  rw [follow_add,odd_trace r _ (fun i hi => by
    simpa only [←iterate_add_apply,Nat.add_comm i (k+1)] using rise i hi)]
  rw [follow_add k 1,follow,follow,branch,if_pos turn]
  have first := odd_trace k n climb x
  have inv : c^k*(2/3:ℚ)^k=1 := by rw [←mul_pow]; norm_num [c]
  rw [pow_add]
  linear_combination c^r/2 * first - c^r/2 * inv

#print axioms one_even_trace
end TwoRunClock.Replay
