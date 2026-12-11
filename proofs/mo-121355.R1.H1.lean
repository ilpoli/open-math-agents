import OMAReductions.R_mo_121355_R1
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lambert tails for both shifts of the hyperbolic continued fraction

Credit: @ilpoli

Integrating an explicit derivative gives the recurrence for the positive
moments. Their successive ratios produce exact positive tails starting at
tanh z. Rescaling alternate tails by r and its inverse gives the integer
digits in the two limits. Truncating replaces a tail by zero. Every preceding
digit contracts weakly, so the error is at most the first omitted reciprocal.
-/

open OMA.S_mo_121355 Filter

namespace LambertTails

noncomputable def weight (z : ℝ) (n : ℕ) (x : ℝ) :=
  (1 - x ^ 2) ^ n * Real.exp (z * x)

noncomputable def moment (z : ℝ) (n : ℕ) := ∫ x in (-1 : ℝ)..1, weight z n x

lemma momPos (z : ℝ) (n : ℕ) : 0 < moment z n := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    unfold weight
    fun_prop
  · intro x hx
    have h : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    unfold weight
    positivity
  · norm_num

lemma expDeriv (z x : ℝ) :
    HasDerivAt (fun y => Real.exp (z * y)) (z * Real.exp (z * x)) x := by
  convert ((hasDerivAt_id' x).const_mul z).exp using 1
  ring

lemma momZero (z : ℝ) : z * moment z 0 = 2 * Real.sinh z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f' := fun x => z * Real.exp (z*x)) (fun x _ => expDeriv z x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp [moment, weight, Real.sinh_eq] at h ⊢
  linarith

-- The two cross terms from differentiating the product cancel.
noncomputable def primitive (z : ℝ) (n : ℕ) (x : ℝ) :=
  ((2*n+2)*x*(1-x^2)^n + z*(1-x^2)^(n+1)) * Real.exp (z*x)

set_option maxHeartbeats 800000 in
lemma primitiveDeriv (z : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive z n)
      ((2*n+2)*((2*n+1)*weight z n x - (2*n)*weight z (n-1) x)
        + z^2*weight z (n+1) x) x := by
  have hd := ((hasDerivAt_id' x).pow 2).const_sub (1 : ℝ)
  have he := ((((hasDerivAt_id' x).const_mul (2*(n:ℝ)+2)).mul (hd.pow n)).add
    ((hd.pow (n+1)).const_mul z)).mul (expDeriv z x)
  convert he using 1
  all_goals try rfl
  all_goals cases n <;> simp [weight, pow_succ] <;> ring

lemma recurrence (z : ℝ) (n : ℕ) :
    (2*n+2)*((2*n+1)*moment z n - (2*n)*moment z (n-1))
      + z^2*moment z (n+1) = primitive z n 1 - primitive z n (-1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f' := fun x => (2*n+2)*((2*n+1)*weight z n x - (2*n)*weight z (n-1) x)
        + z^2*weight z (n+1) x) (fun x _ => primitiveDeriv z n x)
    (Continuous.intervalIntegrable (by unfold weight; fun_prop) _ _)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  · exact h
  all_goals apply Continuous.intervalIntegrable; unfold weight; fun_prop

lemma momOne (z : ℝ) :
    2 * moment z 0 + z ^ 2 * moment z 1 = 4 * Real.cosh z := by
  have h := recurrence z 0
  norm_num [primitive, Real.cosh_eq] at h ⊢
  linarith

noncomputable def tail (z : ℝ) : ℕ → ℝ
  | 0 => Real.tanh z
  | n+1 => z * moment z (n+1) / ((2*n+2) * moment z n)

lemma tailPos {z : ℝ} (hz : 0 < z) (n : ℕ) : 0 < tail z n := by
  cases n with
  | zero =>
    rw [tail, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (by linarith [momZero z, mul_pos hz (momPos z 0)]) (Real.cosh_pos _)
  | succ n =>
    rw [tail]
    exact div_pos (mul_pos hz (momPos z _)) (mul_pos (by positivity) (momPos z _))

set_option maxHeartbeats 600000 in
lemma tailEq {z : ℝ} (hz : 0 < z) (n : ℕ) :
    tail z n * ((2*n+1)/z + tail z (n+1)) = 1 := by
  have hp := momPos z n
  cases n with
  | zero =>
    rw [tail, tail, Real.tanh_eq_sinh_div_cosh, ← (show z * moment z 0 / 2 =
      Real.sinh z by linarith [momZero z])]
    have hc := Real.cosh_pos z
    push_cast
    field_simp
    linarith [momOne z]
  | succ n =>
    have h := recurrence z (n+1)
    simp [primitive, Nat.cast_add] at h
    have hm := momPos z n
    rw [tail, tail]
    push_cast
    field_simp
    linarith


noncomputable def value (w : List ℕ) : ℝ :=
  (continuant w).1 / ((continuant w).2 : ℝ)

lemma denomPos {w : List ℕ} (h : ∀ a ∈ w, 0 < a) : 0 < (continuant w).2 := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons a w ih =>
    change 0 < a * (continuant w).2 + (continuant w).1
    exact Nat.add_pos_left (Nat.mul_pos (h a (by simp))
      (ih (fun b hb => h b (by simp [hb])))) _

lemma valueCons {w : List ℕ} (a : ℕ) (h : ∀ b ∈ w, 0 < b) :
    value (a :: w) = 1 / (a + value w) := by
  have hp : (0 : ℝ) < (continuant w).2 := by exact_mod_cast denomPos h
  change ((continuant w).2 : ℝ) / ↑(a * (continuant w).2 + (continuant w).1) = _
  unfold value
  push_cast
  rw [add_div' _ _ _ hp.ne']
  simp [div_div_eq_mul_div]

lemma contract {a x y : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |1 / (a+x) - 1 / (a+y)| ≤ |x-y| := by
  have h1 : 1 ≤ a + x := by linarith
  have h2 : 1 ≤ a + y := by linarith
  rw [show 1 / (a+x) - 1 / (a+y) = (y-x) / ((a+x)*(a+y)) by
        field_simp [show 0 < a+x by linarith, show 0 < a+y by linarith]; ring, abs_div, abs_sub_comm y x]
  exact div_le_self (abs_nonneg _) ((one_le_mul_of_one_le_of_one_le h1 h2).trans (le_abs_self _))


lemma nextBound {a : ℕ} {w : List ℕ} {x y : ℝ} (ha : 1 ≤ a)
    (hw : ∀ b ∈ w, 0 < b) (hy : 0 ≤ y) (hx : x = 1 / (a + y)) :
    |value (a :: w) - x| ≤ |value w - y| := by
  rw [valueCons a hw, hx]
  exact contract (by exact_mod_cast ha) (by unfold value; positivity) hy

lemma lastBound {a k : ℕ} {x y : ℝ} (ha : k + 1 ≤ a)
    (hy : 0 ≤ y) (hx : x = 1 / (a + y)) :
    |value [] - x| ≤ 1 / ((k : ℝ) + 1) := by
  have he : value [] = 0 := by simp [value, continuant]
  have h : (k : ℝ)+1 ≤ a := by exact_mod_cast ha
  rw [he, zero_sub, abs_neg, hx, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

def digits (A B : ℕ → ℕ) (j N : ℕ) :=
  (List.range N).flatMap (fun i => [A (j+i), B (j+i)])

lemma digitsSucc (A B : ℕ → ℕ) (j N : ℕ) :
    digits A B j (N+1) = A j :: B j :: digits A B (j+1) N := by
  simp [digits, List.range_succ_eq_map, List.flatMap_map, add_comm, add_left_comm]

set_option maxHeartbeats 600000 in
lemma approx (A B : ℕ → ℕ) (U V : ℕ → ℝ)
    (ha : ∀ j, 2*j+1 ≤ A j) (hb : ∀ j, 2*j+2 ≤ B j)
    (hu : ∀ j, 0 ≤ U j) (hv : ∀ j, 0 ≤ V j)
    (eu : ∀ j, U j = 1 / (A j + V j)) (ev : ∀ j, V j = 1 / (B j + U (j+1)))
    (N j n : ℕ) (hn : n ≤ N) :
    |value ((digits A B j N).take n) - U j| ≤ 1 / (↑(2*j+n) + (1 : ℝ)) := by
  have pa (i : ℕ) : 1 ≤ A i := by have := ha i; omega
  have pb (i : ℕ) : 1 ≤ B i := by have := hb i; omega
  induction N generalizing j n with
  | zero =>
    have : n = 0 := by omega
    rw [this, List.take_zero, Nat.add_zero]
    exact lastBound (ha j) (hv j) (eu j)
  | succ N ih =>
    rw [digitsSucc]
    cases n with
    | zero =>
      rw [List.take_zero, Nat.add_zero]
      exact lastBound (ha j) (hv j) (eu j)
    | succ n =>
      rw [List.take_succ_cons]
      have hp : ∀ b ∈ (B j :: digits A B (j+1) N).take n, 0 < b := by
        intro b hm
        rcases List.mem_cons.mp (List.mem_of_mem_take hm) with rfl | hm'
        · exact pb j
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact pa _
        · exact pb _
      refine (nextBound (pa j) hp (hv j) (eu j)).trans ?_
      cases n with
      | zero =>
        rw [List.take_zero]
        exact lastBound (hb j) (hu _) (ev j)
      | succ n =>
        rw [List.take_succ_cons] at hp ⊢
        refine (nextBound (pb j) (fun b h => hp b (List.mem_cons_of_mem _ h))
          (hu _) (ev j)).trans ?_
        rw [show 2*j+n.succ.succ = 2*(j+1)+n by omega]
        exact ih (j+1) n (by omega)


lemma converge (A B : ℕ → ℕ) (U V : ℕ → ℝ)
    (ha : ∀ j, 2*j+1 ≤ A j) (hb : ∀ j, 2*j+2 ≤ B j)
    (hu : ∀ j, 0 ≤ U j) (hv : ∀ j, 0 ≤ V j)
    (eu : ∀ j, U j = 1 / (A j + V j)) (ev : ∀ j, V j = 1 / (B j + U (j+1))) :
    Tendsto (convergent 0 (fun j => [A j, B j])) atTop (nhds (U 0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  simpa [Real.norm_eq_abs, convergent, digits, value] using
    approx A B U V ha hb hu hv eu ev n 0 n le_rfl


set_option maxHeartbeats 800000 in
lemma scaled {q s t : ℕ} (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (ha : 1 / (z*r) = q*(s:ℝ))
    (hb : r / z = q*(t:ℝ)) (d : ℕ) :
    Tendsto (convergent 0 (fun j =>
      [q * (s * (4*j+(2*d+1))), q * (t * (4*j+(2*d+3)))]))
      atTop (nhds (r * tail z d)) := by
  have left (i : ℕ) : r * tail z i =
      1 / (↑(q * (s * (2*i+1))) + tail z (i+1) / r) := by
    have hp := tailPos hz (i+1)
    rw [eq_div_iff (by positivity)]
    push_cast
    rw [← mul_assoc, ← ha]
    field_simp
    have h := tailEq hz i
    field_simp at h
    linarith
  have right (i : ℕ) : tail z i / r =
      1 / (↑(q * (t * (2*i+1))) + r * tail z (i+1)) := by
    have hp := tailPos hz (i+1)
    rw [eq_div_iff (by positivity)]
    push_cast
    rw [← mul_assoc, ← hb]
    field_simp
    have h := tailEq hz i
    field_simp at h
    linarith
  rw [show r * tail z d = r * tail z (2*0+d) by simp]
  refine converge (fun j => q * (s * (4*j+(2*d+1)))) (fun j => q * (t * (4*j+(2*d+3))))
    (fun j => r * tail z (2*j+d)) (fun j => tail z (2*j+d+1) / r) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    exact le_trans (by omega : 2*j+1 ≤ 4*j+(2*d+1))
      ((Nat.le_mul_of_pos_left _ hs).trans (Nat.le_mul_of_pos_left _ hq))
  · intro j
    exact le_trans (by omega : 2*j+2 ≤ 4*j+(2*d+3))
      ((Nat.le_mul_of_pos_left _ ht).trans (Nat.le_mul_of_pos_left _ hq))
  · exact fun _ => (mul_pos hr (tailPos hz _)).le
  · exact fun _ => (div_pos (tailPos hz _) hr).le
  · intro j
    rw [show 4*j+(2*d+1) = 2*(2*j+d)+1 by omega]
    exact left _
  · intro j
    rw [show 4*j+(2*d+3) = 2*(2*j+d+1)+1 by omega,
      show 2*(j+1)+d = 2*j+d+1+1 by omega]
    exact right _


end LambertTails

open LambertTails

theorem OMA.solution : OMA.R_mo_121355_R1.H1 := by
  intro q s t hq hs ht z r
  have hz : 0 < z := by unfold z; positivity
  have hr : 0 < r := by unfold r; positivity
  have ha : 1 / (z*r) = q*(s:ℝ) := by
    unfold z r
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hb : r / z = q*(t:ℝ) := by
    unfold z r
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  constructor
  · exact scaled hq hs ht hz hr ha hb 0
  · have h := tailEq hz 0
    change Real.tanh z * ((2 * (↑(0:ℕ) : ℝ) + 1) / z + tail z 1) = 1 at h
    simp only [Nat.cast_zero, mul_zero, zero_add] at h
    have hp : 0 < Real.tanh z := tailPos hz 0
    have he : r / Real.tanh z - q * t = r * tail z 1 := by
      rw [← hb]
      field_simp
      field_simp at h
      linarith
    rw [he]
    exact scaled hq hs ht hz hr ha hb 1
