import ExitCriterion

namespace TwoRunClock.Sieve
open Function

private theorem residue (h : ℕ) {u : ℕ} (hu : u % 9 = 7) :
    (2^(9+6*h)*u-1)%4608=3583 := by
  have P : 2^(9+6*h)%4608=512 := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [show 9+6*(h+1)=(9+6*h)+6 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have M : (2^(9+6*h)*u)%4608=3584 := by
    rw [Nat.mul_mod,P,Nat.mul_mod_mod]
    omega
  omega

theorem member : 3583 ∈ CollatzOrbitIntersection.survivors := by decide

/-- At every climb length 9 modulo 6, this subfamily of the same upstream
survivor class has a coprime shorter visitor. -/
theorem fast_family (h t : ℕ) :
    let k := 9+6*h
    let u := 7+36*t
    (2^k*u-1)%4608=3583 ∧ ∃ b, 0<b ∧ b<2^k*u-1 ∧ b%3=2 ∧
      (T^[k]) b=(T^[k+2]) (2^k*u-1) := by
  dsimp only
  constructor
  · exact residue h (by omega)
  apply good_exit (by omega) (by omega)
  have p : 3^(9+6*h)%4=3 := by
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (3^6)]
    norm_num
  rw [Nat.mul_mod,p,show (7+36*t)%4=3 by omega]

/-- At the same initial climb length and in the very same survivor class,
the second odd run can be arbitrarily long. -/
theorem slow_family (h r : ℕ) :
    let k := 9+6*h
    ∃ u>0, u%2=1 ∧ (2^k*u-1)%4608=3583 ∧
      ∀ s≤r, Uncaught (2^k*u-1) (k+1+s) ((T^[k+1+s]) (2^k*u-1)) := by
  let k := 9+6*h
  let M := 3^(k+2)
  let A := 2^(r+1)
  have cop : Nat.Coprime A M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let x := Nat.chineseRemainder cop (A-1) (7*3^k)
  have ha : 0<A := by dsimp [A]; positivity
  have hM : M=9*3^k := by dsimp [M]; rw [pow_add]; ring
  have pw : 0<3^k := by positivity
  have xM : x.val % M=7*3^k := Eq.trans x.property.2 (Nat.mod_eq_of_lt (by rw [hM]; omega))
  obtain ⟨t,xt⟩ : ∃ t, x.val=3^k*(7+9*t) := by
    refine ⟨x.val/M,?_⟩
    have d := Nat.mod_add_div x.val M
    rw [xM] at d
    calc x.val = 7*3^k+M*(x.val/M) := d.symm
         _ = _ := by
           generalize x.val/M = z
           rw [hM]; ring
  let u := 7+9*t
  have hxa : x.val%A=A-1 := Eq.trans x.property.1 (Nat.mod_eq_of_lt (by omega))
  have evenA : 2 ∣ A := by dsimp [A]; rw [pow_succ]; exact dvd_mul_left _ _
  have divA : A ∣ x.val+1 := by
    refine ⟨x.val/A+1,?_⟩
    have d := Nat.mod_add_div x.val A
    rw [hxa] at d
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 := Nat.mod_eq_zero_of_dvd (evenA.trans divA)
  have h3 : 3^k%2=1 := by simp [Nat.pow_mod]
  have od : u%2=1 := by
    have two : (3^k*u)%2=1 := by change x.val = 3^k*u at xt; omega
    rw [Nat.mul_mod,h3,Nat.one_mul,Nat.mod_mod] at two
    exact two
  have hu : 0<u := by dsimp [u]; omega
  refine ⟨u,hu,od,residue h (by dsimp [u]; omega),?_⟩
  let n := 2^k*u-1
  have np : 0<2^k*u := by positivity
  have hn : n+1=2^k*u := by dsimp [n]; omega
  have peak : (T^[k]) n=3^k*u-1 := run k u hu
  have po : (3^k*u)%2=1 := by rw [Nat.mul_mod,h3,od]
  have pos : 0<3^k*u := by positivity
  have turn : ((T^[k]) n)%2=0 := by rw [peak]; omega
  obtain ⟨w,hw⟩ := divA
  change x.val+1=2^(r+1)*w at hw
  change x.val=3^k*u at xt
  have hwpos : 0<w := by cases w <;> simp_all
  have yrun : (T^[k+1]) n+1=2^r*w := by
    rw [iterate_succ_apply',peak]
    unfold T
    rw [if_pos (show (3^k*u-1)%2=0 by omega)]
    rw [xt,pow_succ,show 2^r*2*w=2*(2^r*w) by ring] at hw
    omega
  intro s hs
  apply one_even_clock (show 2≤k by dsimp [k]; omega) (first_odd hu hn) turn
  intro i hi
  rw [Nat.add_comm (k+1) i,iterate_add_apply]
  exact first_odd hwpos yrun i (by omega)

#print axioms fast_family
#print axioms slow_family
end TwoRunClock.Sieve
