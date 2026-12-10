import Replay
namespace TwoRunClock.Replay
open Function

/-- Clear the common ternary denominator of all source slopes in a
fixed excess-clock budget. -/
private theorem scale (H s d b : ℕ) (hb : b≤H+d) :
    ((3:ℚ)^b/2^(H+1+s))*(2^s*3^(H+d-b)) =
    (c^H/2)*3^d := by
  have e : (3:ℚ)^b*3^(H+d-b)=3^H*3^d := by
    rw [←pow_add,show b+(H+d-b)=H+d by omega,pow_add]
  unfold c
  rw [div_pow,pow_add (2:ℚ) (H+1),pow_succ]
  field_simp
  linear_combination e

/-- Even steps are unrestricted. A visit from below must spend more than
k+r+d odd departures when the start is 1 modulo 3^d. -/
theorem odd_delay {n k r d : ℕ} (hk : 2≤k)
    (climb : ∀ i<k, ((T^[i]) n)%2≠0) (turn : ((T^[k]) n)%2=0)
    (rise : ∀ s<r, ((T^[k+1+s]) n)%2≠0) (unit : 3^d ∣ n-1)
    {m j : ℕ} (hm : m < n) (hit : (T^[j]) m = (T^[k+1+r]) n) :
    k+r+d < odds j m := by
  by_contra! budget
  by_cases early : j ≤ k+1+r
  · exact one_even_clock hk climb turn rise m hm j early hit
  obtain ⟨s,js⟩ := Nat.exists_eq_add_of_le (show k+1+r≤j by omega)
  let H := k+r
  have jt : j=H+1+s := by dsimp [H]; omega
  let b := odds j m
  have hb : b≤H+d := budget
  let e := H+d-b
  let P := 2^s*3^e
  let B := 3^d
  have Bp : (0:ℚ)<B := by dsimp [B]; positivity
  have Pp : (0:ℚ)<P := by dsimp [P]; positivity
  have sc : slope j m*(P:ℚ)=(c^H/2)*(B:ℚ) := by
    dsimp only [slope,P,B]
    change (3:ℚ)^b/2^j * _ = _
    push_cast
    rw [jt]
    exact scale H s d b hb
  obtain ⟨v,hv⟩ := unit
  have od : n%2≠0 := climb 0 (by omega)
  have oddB : B%2=1 := by dsimp [B]; simp [Nat.pow_mod]
  have evenV : v%2=0 := by
    change n-1=B*v at hv
    have m2 := congrArg (·%2) hv
    simp only [Nat.mul_mod B v 2,oddB,Nat.one_mul,Nat.mod_mod] at m2
    omega
  let z : ℤ := m-(P:ℤ)*v
  have zv : (m:ℚ)-(z:ℚ)=(P:ℚ)*v := by dsimp [z]; push_cast; ring
  have nv : (n:ℚ)-1=(B:ℚ)*v := by
    have nn : n=1+B*v := by change n-1=B*v at hv; omega
    exact (by have eq : (n:ℚ)=1+(B:ℚ)*v := by exact_mod_cast nn
              linarith)
  have lift : (m:ℤ)=z+2^(s+1)*((3:ℤ)^e*(v/2:ℕ)) := by
    have ve : (v:ℤ)=2*(v/2:ℕ) := by exact_mod_cast (show v=2*(v/2) by omega)
    simp only [z,P,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℤ) s]
    linear_combination 2^s*3^e*ve
  have rv : follow j m z = follow (k+1+r) n 1 := by
    have af := affine j m m z
    rw [follow_nat,hit,zv] at af
    have orig := one_even_trace climb turn rise (n:ℚ)
    have ref := one_even_trace climb turn rise 1
    rw [follow_nat] at orig
    have product : slope j m*((P:ℚ)*v)=(c^H/2)*((n:ℚ)-1) := by
      rw [←mul_assoc,sc,mul_assoc,←nv]
    rw [product] at af
    dsimp [H] at af
    linarith
  have zp : 0<z := by
    by_contra! hz
    obtain ⟨a,ha,fa⟩ := prefix_nonpos (s+1) m z _ hz lift
    have J : j=(s+1)+H := by omega
    have U := upper H ((T^[s+1]) m) (x:=(a:ℚ)) (y:=0) (by exact_mod_cast ha) (by decide)
    rw [J,follow_add,fa] at rv
    rw [rv,one_even_trace climb turn rise 1] at U
    have cp : (0:ℚ)<c^H := by unfold c; positivity
    have dp : (0:ℚ)<(2/3:ℚ)^k := by positivity
    change c^H/2*(1+1+(2/3:ℚ)^k) ≤ c^H*(0+1) at U
    nlinarith only [U,mul_pos cp dp]
  have β : 0<slope j m := by unfold slope; positivity
  have δ : (2/3:ℚ)^k≤2/3 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤2/3)
      (by norm_num : (2/3:ℚ)≤1) (show 1≤k by omega)
  have weighted : slope j m*(2+(2/3:ℚ)^k) ≤ follow j m z+1 := by
    by_cases one : z=1
    · have ss : 1 ≤ s := by omega
      obtain ⟨t,st⟩ := Nat.exists_eq_add_of_le ss
      have four : (2:ℤ)^(s+1)=4*2^t := by rw [st,show 1+t+1=t+2 by omega,pow_add]; ring
      rw [one,four] at lift
      have rem : m%4=1 := by
        have hfour : (m:ℤ)=1+4*(2^t*(3^e*(v/2:ℕ))) := by simpa only [mul_assoc] using lift
        omega
      obtain ⟨l,jl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
      have jsucc : j=(l+1)+1 := by omega
      have par : m%2≠0 := by omega
      have even : (T m)%2=0 := by unfold T; rw [if_neg par]; omega
      have slopes : slope j m=slope l (T (T m))*(3/4) := by
        rw [jsucc,slope_succ,slope_succ,if_neg par,if_pos even]; ring
      have ref : follow j m z=follow l (T (T m)) 1 := by
        rw [jsucc,follow,follow,one]
        norm_num [branch,par,even]
      rw [ref,slopes]
      apply le_trans _ (lower l (T (T m)) 1)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold slope; positivity)
      linarith
    · have hi : (2:ℚ)≤z := by exact_mod_cast (show (2:ℤ)≤z by omega)
      exact (mul_le_mul_of_nonneg_left (by linarith : 2+(2/3:ℚ)^k≤(z:ℚ)+1) β.le).trans (lower j m z)
  rw [rv,one_even_trace climb turn rise 1] at weighted
  have F : 0<(2:ℚ)+(2/3:ℚ)^k := by positivity
  have gain : slope j m ≤ c^H/2 := by
    apply le_of_mul_le_mul_right _ F
    simpa only [H,show (1:ℚ)+1=2 by norm_num] using weighted
  have ge : B≤P := by
    have le := mul_le_mul_of_nonneg_right gain Pp.le
    rw [sc] at le
    exact_mod_cast (le_of_mul_le_mul_left le (by unfold c; positivity) : (B:ℚ) ≤ P)
  have grow := Nat.mul_le_mul_right v ge
  have zz' : (1:ℤ)≤z := by omega
  dsimp [z] at zz'
  have nz : (B:ℤ)*v≤(P:ℤ)*v := by exact_mod_cast grow
  have nn : (n:ℤ)=1+(B:ℤ)*v := by
    exact_mod_cast (show n=1+B*v by change n-1=B*v at hv; omega)
  omega

theorem fixed_lead {n k r D : ℕ} (hk : 2≤k)
    (climb : ∀ i<k, ((T^[i]) n)%2≠0) (turn : ((T^[k]) n)%2=0)
    (rise : ∀ s<r, ((T^[k+1+s]) n)%2≠0)
    (unit : 3^(D+1) ∣ n-1) :
    ∀ m < n, ∀ j ≤ k+1+r+D, (T^[j]) m ≠ (T^[k+1+r]) n := by
  intro m hm j hj hit
  have h := odd_delay hk climb turn rise unit hm hit
  have o := odds_le j m
  omega

#print axioms odd_delay
#print axioms fixed_lead
end TwoRunClock.Replay
