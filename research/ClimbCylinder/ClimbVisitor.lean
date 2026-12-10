import PairCylinder
import Registered

/-! Smaller Collatz sources obtained by shortening the second odd run. -/

namespace ClimbCylinder
open Function TwoRunClock TwoRunClock.Sieve

private theorem agrees (j n : ℕ) : (S^[j]) (n:ℤ)=((T^[j]) n : ℕ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    simp only [S,T]
    split <;> split <;> omega

/-- The synchronized tail horizon is a function only of the deletion length. -/
noncomputable def tailHorizon (d : ℕ) : ℕ :=
  (affine_fusion d (((3^d-1)/2 : ℕ) : ℤ)).choose

/-- A fixed odd cofactor progression has a subprogression on which the
two peaks, after deleting d odd steps from the longer run, synchronize. -/
theorem peak_cylinder (s d v P : ℕ) (hv : v%2=1) (hp : P%2=1) :
    let j := tailHorizon d
    ∃ e : ℕ, ∀ t : ℕ,
      let w := v+2*P*(2^j*t+e)
      (T^[j+1]) (3^(s+d)*w-1)=(T^[j+1]) (3^s*w-1) := by
  let j := tailHorizon d
  let A : ℕ := 3^s
  let M : ℕ := 3^d
  let a := (A*v-1)/2
  let D : ℕ := (M-1)/2
  have ao : A%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have mo : M%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have av : (A*v)%2=1 := by rw [Nat.mul_mod,ao,hv]
  have ap : (A*P)%2=1 := by rw [Nat.mul_mod,ao,hp]
  have avId : A*v=2*a+1 := by dsimp [a]; omega
  have mId : M=2*D+1 := by
    have pos : 0<M := by dsimp [M]; positivity
    change M=2*((M-1)/2)+1
    omega
  obtain ⟨b,h⟩ := (affine_fusion d (D:ℤ)).choose_spec ((A*P:ℕ):ℤ) (a:ℤ) (by exact_mod_cast ap)
  have pw : (0:ℤ)<2^j := by positivity
  let e := (b % (2^j : ℤ)).toNat
  have ec : (e:ℤ)=b%2^j := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨e,?_⟩
  intro t
  let q := 2^j*t+e
  let w := v+2*P*q
  let x := A*P*q+a
  have qc : (q:ℤ)=2^j*((t:ℤ)-b/2^j)+b := by
    dsimp [q]; rw [ec,mul_sub]
    have := Int.emod_add_mul_ediv b (2^j)
    omega
  have H := h ((t:ℤ)-b/2^j)
  let y := ((A*P:ℕ):ℤ)*(2^j*((t:ℤ)-b/2^j)+b)+a
  change (S^[j]) ((M:ℤ)*y+D)=(S^[j]) y at H
  dsimp only [y] at H
  rw [←qc] at H
  have hit : (T^[j]) (M*x+D)=(T^[j]) x := by
    apply Int.ofNat_inj.mp
    rw [←agrees,←agrees]
    push_cast
    exact H
  have lo : A*w=2*x+1 := by dsimp [w,x]; nlinarith only [avId]
  have hi : 3^(s+d)*w=2*(M*x+D)+1 := by
    rw [pow_add,show 3^s*3^d*w=M*(A*w) by dsimp [A,M]; ring,lo]
    linarith only [mId]
  change (T^[j+1]) (3^(s+d)*w-1)=(T^[j+1]) (A*w-1)
  rw [iterate_succ_apply,iterate_succ_apply,hi,lo]
  simpa [T] using hit

/-- A meeting of the peaks with independent clocks supplies an explicit
smaller, coprime source for the ordinary Collatz reduction. -/
theorem visitor_of_peak_meeting {k s d U V i j : ℕ} (hk : 0<k) (hs : 0<s)
    (hU : 0<U) (hV : 0<V) (hd : Even d)
    (shape' : 3^k*U+1=2^(s+d+1)*V) (gain : 3^k+1<2^(k+d+1))
    (meeting : (T^[i]) (3^(s+d)*V-1)=(T^[j]) (3^s*V-1)) :
    0 < 2^s*V-1 ∧ 2^s*V-1 < 2^k*U-1 ∧ (2^s*V-1)%3=1 ∧
      (T^[k+1+(s+d)+i]) (2^k*U-1)=(T^[s+j]) (2^s*V-1) := by
  have eqn : 2^(d+1)*(2^s*V)=3^k*U+1 := by
    rw [shape',show s+d+1=s+(d+1) by omega,pow_add]; ring
  have small : 2^s*V<2^k*U := by
    have gg := Nat.mul_lt_mul_of_pos_right gain hU
    rw [show k+d+1=(d+1)+k by omega,pow_add] at gg
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(d+1))
    rw [eqn]; nlinarith only [gg,hU]
  have mod2 : 2^(d+1)%3=2 := by
    obtain ⟨z,rfl⟩ := hd
    rw [show z+z=2*z by omega,pow_succ,pow_mul]
    have m : (2^2 : ℕ)^z ≡ 1 [MOD 3] := by
      simpa using (show (2^2:ℕ) ≡ 1 [MOD 3] by decide).pow z
    exact m.mul_right 2
  have div3 : 3 ∣ 3^k*U := (dvd_pow_self 3 (by omega : k≠0)).trans (dvd_mul_right _ _)
  have mod3 := congrArg (·%3) eqn
  rw [Nat.mul_mod (2^(d+1)),mod2] at mod3
  have mpos : 2≤2^s*V := by
    have := Nat.pow_le_pow_right (by decide : 0<2) hs
    have := Nat.mul_le_mul_right (2^s) (show 1≤V by omega)
    omega
  refine ⟨by omega,by omega,by omega,?_⟩
  have turn : (T^[k+1]) (2^k*U-1)=2^(s+d)*V-1 := by
    rw [iterate_succ_apply',run k U hU]
    rw [pow_succ,show 2^(s+d)*2*V=2*(2^(s+d)*V) by ring] at shape'
    unfold T
    split <;> omega
  rw [Nat.add_comm (k+1+(s+d)) i,iterate_add_apply T i (k+1+(s+d)),
    Nat.add_comm (k+1) (s+d),iterate_add_apply T (s+d) (k+1),turn,run _ _ hV,
    Nat.add_comm s j,iterate_add_apply T j s,run _ _ hV]
  exact meeting

/-- Every solution of the two-run shape equation in an odd cofactor
progression produces a whole subprogression of smaller-source meetings. -/
theorem visitor_cylinder {k s d u v P : ℕ} (hk : 0<k) (hs : 0<s)
    (hu : 0<u) (hv : v%2=1) (hp : P%2=1) (hd : Even d)
    (shape : 3^k*u+1=2^(s+d+1)*v) (gain : 3^k+1<2^(k+d+1)) :
    let j := tailHorizon d
    ∃ e : ℕ, ∀ t : ℕ,
      let q := 2^j*t+e
      let U := u+2^(s+d+2)*P*q
      let V := v+2*(3^k*P)*q
      let n := 2^k*U-1
      let m := 2^s*V-1
      (0 < m) ∧ (m < n) ∧ m % 3 = 1 ∧
        (T^[k+1+(s+d)+(j+1)]) n=(T^[s+(j+1)]) m := by
  have threeOdd : (3^k*P)%2=1 := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul (Nat.odd_iff.mpr hp))
  let j := tailHorizon d
  obtain ⟨e,h⟩ := peak_cylinder s d v (3^k*P) hv threeOdd
  refine ⟨e,?_⟩
  intro t
  let q := 2^j*t+e
  let U := u+2^(s+d+2)*P*q
  let V := v+2*(3^k*P)*q
  have hU : 0<U := by dsimp [U]; omega
  have hV : 0<V := by dsimp [V]; omega
  have shape' : 3^k*U+1=2^(s+d+1)*V := by
    dsimp [U,V]; rw [show s+d+2=(s+d+1)+1 by omega,pow_succ (2:ℕ) (s+d+1)]
    nlinarith only [shape]
  exact visitor_of_peak_meeting hk hs hU hV hd shape' gain (h t)

#print axioms visitor_cylinder
end ClimbCylinder
