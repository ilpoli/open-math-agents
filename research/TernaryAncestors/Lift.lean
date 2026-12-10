import ExitCriterion

/-! Constructing smaller ancestors by ternary refinement. -/

namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection

private theorem one_block {a : ℕ} (u : a%3 ≠ 0) :
    ∃ e b : ℕ, 0 < b ∧ b%3 ≠ 0 ∧ e ≤ 4 ∧
        ∀ w : ℕ, (T^[e]) (2^e*w+b)=3*w+a := by
  let r := a%9
  let t := a/9
  have eq : a=9*t+r := by dsimp [t,r]; omega
  have casesR : r=1 ∨ r=2 ∨ r=4 ∨ r=5 ∨ r=7 ∨ r=8 := by dsimp [r]; omega
  have block (e z : ℕ) (ep : e ≤ 4) (zp : 0 < z) (zu : z%3 ≠ 0)
      (cert : affineOrbit e (2^e,z)=some (3,r)) :
      ∃ b : ℕ, 0 < b ∧ b%3 ≠ 0 ∧ e ≤ 4 ∧ ∀ w : ℕ, (T^[e]) (2^e*w+b)=3*w+a := by
    refine ⟨2^e*(3*t)+z,by omega,?_,ep,?_⟩
    · simpa [Nat.add_mod,Nat.mul_mod] using zu
    · intro w
      rw [show 2^e*w+(2^e*(3*t)+z)=2^e*(w+3*t)+z by ring,←upstream_orbit,
        affineOrbit_apply _ _ _ _ _ _ cert,eq]; ring
  rcases casesR with h|h|h|h|h|h
  · exact ⟨2,block 2 1 (by decide) (by decide) (by decide) (by rw [h]; decide)⟩
  · exact ⟨1,block 1 1 (by decide) (by decide) (by decide) (by rw [h]; decide)⟩
  · exact ⟨2,block 2 5 (by decide) (by decide) (by decide) (by rw [h]; decide)⟩
  · exact ⟨3,block 3 13 (by decide) (by decide) (by decide) (by rw [h]; decide)⟩
  · exact ⟨4,block 4 37 (by decide) (by decide) (by decide) (by rw [h]; decide)⟩
  · exact ⟨1,block 1 5 (by decide) (by decide) (by decide) (by rw [h]; decide)⟩

private theorem inverseBlocks (k f : ℕ) (unit : f%3 ≠ 0) :
    ∃ j a : ℕ, 0 < a ∧ a%3 ≠ 0 ∧ j ≤ 4*k ∧
        ∀ q : ℕ, (T^[j]) (2^j*q+a)=3^k*q+f := by
  induction k with
  | zero => exact ⟨0,f,by omega,unit,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨j,a,_,au,jc,hit⟩ := ih
    obtain ⟨e,b,bp,bu,ec,step⟩ := one_block au
    refine ⟨j+e,b,bp,bu,by omega,?_⟩
    intro q
    rw [iterate_add_apply,pow_add,show 2^j*2^e*q=2^e*(2^j*q) by ring,step,
      show 3*(2^j*q)=2^j*(3*q) by ring,hit,pow_succ]; ring

/-- Inside every unit ternary class is a whole ternary progression with a
fixed smaller coprime direct ancestor on every member. -/
theorem refinable (k f : ℕ) (unit : f%3 ≠ 0) :
    ∃ p a J : ℕ, Odd p ∧ 0 < p ∧ J ≤ 12*k+2 ∧
      ∀ t : ℕ, ∃ m : ℕ, 0 < m ∧ m < 3^k*(p*t+a)+f ∧ m%3 ≠ 0 ∧
        (T^[J]) m=3^k*(p*t+a)+f := by
  obtain ⟨j,b,bp,_,budget,lift⟩ := inverseBlocks k f unit
  let s := 2*(j+1)
  let p := 3^(s+1)
  have pp : 0 < p := by dsimp [p]; positivity
  have cp : Nat.Coprime (2^j) p := ((by decide : Nat.Coprime 2 3).pow_left j).pow_right _
  obtain ⟨x,_,hx⟩ := Nat.exists_mul_mod_eq_of_coprime (((p-1)*(b+1))%p) cp (by omega)
  have plus : p ∣ 2^j*x+b+1 := by
    have hh : 2^j*x ≡ (p-1)*(b+1) [MOD p] := by simpa [Nat.ModEq] using hx
    have cb : (p-1)*(b+1)+(b+1)=p*(b+1) := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ p)
      nlinarith only [congrArg (·*(b+1)) this]
    apply Nat.modEq_zero_iff_dvd.mp
    rw [Nat.add_assoc]
    exact (hh.add_right _).trans (cb ▸ (dvd_mul_right p (b+1)).modEq_zero_nat)
  let a := x+p*(b+2)
  refine ⟨p,a,j+s,(by dsimp [p]; exact (by decide : Odd (3:ℕ)).pow),pp,(by dsimp [s]; omega),?_⟩
  intro t
  let q := p*t+a
  have qbig : b+1 < q := by
    have h := Nat.le_mul_of_pos_left (b+2) pp
    dsimp [q,a]; omega
  have qa : p ∣ 2^j*q+b+1 := by
    obtain ⟨v,hv⟩ := plus
    refine ⟨2^j*(t+(b+2))+v,?_⟩
    dsimp [q,a]
    linear_combination (norm := ring_nf) hv
  obtain ⟨w,hw⟩ := qa
  have wp : 0 < w := by by_contra! h; rw [show w=0 by omega,mul_zero] at hw; omega
  have shape : 2^j*q+b+1=3^s*(3*w) := by simpa [p,pow_succ,mul_assoc] using hw
  let m := 2^s*(3*w)-1
  have mp : 0 < m := by
    have cm := Nat.le_mul_of_pos_left (3*w) (by positivity : 0 < 2^s)
    dsimp [m]; omega
  have me : m+1=2^s*(3*w) := by dsimp only [m] at mp ⊢; omega
  have mu : m%3 ≠ 0 := by rw [show 2^s*(3*w)=3*(2^s*w) by ring] at me; omega
  have gain : 2^(j+1)*2^s ≤ 3^s := by
    dsimp [s]; rw [←pow_add,show j+1+2*(j+1)=3*(j+1) by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) _
  have lt : m < q := by
    have left := Nat.mul_le_mul_right (3*w) gain
    rw [mul_assoc,←me,←shape,pow_succ] at left
    by_contra! high
    have more := Nat.mul_le_mul_left (2^j*2) (show q+1 ≤ m+1 by omega)
    have big := Nat.le_mul_of_pos_left q (by positivity : 0 < 2^j)
    nlinarith only [more,left,big,qbig,pow_pos (by decide : 0 < 2) j]
  refine ⟨m,mp,lt.trans_le ((Nat.le_mul_of_pos_left q (by positivity : 0 < 3^k)).trans
    (Nat.le_add_right _ _)),mu,?_⟩
  rw [iterate_add_apply T j s,show (T^[s]) m=3^s*(3*w)-1 from run s _ (by omega),
    ←shape,Nat.add_sub_cancel]
  exact lift q

end TernaryAncestors
