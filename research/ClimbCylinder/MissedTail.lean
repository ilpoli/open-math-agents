import ClimbVisitor

/-! Independent-clock obstructions for a fixed choice of the deleted run. -/

namespace ClimbCylinder
open Function TwoRunClock

private theorem image_pos {c : ℕ} (hc : 0<c) (j : ℕ) :
    0 < (T^[j]) c ∧ (T^[j]) c ≤ 2^j*c := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [iterate_succ_apply',pow_succ]
    have := ih.1
    have := ih.2
    rw [show 2^j*2*c=2*(2^j*c) by ring]
    generalize (T^[j]) c = x at *
    unfold T
    split <;> omega

/-- A shift by a multiple of 2^j changes the j-th image by a multiple
of the remaining factor q. -/
private theorem shift (j c q : ℕ) : (T^[j]) (2^j*q+c) ≡ (T^[j]) c [MOD q] := by
  induction j generalizing c q with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply,pow_succ,
      show 2^j*2*q+c=2*(2^j*q)+c by ring]
    by_cases he : c%2=0
    · have eq : T (2*(2^j*q)+c)=2^j*q+T c := by simp [T,he]; omega
      rw [eq]; exact ih _ _
    · have eq : T (2*(2^j*q)+c)=2^j*(3*q)+T c := by
        simp only [T,show (2*(2^j*q)+c)%2≠0 by omega,he,if_false]
        rw [show 2^j*(3*q)=3*(2^j*q) by ring]; omega
      rw [eq]
      exact (ih (T c) (3*q)).of_dvd (dvd_mul_left _ _)

private theorem pure_halves (a q : ℕ) : (T^[a]) (2^a*q)=q := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iterate_succ_apply,pow_succ,show 2^a*2*q=2*(2^a*q) by ring]
    simpa [T] using ih

/-- In a binary neighborhood of the rational reference -2/3, the
shorter peak reaches a multiple of q in two steps. The longer peak
retains a strictly positive residue too small to meet it. -/
theorem missed_tail {z h q g : ℕ} (hg : 0<g)
    (shape : 3*z+2=2^(h+2)*q) (large : 3*(2^(h+2)*(3^g-1))+2<q) :
    ∀ i≤h+2, ∀ j≤h+2, (T^[i]) z ≠ (T^[j]) (3^(g+1)*(z+1)-1) := by
  let c := 3^g-1
  have powpos : 3≤3^g := Nat.pow_le_pow_right (by decide : 0<3) hg
  have hp : 0<c := by dsimp [c]; omega
  have pe : 3*z+2=4*(2^h*q) := by rw [shape,pow_add]; ring
  have ze : z%2=0 := by omega
  have zo : (z/2)%2≠0 := by omega
  have first : T z=z/2 := by simp [T,ze]
  have second : (T^[2]) z=2^h*q := by
    change T (T z)=_
    rw [first]; unfold T; split <;> omega
  have high : 3^(g+1)*(z+1)-1=2^(h+2)*(3^g*q)+c := by
    have rewrite : 3^(g+1)*(z+1)=3^g*(3*z+2)+3^g := by rw [pow_succ]; ring
    rw [rewrite,shape,show 3^g*(2^(h+2)*q)=2^(h+2)*(3^g*q) by ring]
    dsimp [c]; omega
  intro i hi j hj hit
  let Y := (T^[j]) c
  have yb := image_pos hp j
  have ym : 3*Y+2<q := by
    have := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) hj)
    change 3*(2^(h+2)*c)+2<q at large
    dsimp [Y]; omega
  let f := h+2-j
  have splitH : h+2=j+f := by dsimp [f]; omega
  have rewrite : 2^(h+2)*(3^g*q)=2^j*((2^f*3^g)*q) := by
    rw [splitH,pow_add]; ring
  rw [high,rewrite] at hit
  have rem := (shift j c ((2^f*3^g)*q)).of_dvd (dvd_mul_left q _)
  rw [←hit] at rem
  change (T^[i]) z ≡ Y [MOD q] at rem
  have posY : 0<Y := yb.1
  have zeroImpossible (b : ℕ) (hb : b≤2) (hz : q ∣ 3*((T^[i]) z)+b) : False := by
    have cp := (rem.mul_left 3).add_right b
    have dv : q ∣ 3*Y+b := Nat.modEq_zero_iff_dvd.mp (cp.symm.trans hz.modEq_zero_nat)
    have := Nat.le_of_dvd (by omega : 0<3*Y+b) dv
    omega
  cases i with
  | zero =>
    apply zeroImpossible 2 (by decide)
    change q ∣ 3*z+2
    rw [shape]; exact dvd_mul_left _ _ 
  | succ i =>
    cases i with
    | zero =>
      apply zeroImpossible 1 (by decide)
      change q ∣ 3*T z+1
      rw [first,show 3*(z/2)+1=2*(2^h*q) by omega]
      exact dvd_mul_of_dvd_right (dvd_mul_left q _) _
    | succ i =>
      apply zeroImpossible 0 (by decide)
      have s : h=i+(h-i) := by omega
      rw [show i+1+1=i+2 by omega,iterate_add_apply T i 2,second,
        show 2^h*q=2^i*(2^(h-i)*q) by conv_lhs => rw [s,pow_add,mul_assoc],
        pure_halves,add_zero]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private theorem large_multiple (a C L H : ℕ) (odd : Odd C) :
    ∃ t q : ℕ, a+C*t=2^H*q ∧ L<q := by
  let B := 2^H
  have cop : Nat.Coprime B C := (Nat.coprime_two_left.mpr odd).pow_left H
  have cp : 0<C := Odd.pos odd
  have bp : 0<B := by dsimp [B]; positivity
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_of_coprime (a%C) cop (by omega)
  let q := b+C*(a+L+1)
  have qc : q ≡ b [MOD C] := by simp [Nat.ModEq,q]
  have bc : B*b ≡ a [MOD C] := by simpa [Nat.ModEq] using hb
  have eq := (qc.mul_left B).trans bc
  have qr := Nat.le_mul_of_pos_left (a+L+1) cp
  have br := Nat.le_mul_of_pos_left q bp
  have aq : a≤B*q := by dsimp [q] at *; omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' aq).mp eq.symm
  exact ⟨t,q,by dsimp [B] at *; omega,by dsimp [q]; omega⟩

/-- In the same cofactor progressions as the positive theorem there are
arbitrarily deep failures for this particular smaller source, even if
the two tails may take different numbers of steps. -/
theorem missed_in_progression (s g h v P : ℕ) (hg : 0<g) (hv : Odd v) (hp : Odd P) :
    ∃ t : ℕ, let w := v+2*P*t
      ∀ i≤h+2, ∀ j≤h+2, (T^[i]) (3^s*w-1) ≠ (T^[j]) (3^(s+(g+1))*w-1) := by
  let A := 3^(s+1)
  let a := (A*v-1)/2
  have ao : Odd A := (by decide : Odd (3:ℕ)).pow
  have av : (A*v)%2=1 := Nat.odd_iff.mp (ao.mul hv)
  have avId : A*v=2*a+1 := by dsimp [a]; omega
  obtain ⟨t,q,hq,hl⟩ := large_multiple a (A*P) (3*(2^(h+2)*(3^g-1))+2) (h+1) (ao.mul hp)
  let w := v+2*P*t
  have wp : 0<w := by have := Odd.pos hv; dsimp [w]; omega
  have ap : 0<3^s*w := by positivity
  have aw : A*w=2^(h+2)*q+1 := by
    dsimp [w]; rw [show h+2=(h+1)+1 by omega,pow_succ (2:ℕ) (h+1)]
    nlinarith only [avId,hq]
  have sh : 3*(3^s*w-1)+2=2^(h+2)*q := by
    change 3^(s+1)*w=_ at aw
    rw [pow_succ,show 3^s*3*w=3*(3^s*w) by ring] at aw
    omega
  refine ⟨t,?_⟩
  have tail := missed_tail hg sh hl
  have eq : 3^(g+1)*(3^s*w-1+1)=3^(s+(g+1))*w := by
    rw [Nat.sub_add_cancel ap,pow_add]; ring
  simpa only [eq] using tail

#print axioms missed_in_progression
end ClimbCylinder
