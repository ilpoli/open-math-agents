import InfiniteRise

/-! A common 18-step exit after deleting six odd steps from a long run. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection

private theorem target_class (p a b L low : ℕ) (odd : Odd p) :
    ∃ q t : ℕ, low < q ∧ p*q+a=2^L*t+b := by
  let N := 2^L
  have pos : 0<N := by dsimp [N]; positivity
  obtain ⟨q,v,high,eq⟩ := choose_run p (a+(N-1)*b) L (low+b) odd
  change p*q+(a+(N-1)*b)=N*v at eq
  have pp := Nat.le_mul_of_pos_left q (Odd.pos odd)
  have cb : (N-1)*b+b=N*b := by
    have := Nat.sub_add_cancel (by omega : 1≤N)
    nlinarith only [congrArg (·*b) this]
  have sub : N ∣ p*q+a-b := by
    apply Nat.modEq_zero_iff_dvd.mp
    have id : (p*q+a-b)+N*b=N*v := by omega
    simpa [Nat.ModEq,Nat.add_mod] using congrArg (·%N) id
  obtain ⟨t,ht⟩ := sub
  exact ⟨q,t,by omega,by change p*q+a=N*t+b; omega⟩

theorem aligned (A B H low : ℕ) (odd : Odd A) :
    ∃ q v t : ℕ, low < q ∧ A*q+B=2^H*v ∧ 3^(H+2)*v=262144*t+23913 := by
  let D := 3^(H+2)
  have dodd : Odd D := (by decide : Odd (3:ℕ)).pow
  obtain ⟨q,t,hi,eq⟩ := target_class (D*A) (D*B) (2^H*23913) (H+18) low (dodd.mul odd)
  have ee : D*(A*q+B)=2^H*(262144*t+23913) := by
    rw [pow_add,show (2:ℕ)^18=262144 by decide] at eq
    linear_combination (norm := ring_nf) eq
  have dvs : 2^H ∣ A*q+B := by
    apply ((Nat.coprime_two_left.mpr dodd).pow_left H).dvd_of_dvd_mul_left
    exact ⟨_,ee⟩
  obtain ⟨v,hv⟩ := dvs
  rw [hv,show D*(2^H*v)=2^H*(D*v) by ring] at ee
  exact ⟨q,v,t,hi,hv,Nat.eq_of_mul_eq_mul_left (by positivity) ee⟩

private theorem peak_meet (t : ℕ) :
    (T^[18]) (3^6*(262144*t+23913)-1)=(T^[18]) (262144*t+23912) := by
  have large := affineOrbit_apply 18 (3^6*262144) (3^6*23913-1) 2187 200 t (by decide)
  have small := affineOrbit_apply 18 262144 23912 2187 200 t (by decide)
  simp only [upstream_orbit] at large small
  rw [show 3^6*(262144*t+23913)-1=3^6*262144*t+(3^6*23913-1) by omega,large,small]

theorem short_exit {n y H v t : ℕ} (vp : 0<v) (first : (T^[9]) n=y)
    (shape : y+1=2^(8+H)*v) (small : y+1≤64*n) (unit : y%3≠0)
    (align : 3^(H+2)*v=262144*t+23913) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧ (T^[H+35]) n=(T^[H+20]) m ∧ m=2^(H+2)*v-1 := by
  let m := 2^(H+2)*v-1
  have powpos : 2≤2^(H+2)*v := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤H+2)
    have := Nat.le_mul_of_pos_right (2^(H+2)) vp
    omega
  have eq : y+1=64*(m+1) := by
    rw [shape,show 8+H=6+(H+2) by omega,pow_add,mul_assoc]
    dsimp [m]; rw [Nat.sub_add_cancel (by omega)]
  have uu : m%3≠0 := by omega
  refine ⟨m,by dsimp [m]; omega,by omega,uu,?_,rfl⟩
  have en : y=2^(8+H)*v-1 := by omega
  have big : (T^[9+(8+H)]) n=3^(8+H)*v-1 := by
    rw [Nat.add_comm 9 (8+H),iterate_add_apply T (8+H) 9,first,en,run _ _ vp]
  have little : (T^[H+2]) m=3^(H+2)*v-1 := run _ _ vp
  rw [show H+35=18+(9+(8+H)) by omega,iterate_add_apply T 18 (9+(8+H)),big,
    show H+20=18+(H+2) by omega,iterate_add_apply T 18 (H+2),little,
    show 8+H=6+(H+2) by omega,pow_add,mul_assoc,align]
  exact peak_meet t

end CrestEntry
