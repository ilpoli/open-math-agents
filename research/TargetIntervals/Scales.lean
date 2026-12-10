import Intervals

/-! A block reaching a prescribed target can also have both its scale factor
and its ordinary arrival time bounded solely in terms of block length. -/
namespace TargetIntervals
open AlpacasGarner

theorem uniform_cost (L : ℕ) :
    ∃ C J : ℕ, ∀ b : ℕ, b%3≠0 → ∃ x H : ℕ,
      x+L≤C*b ∧ H≤J ∧ FirstBlock b L x H := by
  classical
  obtain ⟨a,h,d,ha,run⟩ := alpacas L 2
  let M := 3^(h-d)
  let W := 3*M
  let B := M*(2^h+2)+1
  have mp : 0<M := by dsimp [M];positivity
  let maxTime (r : ℕ) := if hr : r%3≠0 then Nat.find (multiple (h-d) r B hr) else 0
  let K := (Finset.range W).sup maxTime
  let C := a+2^d*2^K+L
  refine ⟨C,h+K,?_⟩
  intro b unit
  let r := b%W
  have div3 : 3∣W := dvd_mul_right _ _
  have ru : r%3≠0 := by simpa [r,Nat.mod_mod_of_dvd _ div3] using unit
  have wb : 0<W := by dsimp [W];positivity
  have rm := Nat.mod_lt b wb
  let m := maxTime r
  have mk : m≤K := Finset.le_sup (f:=maxTime) (Finset.mem_range.mpr rm)
  have ex : B≤m ∧ ∃ v, 2^m*r=1+M*v := by
    simpa [m,maxTime,ru,M] using Nat.find_spec (multiple (h-d) r B ru)
  obtain ⟨bm,v,vr⟩ := ex
  have mr : b ≡ r [MOD M] := by
    change b%M=(b%W)%M
    rw [Nat.mod_mod_of_dvd _ (show M∣W from dvd_mul_left M 3)]
  have spec : 2^m*b ≡ 1 [MOD M] := (mr.mul_left (2^m)).trans (by rw [vr];simp [Nat.ModEq])
  have bp : 0<b := by omega
  have p := Nat.mul_pos (Nat.two_pow_pos m) bp
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (show 1≤2^m*b from p)).mp spec.symm
  have eq : 2^m*b=1+M*z := by omega
  have high : 2^h*b<z := by
    have mlt : m < 2^m := Nat.lt_two_pow_self
    have far : M*(2^h+2)+1<2^m := by change B<2^m;omega
    have le := Nat.mul_lt_mul_of_pos_right far bp
    by_contra! h
    have up := Nat.mul_le_mul_left M h
    nlinarith only [eq,le,up,bp]
  have zle : z≤2^K*b :=
    (Nat.le_mul_of_pos_left z mp).trans ((by omega : M*z≤2^m*b).trans
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2) mk)))
  have za := Nat.le_mul_of_pos_left z (by positivity : 0<2^d)
  refine ⟨a+2^d*z,h+m,?_,by omega,?_⟩
  · have aL := Nat.le_mul_of_pos_right (a+L) bp
    have hZ := Nat.mul_le_mul_left (2^d) zle
    dsimp [C];nlinarith only [aL,hZ]
  · exact shift_run (by omega) (fun i hi => ⟨(run i hi).1,(run i hi).2.2⟩) bp eq (by omega)

#print axioms uniform_cost
end TargetIntervals
