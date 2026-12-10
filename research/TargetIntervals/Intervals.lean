import Transport

namespace TargetIntervals
open Function AlpacasGarner TejonasGao

theorem residue (o b M : ℕ) (unit : b%3≠0) :
    ∃ m ≥ M, b ≡ 2^m [MOD 3^o] := by
  have bu : (b:ℤ)%3≠0 := by exact_mod_cast unit
  obtain ⟨m,hm,d⟩ := dos_genera_grande o b bu M
  refine ⟨m,hm,Nat.modEq_iff_dvd.mpr ?_⟩
  push_cast
  exact (pow_dvd_pow (3:ℤ) (by omega : o≤o+1)).trans d

theorem multiple (o b M : ℕ) (unit : b%3≠0) :
    ∃ m ≥ M, ∃ z, 2^m*b=1+3^o*z := by
  obtain ⟨u,_,bu⟩ := residue o b 0 unit
  obtain ⟨v,hv,one⟩ := residue o 1 (u+M) (by decide)
  let m := v-u
  have e : m+u=v := by dsimp [m];omega
  have h : 2^m*b ≡ 1 [MOD 3^o] := by
    exact (bu.mul_left (2^m)).trans (by rw [←pow_add,e]; exact one.symm)
  have bp : 0<b := by omega
  have pos : 0<2^m*b := by positivity
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' pos).mp h.symm
  exact ⟨m,by dsimp [m];omega,z,by omega⟩

theorem growth_floor (x i : ℕ) : x ≤ 2^i*collatz^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    let v := collatz^[i] x
    have le : v ≤ 2*collatz v := by unfold collatz;split <;> omega
    rw [iterate_succ_apply',pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ le)

theorem half_tail (b m j : ℕ) (le : j≤m) :
    collatz^[j] (2^m*b)=2^(m-j)*b := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iterate_succ_apply,pow_succ',mul_assoc]
      have half : collatz (2*(2^m*b))=2^m*b := by unfold collatz;simp
      rw [half,ih m (by omega),Nat.succ_sub_succ_eq_sub]

def FirstBlock (b L x H : ℕ) : Prop :=
  ∀ i≤L, collatz^[H] (x+i)=b ∧ ∀ j<H, b < collatz^[j] (x+i)

theorem shift_run {a h d b L m z : ℕ} (ha : 1<a)
    (run : ∀ i≤L, collatz^[h] (a+i)=1 ∧ pares (a+i) h=d)
    (bp : 0<b) (hz : 2^m*b=1+3^(h-d)*z)
    (xlarge : 2^h*b<a+2^d*z) : FirstBlock b L (a+2^d*z) (h+m) := by
  intro i hi
  obtain ⟨ends,cnt⟩ := run i hi
  have lift := first_lift (by omega : 1<a+i) ends z
  rw [cnt,←hz] at lift
  have add : (a+2^d*z)+i=(a+i)+2^d*z := by ring
  have atTail : collatz^[h] ((a+2^d*z)+i)=2^m*b := add ▸ lift
  constructor
  · rw [Nat.add_comm,iterate_add_apply,atTail,half_tail b m m le_rfl];simp
  · intro j hj
    by_cases early : j<h
    · have low := growth_floor ((a+2^d*z)+i) j
      by_contra! bad
      have lo := Nat.mul_le_mul_left (2^j) bad
      have up := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2) early.le)

      omega
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : h≤j)
      have km : k<m := by omega
      rw [hk,Nat.add_comm h k,iterate_add_apply,atTail,half_tail b m k km.le]
      have p : 1 < 2^(m-k) := Nat.one_lt_pow (by omega) (by decide)
      have more := Nat.mul_lt_mul_of_pos_right p bp
      simpa using more

/-- Every ternary unit is first visited at one common ordinary time by
arbitrarily far out intervals of arbitrarily many consecutive integers. -/
theorem simultaneous_first (b L N : ℕ) (unit : b%3≠0) :
    ∃ x H, N<x ∧ ∀ i≤L, collatz^[H] (x+i)=b ∧
      ∀ j<H, b < collatz^[j] (x+i) := by
  obtain ⟨a,h,d,ha,run⟩ := alpacas L 2
  let o := h-d
  let bound := N+2^h*b+1
  obtain ⟨m,hm,z,hz⟩ := multiple o b (3^o*bound+1) unit
  have bp : 0<b := by omega
  have mlt : m < 2^m := Nat.lt_two_pow_self
  have powle := Nat.le_mul_of_pos_right (2^m) bp
  have high : bound ≤ z := by
    by_contra! bad
    have := Nat.mul_le_mul_left (3^o) (show z≤bound by omega)
    omega
  let x := a+2^d*z
  have xlarge : bound ≤ x := by
    have := Nat.le_mul_of_pos_left z (by positivity : 0<2^d)
    dsimp [x];omega
  refine ⟨x,h+m,by dsimp [bound] at xlarge;omega,?_⟩
  apply shift_run (by omega : 1<a) (fun i hi => ⟨(run i hi).1,(run i hi).2.2⟩) bp hz
  change 2^h*b<x
  dsimp [bound] at xlarge
  omega

#print axioms simultaneous_first
end TargetIntervals
