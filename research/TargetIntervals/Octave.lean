import GapCriterion

namespace TargetIntervals
open Function AlpacasGarner TejonasGao

private theorem residue_in_interval (M e B : ℕ) (mp : 0<M) (cp : Nat.Coprime (2^e) M) :
    ∃ v, B≤v ∧ v<B+M ∧ 2^e*v ≡ 1 [MOD M] := by
  obtain ⟨r,rr,inv⟩ := Nat.exists_mul_mod_eq_of_coprime 1 cp (by omega)
  let v := B+(r+M-B%M)%M
  have sm := Nat.mod_lt (r+M-B%M) mp
  have hB := Nat.mod_lt B mp
  have vr : v ≡ r [MOD M] := by
    change (B+(r+M-B%M)%M)%M=r%M
    calc
      _ = (B%M+(r+M-B%M))%M := by simp only [Nat.add_mod_mod,Nat.mod_add_mod]
      _ = (r+M)%M := by congr 1;omega
      _ = r%M := Nat.add_mod_right _ _
  exact ⟨v,by dsimp [v];omega,by dsimp [v];omega,
    (vr.mul_left (2^e)).trans (by simpa [Nat.ModEq] using inv)⟩

private theorem chain_cover (L : ℕ) (lo hi : ℕ → ℕ) (P : ℕ → Prop)
    (between : ∀ j, lo j < hi j ∧ hi j < lo (j+1))
    (near : ∀ j, hi j+L≤2*lo j ∧ lo (j+1)+L≤2*hi j)
    (good : ∀ j, P (lo j) ∧ P (hi j)) :
    ∀ X≥hi 0, ∃ x, X<x ∧ x+L≤2*X ∧ P x := by
  intro X hx
  have grows (k : ℕ) : k ≤ hi k := by
    induction k with
    | zero => omega
    | succ k ih => have := (between k).2.trans (between (k+1)).1;omega
  have existsK : ∃ k, X<hi k := ⟨X+1,by have := grows (X+1);omega⟩
  let k := Nat.find existsK
  have gt : X<hi k := Nat.find_spec existsK
  have kp : 0<k := by by_contra! h;rw [show k=0 by omega] at gt;omega
  obtain ⟨j,eq⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  have prev := Nat.find_min existsK (show j<k by omega)
  by_cases test : X<lo k
  · have nb := (near j).2
    exact ⟨lo k,test,by rw [eq];omega,(good k).1⟩
  · exact ⟨hi k,gt,by have := (near k).1;omega,(good k).2⟩

private theorem continue_block {v b L x H t : ℕ} (pref : FirstBlock v L x H)
    (vb : b<v) (hit : collatz^[t] v=b) (above : ∀ j<t,b<collatz^[j] v) :
    FirstBlock b L x (t+H) := by
  intro i hi
  obtain ⟨hv,more⟩ := pref i hi
  refine ⟨by rw [iterate_add_apply,hv,hit],?_⟩
  intro j hj
  by_cases early : j<H
  · exact vb.trans (more j early)
  · have eq : j-H+H=j := Nat.sub_add_cancel (by omega)
    rw [←eq,iterate_add_apply,hv]
    exact above _ (by omega)

private theorem compare {M A a z w y v L : ℕ} (mp : 0<M) (ap : 0<A)
    (left : y=1+M*z) (right : v=1+M*w) (ord : y<v)
    (margin : v+M*(L+2)≤2*y) :
    a+A*z<a+A*w ∧ a+A*w+L≤2*(a+A*z) := by
  have sw : M*z<M*w := by omega
  have zw := Nat.lt_of_mul_lt_mul_left sw
  have h : M*(w+L+2)≤M*(2*z)+1 := by
    nlinarith only [left,right,margin]
  have wl : w+L≤2*z := by
    by_contra! bad
    have := Nat.mul_le_mul_left M (show 2*z+2≤w+L+2 by omega)
    rw [Nat.mul_add] at this
    omega
  have ineq := Nat.mul_le_mul_left A wl
  have LL := Nat.le_mul_of_pos_left L ap
  constructor
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left zw ap) _
  · nlinarith only [ineq,LL]

/-- Every sufficiently large octave contains a full block of simultaneous
first entries into [1,b], whatever positive target b prime to 3 is chosen. -/
theorem every_octave (b L : ℕ) (unit : b%3≠0) :
    ∃ N, ∀ X≥N, ∃ x H, X<x ∧ x+L≤2*X ∧ FirstBlock b L x H := by
  classical
  obtain ⟨a,h,d,ha,run⟩ := alpacas L 2
  let M := 3^(h-d)
  let A := 2^d
  have mp : 0<M := by dsimp [M];positivity
  have ap : 0<A := by dsimp [A];positivity
  obtain ⟨V,t,large,core⟩ := simultaneous_first b (4*M) (b+5*M) unit
  let D := M*(2^h*(V+4*M)+L+4)+2
  let E := fun k : ℕ => 2^(D+k)
  have ep (k : ℕ) : D<E k := by
    have := Nat.lt_two_pow_self (n:=D+k)
    dsimp [E];omega
  have succE (k : ℕ) : E (k+1)=2*E k := by dsimp [E];rw [←Nat.add_assoc,pow_succ']
  have base (k : ℕ) : L+2≤E k := by
    have := Nat.le_mul_of_pos_left (2^h*(V+4*M)+L+4) mp
    have := ep k
    dsimp [D] at *;omega
  have row (k w : ℕ) (hw : w≤3*M) :
      ∃ v z H, V+w≤v ∧ v<V+w+M ∧ E k*v=1+M*z ∧ FirstBlock b L (a+A*z) H := by
    have cp : Nat.Coprime (E k) M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨v,lo,hi,inv⟩ := residue_in_interval M (D+k) (V+w) mp cp
    have vp : 0<v := by omega
    have pos := Nat.mul_pos (Nat.two_pow_pos (D+k)) vp
    obtain ⟨z,eq⟩ := (Nat.modEq_iff_dvd' (show 1≤2^(D+k)*v from pos)).mp inv.symm
    have yz : E k*v=1+M*z := by dsimp [E];omega
    have zm : 2^h*(V+4*M)+L+4≤z := by
      by_contra! bad
      have up := Nat.mul_le_mul_left M bad.le
      have low := Nat.le_mul_of_pos_right (E k) vp
      have deep := ep k
      dsimp [D] at deep;omega
    have za := Nat.le_mul_of_pos_left z ap
    have vsize := Nat.mul_le_mul_left (2^h) (show v≤V+4*M by omega)
    have pre := shift_run (by omega : 1<a)
      (fun i (hi : i≤L) => ⟨(run i hi).1,(run i hi).2.2⟩) vp yz
      (show 2^h*v<a+A*z by omega)
    obtain ⟨hc,above⟩ := core (v-V) (by omega)
    rw [Nat.add_sub_cancel' (show V≤v by omega)] at hc above
    exact ⟨v,z,t+(h+(D+k)),lo,hi,yz,continue_block pre (by omega) hc above⟩
  choose v z H vlo vhi val good using row
  let low := fun k => z k 0 (Nat.zero_le _)
  let high := fun k => z k (3*M) le_rfl
  let x := fun z : ℕ => a+A*z
  have pair (k : ℕ) :
      (x (low k)<x (high k) ∧ x (high k)+L≤2*x (low k)) ∧
      (x (high k)<x (low (k+1)) ∧ x (low (k+1))+L≤2*x (high k)) := by
    let l := v k 0 (Nat.zero_le _)
    let r := v k (3*M) le_rfl
    let s := v (k+1) 0 (Nat.zero_le _)
    have bounds : V≤l ∧ l<V+M ∧ V+3*M≤r ∧ r<V+4*M ∧ V≤s ∧ s<V+M := by
      have h1 := vlo k 0 (Nat.zero_le _);have h2 := vhi k 0 (Nat.zero_le _)
      have h3 := vlo k (3*M) le_rfl;have h4 := vhi k (3*M) le_rfl
      have h5 := vlo (k+1) 0 (Nat.zero_le _);have h6 := vhi (k+1) 0 (Nat.zero_le _)
      dsimp [l,r,s];omega
    have pos : 0<E k := Nat.two_pow_pos _
    have margin := Nat.mul_le_mul_left M (base k)
    constructor
    · apply compare mp ap (val k 0 (Nat.zero_le _)) (val k (3*M) le_rfl)
      · exact Nat.mul_lt_mul_of_pos_left (by change l<r;omega) pos
      · have hv := Nat.mul_le_mul_left (E k) (show r+M≤2*l by omega)
        change E k*r+M*(L+2)≤2*(E k*l)
        nlinarith only [hv,margin]
    · apply compare mp ap (val k (3*M) le_rfl) (val (k+1) 0 (Nat.zero_le _))
      · change E k*r<E (k+1)*s
        rw [succE]
        have hv := Nat.mul_lt_mul_of_pos_left (show r<2*s by omega) pos
        nlinarith only [hv]
      · change E (k+1)*s+M*(L+2)≤2*(E k*r)
        rw [succE]
        have hv := Nat.mul_le_mul_left (E k) (show 2*s+M≤2*r by omega)
        nlinarith only [hv,margin]
  refine ⟨x (high 0),?_⟩
  intro X hx
  obtain ⟨n,lo,hi,j,hj⟩ := chain_cover L (fun k => x (low k)) (fun k => x (high k)) (fun n => ∃ H, FirstBlock b L n H)
    (fun k => ⟨(pair k).1.1,(pair k).2.1⟩) (fun k => ⟨(pair k).1.2,(pair k).2.2⟩)
    (fun k => ⟨⟨_,good k 0 (Nat.zero_le _)⟩,⟨_,good k (3*M) le_rfl⟩⟩) X hx
  exact ⟨n,j,lo,hi,hj⟩

#print axioms every_octave
end TargetIntervals
