import AllSurvivors

/-! No finite binary refinement of a surviving mod-4608 class suffices for the affine sieve. -/

namespace CrestEntry
open Function CollatzOrbitIntersection

private theorem scale {k M r a b : ℕ} (h : affineOrbit k (M,r)=some (a,b)) :
    ∃ z : ℕ, Odd z ∧ a*2^k=M*z := by
  induction k generalizing a b with
  | zero =>
    simp [affineOrbit] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    cases prev : affineOrbit k (M,r) with
    | none => simp [affineOrbit,prev] at h
    | some p =>
      obtain ⟨x,y⟩ := p
      by_cases xe : x%2=0
      · have row : affineStep x y=(a,b) := by simpa [affineOrbit,prev,xe] using h
        obtain ⟨z,odd,eq⟩ := ih prev
        have dx : 2*(x/2)=x := by omega
        by_cases ye : y%2=0
        · simp only [affineStep,if_pos ye,Prod.mk.injEq] at row
          refine ⟨z,odd,?_⟩
          rw [←row.1,pow_succ,←eq]
          calc
            _ = (2*(x/2))*2^k := by ring
            _ = _ := by rw [dx]
        · simp only [affineStep,if_neg ye,Prod.mk.injEq] at row
          refine ⟨3*z,(by decide : Odd (3:ℕ)).mul odd,?_⟩
          rw [←row.1,pow_succ,show M*(3*z)=3*(M*z) by ring,←eq]
          calc
            _ = 3*((2*(x/2))*2^k) := by ring
            _ = _ := by rw [dx]
      · simp [affineOrbit,prev,xe] at h

/-- Keeping exactly two factors of three in the modulus limits any valid
affine visitor to at most one extra step, however fine its binary part. -/
theorem affine_lag {x r : ℕ} {c : Certificate} (h : valid (9*2^x) r c) :
    c.backward ≤ c.forward+1 := by
  obtain ⟨size,_,_,s3,_,hits,existsHit⟩ := h
  cases ef : affineOrbit c.forward (9*2^x,r) with
  | none => contradiction
  | some p =>
    obtain ⟨A,B⟩ := p
    have eb : affineOrbit c.backward (c.slope,c.offset)=some (A,B) := hits.symm.trans ef
    obtain ⟨v,vo,eq⟩ := scale ef
    obtain ⟨w,wo,back⟩ := scale eb
    by_contra! extra
    obtain ⟨g,bg⟩ := Nat.exists_eq_add_of_le (by omega : c.forward≤c.backward)
    rw [bg,pow_add,←mul_assoc,eq] at back
    have div : 2^(x+g) ∣ c.slope := by
      apply ((Nat.coprime_two_left.mpr wo).pow_left (x+g)).dvd_of_dvd_mul_right
      exact ⟨9*v,by rw [←back,pow_add]; ring⟩
    have both := ((by decide : Nat.Coprime 3 2).pow_right (x+g)).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero s3) div
    have sp : 0<c.slope := by
      have vv := Odd.pos vo
      have np : 0<9*2^x*v*2^g := by positivity
      by_contra! hz
      rw [show c.slope=0 by omega,zero_mul] at back; omega
    have lower := Nat.le_of_dvd sp both
    rw [pow_add,show 3*(2^x*2^g)=2^x*(3*2^g) by ring] at lower
    have cmp : 2^x*(3*2^g)≤2^x*9 := by simpa only [Nat.mul_comm 9 (2^x)] using lower.trans size
    have bound := Nat.le_of_mul_le_mul_left cmp (by positivity)
    have gg : 4≤2^g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤g)
    omega

/-- Even if each seed can select a different binary modulus and certificate,
a bounded list of forward dates cannot cover any of the original survivors. -/
theorem no_bounded_binary_cover {r : ℕ} (mem : r∈survivors) (H low : ℕ) :
    ∃ n : ℕ, low < n ∧ n%4608=r ∧ MeetsSmaller n ∧
      ∀ x : ℕ, ∀ c : Certificate, c.forward≤H → ¬valid (9*2^x) (n%(9*2^x)) c := by
  obtain ⟨n,high,rem,early,m,hp,lt,unit,hit,_⟩ := timed_meeting mem H low
  refine ⟨n,high,rem,⟨m,H+35,H+20,hp,lt,unit,hit⟩,?_⟩
  intro x c clk validCert
  let M := 9*2^x
  let q := n/M
  have en : M*q+n%M=n := by exact (Nat.add_comm _ _).trans (Nat.mod_add_div n M)
  have lag := affine_lag validCert
  obtain ⟨size,offset,less,div,good,agree,live⟩ := validCert
  cases ef : affineOrbit c.forward (M,n%M) with
  | none => exact live ef
  | some p =>
    obtain ⟨A,B⟩ := p
    have eb : affineOrbit c.backward (c.slope,c.offset)=some (A,B) := agree.symm.trans ef
    let m' := c.slope*q+c.offset
    have gt : m' < n := by
      have mul := Nat.mul_le_mul_right q size
      change c.slope*q ≤ M*q at mul
      change c.offset < n%M at less
      dsimp [m']; omega
    have gu : m'%3≠0 := by simpa [m',Nat.add_mod,Nat.mul_mod,div] using good
    have ff := affineOrbit_apply c.forward M (n%M) A B q ef
    rw [en] at ff
    exact early c.forward (by omega) m' gt gu c.backward lag
      ((affineOrbit_apply c.backward c.slope c.offset A B q eb).trans ff.symm)

#print axioms no_bounded_binary_cover
end CrestEntry
