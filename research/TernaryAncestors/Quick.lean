import Registered

/-! The finite sieve gives a coprime smaller visitor by forward date nine
outside the 112 original classes. Adapted from Manoharan's sieve. -/
namespace TernaryAncestors
open CollatzOrbitIntersection

def Quick (n : ℕ) : Prop :=
  ∃ m f b : ℕ, f≤9 ∧ 0 < m ∧ m < n ∧ m%3≠0 ∧ orbit f n=orbit b m

private theorem outside36 (n : Nat) (hn : 1 < n) (hn3 : n % 3 ≠ 0)
    (hr : n % 36 ∉ ([7,19,23,31] : List Nat)) : Quick n := by
  by_cases he : n % 2 = 0
  · refine ⟨n/2, 1, 0, by decide, by omega, by omega, by omega, ?_⟩
    simp [orbit, step, he]
  · by_cases h4 : n % 4 = 1
    · have ho : step n = (3*n+1)/2 := by simp [step, he]
      have hs : step (step n) = (3*n+1)/4 := by
        rw [ho]
        have he' : ((3*n+1)/2) % 2 = 0 := by omega
        unfold step
        rw [if_pos he']
        omega
      refine ⟨(3*n+1)/4, 2, 0, by decide, by omega, by omega, by omega, ?_⟩
      exact hs
    · have h2 : n % 3 = 2 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        omega
      have h9 : n % 9 ≠ 5 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        omega
      have hs : step ((2*n-1)/3) = n := by
        have hp : ((2*n-1)/3) % 2 ≠ 0 := by omega
        unfold step
        rw [if_neg hp]
        omega
      exact ⟨(2*n-1)/3, 0, 1, by decide, by omega, by omega, by omega, hs.symm⟩


private theorem cert_bound {r : ℕ} (h : r<4608)
    (sel : r%36 ∈ ([7,19,23,31] : List ℕ)) : (certificate r).forward≤9 := by
  have check : ∀ q : Fin 128,
      (certificate (36*q.val+7)).forward≤9 ∧ (certificate (36*q.val+19)).forward≤9 ∧
      (certificate (36*q.val+23)).forward≤9 ∧ (certificate (36*q.val+31)).forward≤9 := by
    decide +kernel
  obtain ⟨h0,h1,h2,h3⟩ := check ⟨r/36,by omega⟩
  simp at sel
  rcases sel with e|e|e|e
  · rwa [show r=36*(r/36)+7 by omega]
  · rwa [show r=36*(r/36)+19 by omega]
  · rwa [show r=36*(r/36)+23 by omega]
  · rwa [show r=36*(r/36)+31 by omega]

theorem quick_outside {n : ℕ} (big : 1<n) (unit : n%3≠0) (out : n%4608∉survivors) : Quick n := by
  by_cases sel : n%36 ∈ ([7,19,23,31] : List ℕ)
  · let r := n%4608
    let q := n/4608
    let c := certificate r
    have rr : r%36=n%36 := by dsimp [r]; omega
    have validC : valid 4608 r c := coverage ⟨r,Nat.mod_lt _ (by decide)⟩ (rr ▸ sel) out
    obtain ⟨small,pos,off,sl,un,hits,live⟩ := validC
    cases ef : affineOrbit c.forward (4608,r) with
    | none => exact (live ef).elim
    | some p =>
      obtain ⟨A,B⟩ := p
      have en : 4608*q+r=n := by dsimp [q,r]; omega
      refine ⟨c.slope*q+c.offset,c.forward,c.backward,cert_bound (Nat.mod_lt _ (by decide)) (rr ▸ sel),
        by omega,?_,?_,?_⟩
      · have := Nat.mul_le_mul_right q small; omega
      · simpa [Nat.add_mod,Nat.mul_mod,sl] using un
      · rw [←en,affineOrbit_apply _ _ _ _ _ q ef,affineOrbit_apply _ _ _ _ _ q (hits.symm.trans ef)]
  · exact outside36 n big unit sel

end TernaryAncestors
