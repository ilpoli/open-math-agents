import FormalConjectures.Wikipedia.CollatzConjecture

/-! Coalescence before descent on a mixed odd-step prefix. -/

namespace ClimbVisitors
open CollatzConjecture Function

private abbrev Line := ℕ × ℕ
private def evalLine (p : Line) (t : ℕ) := p.1*t+p.2
private def nextLine (p : Line) : Line :=
  if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)
private theorem next_eval (p : Line) (h : p.1%2=0) (t : ℕ) :
    collatzStep (evalLine p t) = evalLine (nextLine p) t := by
  obtain ⟨a,b⟩ := p
  dsimp at h
  obtain ⟨u,hu⟩ : ∃ u, a=2*u := ⟨a/2, by omega⟩
  subst a
  change collatzStep (2*u*t+b)=_
  rw [show 2*u*t+b=2*(u*t)+b by ring]
  by_cases hb : b%2=0
  · have hh : Even (2*(u*t)+b) := Nat.even_iff.mpr (by omega)
    simp [collatzStep,hh,evalLine,nextLine,hb]
    omega
  · have hh : ¬ Even (2*(u*t)+b) := by rw [Nat.even_iff]; omega
    simp [collatzStep,hh,evalLine,nextLine,hb]
    ring

private def follows (p : Line) (path : List Line) (endPoint : Line) : Bool :=
  match path with
  | [] => p == endPoint
  | q :: qs => p.1%2 == 0 && nextLine p == q && follows q qs endPoint

private theorem trace (p : Line) (path : List Line) (q : Line)
    (h : follows p path q=true) (t : ℕ) :
    collatzStep^[path.length] (evalLine p t)=evalLine q t := by
  induction path generalizing p with
  | nil => simpa [follows] using congrArg (fun r => evalLine r t) (show p=q by simpa [follows] using h)
  | cons r rs ih =>
    simp [follows] at h
    rw [List.length_cons,iterate_succ_apply,next_eval p h.1.1,h.1.2,ih r h.2]

set_option maxHeartbeats 1600000 in
/-- Every member of a surviving residue class joins an orbit from a smaller positive start. -/
theorem mixed_merge (t : ℕ) :
    let n := 69984*t+54811
    let m := 65536*t+51327
    0 < m ∧ m < n ∧ n%32=27 ∧ n%9=1 ∧
      collatzStep^[7] n = 118098*t+92495 ∧ collatzStep^[25] m = 118098*t+92495 := by
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · exact trace (69984,54811)
      [(209952,164434), (104976,82217), (314928,246652), (157464,123326),
       (78732,61663), (236196,184990), (118098,92495)]
      (118098,92495) (by decide) t
  · exact trace (65536,51327)
      [(196608,153982), (98304,76991), (294912,230974), (147456,115487),
       (442368,346462), (221184,173231), (663552,519694), (331776,259847),
       (995328,779542), (497664,389771), (1492992,1169314), (746496,584657),
       (2239488,1753972), (1119744,876986), (559872,438493), (1679616,1315480),
       (839808,657740), (419904,328870), (209952,164435), (629856,493306),
       (314928,246653), (944784,739960), (472392,369980), (236196,184990),
       (118098,92495)]
      (118098,92495) (by decide) t

/-- If all smaller positive integers converge, so does this progression. -/
theorem mixed_converges_of_smaller (t : ℕ)
    (ih : ∀ m, 0 < m → m < 69984*t+54811 → ∃ k, collatzStep^[k] m=1) :
    ∃ k, collatzStep^[k] (69984*t+54811)=1 := by
  obtain ⟨pos,lt,_,_,left,right⟩ := mixed_merge t
  obtain ⟨k,hk⟩ := ih _ pos lt
  have cycle : collatzStep^[3] 1=1 := by decide
  have rep (j : ℕ) : collatzStep^[3*j] 1=1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,iterate_add_apply,cycle,ih]
  have h := rep 9
  rw [←hk,←iterate_add_apply] at h
  obtain ⟨l,hl⟩ : ∃ l, 3*9+k=l+25 := ⟨k+2,by omega⟩
  rw [hl,iterate_add_apply,right,←left,←iterate_add_apply] at h
  exact ⟨_,h.trans hk⟩

#print axioms mixed_merge
#print axioms mixed_converges_of_smaller
end ClimbVisitors
