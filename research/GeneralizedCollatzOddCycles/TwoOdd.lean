import OMAStatements.S_mo_456471

namespace TwoOdd
open OMA.S_mo_456471 Function

theorem halve_pow (q a m : ℕ) : (step q)^[a] (2^a*m) = m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iterate_succ_apply]
    have eq1 : 2^(a+1)*m = 2*(2^a*m) := by rw [pow_succ]; ring
    simpa [eq1,step] using ih

theorem jump {q a m y : ℕ} (hm : Odd m) (h : q*m+1=2^a*y) :
    (step q)^[a+1] m = y := by
  rw [iterate_succ_apply]
  have eq1 : step q m = q*m+1 := by simp [step,Nat.odd_iff.mp hm]
  rw [eq1,h,halve_pow]

theorem actual_cycle {q a b m y : ℕ} (hm : Odd m) (hy : Odd y) (h1 : 1 < y)
    (h : q*m+1=2^a*y) (g : q*y+1=2^b*m) : hasNontrivialCycle q :=
  ⟨y,h1,hy,a+1+(b+1),by omega,by rw [iterate_add_apply,jump hy g,jump hm h]⟩

/-- Eliminate both odd entries except for the minimum. -/
theorem shape {q m y a b : ℕ} (hq : 0 < q) (hm : 0 < m) (hlt : m < y)
    (u : q*m+1=2^a*y) (v : q*y+1=2^b*m) :
    (2^(a+b)).sqrt = q ∧ (2^(a+b)-q^2)*m = q+2^a ∧ 2^a ≤ q := by
  have cap : 2^a ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul (show q+1 ≤ 2^a by omega) (show m+1 ≤ y by omega)
    nlinarith
  have eq1 : 2^(a+b)*m = q^2*m + q + 2^a := by
    calc 2^(a+b)*m = 2^a*(2^b*m) := by rw [pow_add]; ring
         _ = q*(2^a*y) + 2^a := by rw [←v]; ring
         _ = _ := by rw [←u]; ring
  have lb : q^2 < 2^(a+b) := by
    by_contra! hl
    have hbad := Nat.mul_le_mul_right m hl
    rw [eq1] at hbad
    simp [Nat.add_assoc] at hbad
  have ub : 2^(a+b) < (q+1)^2 := by
    by_contra! hh
    have := Nat.mul_le_mul_right m hh
    nlinarith [Nat.mul_le_mul_left (2*q+1) hm]
  have sq := Nat.sqrt_le' (2^(a+b))
  have top := Nat.lt_succ_sqrt' (2^(a+b))
  refine ⟨?_,?_,cap⟩
  · apply le_antisymm
    · by_contra! hh
      have := Nat.pow_le_pow_left (show q+1 ≤ (2^(a+b)).sqrt by omega) 2
      omega
    · by_contra! hh
      have := Nat.pow_le_pow_left (show ((2^(a+b)).sqrt).succ ≤ q by omega) 2
      omega
  · rw [Nat.sub_mul,eq1]
    simp [Nat.add_assoc]

def listed (q m : ℕ) : Bool := (q == 5 && m == 1) || (q == 181 && (m == 27 || m == 35))

/-- The gap times the minimum lies strictly above q and at most 2q. -/
def checkShape (e : ℕ) : Bool :=
  let p := 2^e
  let q := p.sqrt
  let gap := p-q^2
  if q%2=0 ∨ gap=0 then true else
    (List.range ((2*q)/gap+1)).all fun m =>
      let t := gap*m-q
      !(m%2 == 1 && q < gap*m && 2^t.log2 == t) || listed q m

theorem checked {q m y a b : ℕ} (hq : Odd q) (hm : Odd m) (hlt : m < y)
    (u : q*m+1=2^a*y) (v : q*y+1=2^b*m) (ok : checkShape (a+b) = true) :
    listed q m = true := by
  obtain ⟨root,eq1,cap⟩ := shape hq.pos hm.pos hlt u v
  let gap := 2^(a+b)-q^2
  change gap*m = q+2^a at eq1
  have hp : 0 < 2^a := by positivity
  have hd : 0 < gap := by
    by_contra! h
    have he : gap=0 := by omega
    rw [he,zero_mul] at eq1
    omega
  have hn : m < 2*q/gap+1 := by
    have hh : m*gap ≤ 2*q := by rw [mul_comm,eq1]; omega
    have := (Nat.le_div_iff_mul_le hd).mpr hh
    omega
  simp only [checkShape,root,Nat.odd_iff.mp hq] at ok
  change (if 1=0 ∨ gap=0 then true else _) = true at ok
  rw [if_neg (by omega)] at ok
  have hh := List.all_eq_true.mp ok m (List.mem_range.mpr hn)
  have he : gap*m-q=2^a := by omega
  have hl : q < gap*m := by omega
  change (!((m%2 == 1) && decide (q < gap*m) && (2^(gap*m-q).log2 == gap*m-q)) || listed q m) = true at hh
  simpa [hl,he,Nat.log2_two_pow,Nat.odd_iff.mp hm] using hh

#print axioms checked
end TwoOdd
