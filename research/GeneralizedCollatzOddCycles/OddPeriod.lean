import TwoOddBounds
namespace TwoOdd

def strip (n : ℕ) : ℕ := if h : n ≠ 0 ∧ 2 ∣ n then strip (n/2) else n
decreasing_by omega

def oddStep (q m : ℕ) : ℕ := strip (q*m+1)

theorem decompose (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, n=2^a*strip n ∧ Odd (strip n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨a,ha,ho⟩ := ih (n/2) (by omega) (by omega)
      have ep : strip n=strip (n/2) := by rw [strip]; simp [he,Nat.ne_of_gt hn]
      exact ⟨a+1,by rw [ep,pow_succ]; nlinarith [show n=2*(n/2) by omega],ep ▸ ho⟩
    · have ep : strip n=n := by rw [strip]; simp [he]
      exact ⟨0,by simp [ep],by rw [ep,Nat.odd_iff]; omega⟩

set_option exponentiation.threshold 1100 in
theorem bounded_multiplier {q m y : ℕ} (hq : Odd q) (cap : q < 2^512)
    (hy : m < y) (hu : oddStep q m = y) (hv : oddStep q y = m) :
    (q=5 ∧ m=1 ∧ y=3) ∨ (q=181 ∧ m=27 ∧ y=611) ∨ (q=181 ∧ m=35 ∧ y=99) := by
  obtain ⟨a,ea,oy⟩ := decompose (q*m+1) (by omega)
  obtain ⟨b,eb,om⟩ := decompose (q*y+1) (by omega)
  change strip _ = y at hu
  change strip _ = m at hv
  rw [hu] at ea oy
  rw [hv] at eb om
  have info := shape hq.pos om.pos hy ea eb
  have root_small : (2^(a+b)).sqrt < 2^512 := info.1.trans_lt cap
  have upper := Nat.lt_succ_sqrt' (2^(a+b))
  have small : a+b ≤ 1024 := by
    have le : ((2^(a+b)).sqrt+1)^2 ≤ (2^512:ℕ)^2 :=
      Nat.pow_le_pow_left (by omega) 2
    rw [←pow_mul] at le
    apply le_of_lt
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    exact upper.trans_le le
  exact classification hq om oy hy ea eb small

/-- All points of least odd period two, including both rotations of each cycle. -/
theorem period_two {q m : ℕ} (hq : Odd q) (cap : q < 2^512) :
    (oddStep q (oddStep q m)=m ∧ oddStep q m ≠ m) ↔
      (q=5 ∧ (m=1 ∨ m=3)) ∨ (q=181 ∧ (m=27 ∨ m=611 ∨ m=35 ∨ m=99)) := by
  constructor
  · rintro ⟨ret,ne⟩
    rcases lt_or_gt_of_ne ne with h | h
    · have := bounded_multiplier hq cap h ret rfl
      rcases this with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;> simp
    · have := bounded_multiplier hq cap h rfl ret
      rcases this with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp
  · rintro (⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl | rfl | rfl⟩) <;> decide +kernel

theorem all_period_two {q m : ℕ} (hq : 0 < q) (cap : q < 2^512) :
    (oddStep q (oddStep q m)=m ∧ oddStep q m ≠ m) ↔
      (q=5 ∧ (m=1 ∨ m=3)) ∨ (q=181 ∧ (m=27 ∨ m=611 ∨ m=35 ∨ m=99)) := by
  by_cases ho : Odd q
  · exact period_two ho cap
  · have he : 2 ∣ q := by rw [Nat.odd_iff] at ho; omega
    have grow (n : ℕ) : n < oddStep q n := by
      have hn : ¬2 ∣ q*n+1 := by have := dvd_mul_of_dvd_left he n; omega
      unfold oddStep
      rw [strip, dif_neg (fun h => hn h.2)]
      nlinarith [Nat.mul_le_mul_right n (show 1 ≤ q by omega)]
    have nret : oddStep q (oddStep q m) ≠ m := ne_of_gt ((grow m).trans (grow _))
    have h5 : q ≠ 5 := by omega
    have h181 : q ≠ 181 := by omega
    simp [nret,h5,h181]

#print axioms all_period_two
end TwoOdd
