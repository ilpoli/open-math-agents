import ExitCriterion

/-! A finite reverse-tree certificate excluding every smaller coprime source at an endpoint. -/

namespace CrestEntry
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection

def excludes (M n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => (a%3==0 && b%3==0) || (decide (M≤a) && decide (n≤b))
  | j+1, a, b =>
      (a%3==0 && b%3==0) ||
        (decide (M≤a) && decide (n≤b) && a%3==0 &&
          excludes M n j (2*a) (2*b) &&
          (b%3!=2 || excludes M n j (2*(a/3)) ((2*b-1)/3)))

theorem nonzero_mod {m : ℕ} (hm : m%3≠0) (j : ℕ) : ((T^[j]) m)%3≠0 := by
  induction j with
  | zero => exact hm
  | succ j ih =>
    rw [iterate_succ_apply']
    generalize (T^[j]) m = x at *
    unfold T
    split <;> omega

theorem excludes_sound {M n a b h : ℕ} (good : excludes M n h a b)
    (q m j : ℕ) (unit : m%3≠0) (lt : m < M*q+n) (hj : j≤h) :
    (T^[j]) m ≠ a*q+b := by
  induction h generalizing a b j with
  | zero =>
    have : j=0 := by omega
    subst j
    simp only [excludes,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    rcases good with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have eq : (a*q+b)%3=0 := by simp [Nat.add_mod,Nat.mul_mod,ha,hb]
      change m≠_
      omega
    · have := Nat.mul_le_mul_right q ha
      change m≠_
      omega
  | succ h ih =>
    simp only [excludes,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      bne_iff_ne] at good
    rcases good with ⟨ha,hb⟩ | ⟨⟨⟨⟨ha,hb⟩,ha3⟩,even⟩,odd⟩
    · have eq : (a*q+b)%3=0 := by simp [Nat.add_mod,Nat.mul_mod,ha,hb]
      have := nonzero_mod unit j
      omega
    · cases j with
      | zero =>
        change m≠_
        have := Nat.mul_le_mul_right q ha
        omega
      | succ j =>
        intro hit
        let x := (T^[j]) m
        rw [iterate_succ_apply'] at hit
        change T x=a*q+b at hit
        by_cases parity : x%2=0
        · have e : x=2*(a*q+b) := by simp only [T,parity,if_true] at hit; omega
          apply ih even j (by omega)
          change x=_
          rw [e]; ring
        · have e : 3*x+1=2*(a*q+b) := by simp only [T,parity,if_false] at hit; omega
          have aa : a=3*(a/3) := by omega
          have mul : a*q=3*((a/3)*q) := by conv_lhs => rw [aa,mul_assoc]
          have hb3 : b%3=2 := by omega
          exact (ih (odd.resolve_left (by simpa using hb3)) j (by omega)) (by
            change x=2*(a/3)*q+(2*b-1)/3
            rw [show 2*(a/3)*q=2*((a/3)*q) by ring]; omega)

end CrestEntry
