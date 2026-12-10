import NoVisitor

/-! Prune a finite Collatz inverse tree using the largest possible forward gain. -/
namespace TernaryAncestors
open Function TwoRunClock CrestEntry

private theorem gain (j m : ℕ) : 2^j*((T^[j]) m+1) ≤ 3^j*(m+1) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply,pow_succ,pow_succ]
    have edge : 2*(T m+1)≤3*(m+1) := by unfold T; split <;> omega
    calc
      _ = 2*(2^j*((T^[j]) (T m)+1)) := by ring
      _ ≤ 2*(3^j*(T m+1)) := Nat.mul_le_mul_left 2 (ih _)
      _ = 3^j*(2*(T m+1)) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left (3^j) edge

private theorem upper_clock {m n y j h : ℕ} (lt : m<n) (clock : j≤h)
    (bound : 3^h*(n+1)≤2^h*(y+1)) : (T^[j]) m ≠ y := by
  intro hit
  have g := gain j m
  rw [hit] at g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le clock
  have u := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) k) g
  rw [pow_add,pow_add] at bound
  have x : 2^j*2^k*(y+1)≤3^j*3^k*(m+1) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using u
  have := Nat.le_of_mul_le_mul_left (bound.trans x) (by positivity)
  omega

def outside (M n a b h : ℕ) : Bool :=
  decide (3^h*M≤2^h*a ∧ 3^h*(n+1)≤2^h*(b+1))

def prune (M n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a,b => (a%3==0 && b%3==0) || decide (M≤a ∧ n≤b)
  | j+1,a,b =>
    (a%3==0 && b%3==0) || outside M n a b (j+1) ||
      (decide (M≤a ∧ n≤b) && a%3==0 &&
        prune M n j (2*a) (2*b) &&
        (b%3!=2 || prune M n j (2*(a/3)) ((2*b-1)/3)))

theorem prune_sound {M n a b h : ℕ} (good : prune M n h a b)
    (q m j : ℕ) (unit : m%3≠0) (lt : m<M*q+n) (clock : j≤h) :
    (T^[j]) m≠a*q+b := by
  induction h generalizing a b j with
  | zero =>
    have : j=0 := by omega
    subst j
    simp only [prune,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    rcases good with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · change m≠_
      have : (a*q+b)%3=0 := by simp [Nat.add_mod,Nat.mul_mod,ha,hb]
      omega
    · change m≠_
      have := Nat.mul_le_mul_right q ha
      omega
  | succ h ih =>
    simp only [prune,outside,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
      decide_eq_true_eq] at good
    rcases good with ((⟨ha,hb⟩ | ⟨ha,hb⟩) | ⟨⟨⟨⟨ha,hb⟩,ha3⟩,he⟩,ho⟩)
    · have eq : (a*q+b)%3=0 := by simp [Nat.add_mod,Nat.mul_mod,ha,hb]
      intro hit
      have := nonzero_mod unit j
      omega
    · apply upper_clock lt clock
      have bound := Nat.add_le_add (Nat.mul_le_mul_right q ha) hb
      simpa only [mul_add,mul_assoc,add_assoc] using bound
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
          apply ih he j (by omega)
          change x=_; rw [e]; ring
        · have e : 3*x+1=2*(a*q+b) := by simp only [T,parity,if_false] at hit; omega
          have aa : a=3*(a/3) := by omega
          have mul : a*q=3*((a/3)*q) := by conv_lhs => rw [aa,mul_assoc]
          have hb3 : b%3=2 := by omega
          apply ih (ho.resolve_left (by omega)) j (by omega)
          change x=2*(a/3)*q+(2*b-1)/3
          rw [show 2*(a/3)*q=2*((a/3)*q) by ring]
          omega

end TernaryAncestors
