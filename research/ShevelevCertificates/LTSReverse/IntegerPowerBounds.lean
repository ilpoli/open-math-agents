import Mathlib

/-! Compare large integer powers using certified 128-bit mantissa bounds. -/
namespace IntegerPowerBounds

structure Box where
  lo : ℕ
  hi : ℕ
  shift : ℕ

def Valid (b : Box) (x : ℕ) := b.lo*2^b.shift ≤ x ∧ x ≤ b.hi*2^b.shift

def atom (x : ℕ) : Box := ⟨x,x,0⟩

private theorem atom_valid (n : ℕ) : Valid (atom n) n := by simp [Valid,atom]

def product (a b : Box) : Box :=
  let l := a.lo*b.lo
  let h := a.hi*b.hi
  let d := h.log2-128
  let k := 2^d
  ⟨l/k, (h+k-1)/k, a.shift+b.shift+d⟩

private theorem product_valid {a b x y} (ax : Valid a x) (by' : Valid b y) :
    Valid (product a b) (x*y) := by
  let l := a.lo*b.lo
  let h := a.hi*b.hi
  let d := h.log2-128
  let k := 2^d
  let S := 2^(a.shift+b.shift)
  have kp : 0<k := by dsimp [k]; positivity
  have lower : (l/k)*k ≤ l := Nat.div_mul_le_self ..
  have upper : h ≤ ((h+k-1)/k)*k := by
    have := Nat.mod_add_div (h+k-1) k
    have := Nat.mod_lt (h+k-1) kp
    rw [Nat.mul_comm ((h+k-1)/k)]
    omega
  have lo : l*S ≤ x*y := by
    calc
      _ = (a.lo*2^a.shift)*(b.lo*2^b.shift) := by dsimp [l,S]; rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul ax.1 by'.1
  have hi : x*y ≤ h*S := by
    calc
      _ ≤ (a.hi*2^a.shift)*(b.hi*2^b.shift) := Nat.mul_le_mul ax.2 by'.2
      _ = _ := by dsimp [h,S]; rw [pow_add]; ring
  change (l/k)*2^(a.shift+b.shift+d) ≤ x*y ∧ x*y ≤ ((h+k-1)/k)*2^(a.shift+b.shift+d)
  rw [pow_add (2:ℕ) (a.shift+b.shift) d]
  change (l/k)*(S*k) ≤ x*y ∧ x*y ≤ ((h+k-1)/k)*(S*k)
  constructor
  · exact (by simpa only [Nat.mul_right_comm,Nat.mul_assoc,Nat.mul_comm S k] using Nat.mul_le_mul_right S lower : (l/k)*(S*k) ≤ l*S) |>.trans lo
  · exact hi.trans (by simpa only [Nat.mul_assoc,Nat.mul_comm k S] using Nat.mul_le_mul_right S upper)

def power (a e : ℕ) : Box :=
  if h : e=0 then atom 1 else
    let u := power a (e/2)
    let square := product u u
    if e%2=0 then square else product square (atom a)
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem power_valid (a e : ℕ) : Valid (power a e) (a^e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [power]
    split_ifs with hz he
    · subst e; simpa using atom_valid 1
    · have h := ih (e/2) (Nat.div_lt_self (by omega) (by decide))
      simpa only [←pow_add,show e/2+e/2=e by omega] using product_valid h h
    · have h := ih (e/2) (Nat.div_lt_self (by omega) (by decide))
      have hh := product_valid (product_valid h h) (atom_valid a)
      simpa only [←pow_add,←pow_succ,show e/2+e/2+1=e by omega] using hh

def less (a b : Box) : Bool :=
  decide (a.hi*2^(a.shift-b.shift)<b.lo*2^(b.shift-a.shift))

theorem less_sound {a b x y} (ax : Valid a x) (by' : Valid b y)
    (test : less a b=true) : x<y := by
  have h := of_decide_eq_true test
  let k := min a.shift b.shift
  have ha : a.shift-b.shift+k=a.shift := by dsimp [k]; omega
  have hb : b.shift-a.shift+k=b.shift := by dsimp [k]; omega
  have bound := Nat.mul_lt_mul_of_pos_right h (by positivity : 0<(2:ℕ)^k)
  simp only [Nat.mul_assoc,←pow_add,ha,hb] at bound
  exact ax.2.trans_lt (bound.trans_le by'.1)

theorem scaled_lt (u a p v b q : ℕ)
    (test : less (product (atom u) (power a p)) (product (atom v) (power b q))=true) :
    u*a^p<v*b^q := less_sound (product_valid (atom_valid _) (power_valid ..))
      (product_valid (atom_valid _) (power_valid ..)) test

theorem unscaled_lt (a p b q : ℕ)
    (test : less (product (atom 1) (power a p)) (product (atom 1) (power b q))=true) :
    a^p<b^q := by simpa only [one_mul] using scaled_lt 1 a p 1 b q test

end IntegerPowerBounds
