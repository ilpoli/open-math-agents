import TwoWaves

/-! A wave consists of a run of odd shortcut steps followed by pure halvings.
The predicates below measure both phases with the ordinary Collatz clock. -/
namespace CycleLogBound
open Function CollatzConjecture OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

private theorem count_add (x i j : ℕ) :
    oddSteps x (i+j)=oddSteps x i+oddSteps (collatzStep^[i] x) j := by
  simp only [oddSteps,Finset.card_filter,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_comm i t,iterate_add_apply]

private theorem pair (x : ℕ) (odd : x%2=1) :
    2*(collatzStep^[2] x+1)=3*(x+1) ∧ oddSteps x 2=1 := by
  have a := collatzStep_odd odd
  have even : (3*x+1)%2=0 := by omega
  have b := collatzStep_even even
  constructor
  · change 2*(collatzStep (collatzStep x)+1)=3*(x+1)
    rw [a,b];omega
  · simp only [oddSteps,Finset.card_filter,Finset.sum_range_succ,Finset.sum_range_zero,iterate_zero_apply,iterate_one,a,odd,even];norm_num

private theorem climb (x a : ℕ) (odd : ∀ i<a, (collatzStep^[2*i] x)%2=1) :
    2^a*(collatzStep^[2*a] x+1)=3^a*(x+1) ∧ oddSteps x (2*a)=a := by
  induction a with
  | zero => simp [oddSteps]
  | succ a ih =>
    obtain ⟨prod,count⟩ := ih (fun i hi => odd i (by omega))
    obtain ⟨step,single⟩ := pair _ (odd a (by omega))
    have sum : 2*(a+1)=2*a+2 := by omega
    rw [sum,count_add,count,single]
    refine ⟨?_,rfl⟩
    rw [Nat.add_comm (2*a) 2,iterate_add_apply,pow_succ,pow_succ]
    calc
      _ = 2^a*(2*(collatzStep^[2] (collatzStep^[2*a] x)+1)) := by ring
      _ = 3*(2^a*(collatzStep^[2*a] x+1)) := by rw [step];ring
      _ = _ := by rw [prod];ring

private theorem falling (x b : ℕ) (even : ∀ i<b, (collatzStep^[i] x)%2=0) :
    collatzStep^[b] x ≤ x ∧ oddSteps x b=0 := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    obtain ⟨le,count⟩ := ih (fun i hi => even i (by omega))
    have par := even b (by omega)
    rw [count_add,count,iterate_succ_apply']
    constructor
    · rw [collatzStep_even par];omega
    · simp [oddSteps,par]

def Wave (x a b : ℕ) : Prop :=
  (∀ i<a, (collatzStep^[2*i] x)%2=1) ∧
  ∀ i<b, (collatzStep^[i] (collatzStep^[2*a] x))%2=0

private theorem wave_size {x a b : ℕ} (h : Wave x a b) :
    2^a ≤ x+1 ∧ collatzStep^[2*a+b] x+1 ≤ (x+1)^2 ∧ oddSteps x (2*a+b)=a := by
  obtain ⟨prod,count⟩ := climb x a h.1
  obtain ⟨down,zero⟩ := falling _ b h.2
  have cop : Nat.Coprime (2^a) (3^a) := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right a
  have div : 2^a ∣ 3^a*(x+1) := ⟨_,prod.symm⟩
  have size := Nat.le_of_dvd (Nat.succ_pos x) (cop.dvd_of_dvd_mul_left div)
  refine ⟨size,?_,by rw [count_add,count,zero,Nat.add_zero]⟩
  have upper : 3^a*(x+1) ≤ 2^a*(2^a*(x+1)) := by
    rw [←Nat.mul_assoc,←mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3≤2*2) _)
  have peak := Nat.le_of_mul_le_mul_left (prod.le.trans upper) (by positivity : 0<2^a)
  rw [Nat.add_comm (2*a) b,iterate_add_apply,pow_two]
  exact ((Nat.succ_le_succ down).trans peak).trans (Nat.mul_le_mul_right _ size)

theorem no_two_wave_cycle {m a b c d : ℕ} (hm : 1 < m) (hk : 0 < (2*a+b)+(2*c+d))
    (least : ∀ i, m ≤ collatzStep^[i] m)
    (cyc : collatzStep^[(2*a+b)+(2*c+d)] m=m) (first : Wave m a b)
    (second : Wave (collatzStep^[2*a+b] m) c d) : False := by
  obtain ⟨size,transfer,count⟩ := wave_size first
  obtain ⟨size',_,count'⟩ := wave_size second
  apply no_tall_cycle hm hk cyc least
  rw [count_add,count,count',pow_add]
  calc
    _ ≤ (m+1)*(m+1)^2 := Nat.mul_le_mul size (size'.trans transfer)
    _ = _ := by ring

#print axioms no_two_wave_cycle
end CycleLogBound
