import Survivor3583

/-! A residue class whose certified visitor arrives during a strict excursion on both branches. -/

namespace ClimbCylinder
open Function TwoRunClock

private theorem image_shift (j a q : ℕ) :
    (T^[j]) (a+2^j*q)=(T^[j]) a+3^(Replay.odds j a)*q := by
  induction j generalizing a q with
  | zero => simp [Replay.odds]
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply,pow_succ,
      show a+2^j*2*q=a+2*(2^j*q) by ring,Replay.odds]
    by_cases ev : a%2=0
    · have eq : T (a+2*(2^j*q))=T a+2^j*q := by
        simp only [T,ev,show (a+2*(2^j*q))%2=0 by omega,if_true]; omega
      rw [eq,ih,if_pos ev,Nat.add_zero]
    · have eq : T (a+2*(2^j*q))=T a+2^j*(3*q) := by
        simp only [T,ev,show (a+2*(2^j*q))%2≠0 by omega,if_false]
        rw [show 2^j*(3*q)=3*(2^j*q) by ring]; omega
      rw [eq,ih,if_neg ev,pow_succ]; ring

private theorem affine_on {j a p : ℕ} (dv : 2^j ∣ p) (t : ℕ) :
    (T^[j]) (a+p*t)=(T^[j]) a+(3^(Replay.odds j a)*(p/2^j))*t := by
  obtain ⟨q,rfl⟩ := dv
  rw [Nat.mul_div_cancel_left _ (by positivity),Nat.mul_assoc,image_shift,mul_assoc]

private def strictCertificate (a p h : ℕ) : Prop :=
  ∀ i : Fin h, let j := i.val+1
    2^j ∣ p ∧ a<(T^[j]) a ∧ p≤3^(Replay.odds j a)*(p/2^j)

private instance (a p h : ℕ) : Decidable (strictCertificate a p h) := by
  unfold strictCertificate; infer_instance

private theorem strict_excursion {a p h : ℕ} (cert : strictCertificate a p h)
    (t i : ℕ) (hi : 0 < i) (hb : i≤h) : a+p*t < (T^[i]) (a+p*t) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  obtain ⟨dv,base,slope⟩ := cert ⟨j,by omega⟩
  rw [affine_on dv]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ slope)

def originalBase : ℕ := 549783372698800102988212735
def originalStride : ℕ := 1115404073787878720894140416
def visitorBase : ℕ := 165121248242652624925491199
def visitorStride : ℕ := 334999059820050306142568448

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem before_descent (t : ℕ) :
    let n := originalBase+originalStride*t
    let m := visitorBase+visitorStride*t
    n%4608=3583 ∧ n%6561=1 ∧ 0 < m ∧ m < n ∧ m%3=1 ∧
    (T^[74]) n=(T^[58]) m ∧
    (∀ i, 0 < i → i≤74 → n < (T^[i]) n) ∧ (∀ j, 0 < j → j≤58 → m < (T^[j]) m) := by
  have nc : strictCertificate originalBase originalStride 74 := by decide +kernel
  have mc : strictCertificate visitorBase visitorStride 58 := by decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,strict_excursion nc t,strict_excursion mc t⟩
  · dsimp [originalBase,originalStride]; omega
  · dsimp [originalBase,originalStride]; omega
  · dsimp [visitorBase,visitorStride]; omega
  · dsimp [visitorBase,visitorStride,originalBase,originalStride]; omega
  · dsimp [visitorBase,visitorStride]; omega
  · rw [affine_on (by decide : 2^74 ∣ originalStride),affine_on (by decide : 2^58 ∣ visitorStride)]
    congr 1

#print axioms before_descent
end ClimbCylinder
