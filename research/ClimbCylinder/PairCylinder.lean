import Mathlib

/-! Synchronized shortcut iterates on dyadic classes of affine pairs. -/

namespace ClimbCylinder
open Function

def S (x : ℤ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- After any specified odd-slope substitution, a further binary class
has a common image at the same time along both branches. -/
def Fuse (M D : ℤ) : Prop :=
  ∃ j : ℕ, ∀ (p a : ℤ), p%2=1 → ∃ e : ℤ, ∀ t : ℤ,
    let x := p*(2^j*t+e)+a
    (S^[j]) (M*x+D)=(S^[j]) x

private theorem next {M D N E b c : ℤ} (hc : c%2=1)
    (edge : ∀ x : ℤ, x%2=b → S (M*x+D)=N*S x+E)
    (aff : ∀ x t : ℤ, x%2=b → S (2*t+x)=c*t+S x) (hb : b=0 ∨ b=1)
    (rest : Fuse N E) : Fuse M D := by
  obtain ⟨j,extend⟩ := rest
  refine ⟨j+1,?_⟩
  intro p a hp
  let digit := (b-a)%2
  let v := p*digit+a
  have hv : v%2=b := by
    dsimp [v,digit]
    rw [Int.add_emod,Int.mul_emod,hp]
    rcases hb with rfl | rfl <;> omega
  have cp : (c*p)%2=1 := by rw [Int.mul_emod,hc,hp]; decide
  obtain ⟨e,h⟩ := extend (c*p) (S v) cp
  refine ⟨2*e+digit,?_⟩
  intro t
  let q := 2^j*t+e
  have scale : p*(2^(j+1)*t+(2*e+digit))+a=2*(p*q)+v := by
    dsimp [q,v]; rw [pow_succ]; ring
  dsimp only
  rw [scale,iterate_succ_apply,iterate_succ_apply,edge _ (by omega),aff v (p*q) hv]
  simpa only [mul_assoc] using h t

private theorem evenBoth {M D : ℤ} (hd : D%2=0) (h : Fuse M (D/2)) :
    Fuse M D := by
  apply next (b:=0) (c:=1) (by decide) _ _ (Or.inl rfl) h
  · intro x hx
    have H : (M*x+D)%2=0 := by rw [Int.add_emod,Int.mul_emod,hx,hd]; simp
    simp only [S,H,hx,if_true]
    obtain ⟨u,hu⟩ : ∃ u : ℤ, x=2*u := ⟨x/2, by omega⟩
    rw [hu,show M*(2*u)+D=2*(M*u)+D by ring,show 2*u/2=u by omega]; omega
  · intro x t hx
    simp only [S,show (2*t+x)%2=0 by omega,hx,if_true]; omega

private theorem lowOdd {N D : ℤ} (hn : N%2=1) (hd : D%2=1)
    (h : Fuse N ((D-N)/2)) : Fuse (3*N) D := by
  apply next (b:=1) (c:=3) (by decide) _ _ (Or.inr rfl) h
  · intro x hx
    have H : (3*N*x+D)%2=0 := by
      rw [Int.add_emod,Int.mul_emod,Int.mul_emod 3 N,hn,hx,hd]; decide
    simp only [S,H,if_true,show x%2≠0 by omega,if_false]
    have eq : 2*((3*x+1)/2)=3*x+1 := by omega
    have eq' := congrArg (N * ·) eq
    change N*(2*((3*x+1)/2))=N*(3*x+1) at eq'
    ring_nf at eq' ⊢; omega
  · intro x t hx
    simp only [S,show (2*t+x)%2≠0 by omega,show x%2≠0 by omega,if_false]; omega

private theorem highOdd {D : ℤ} (hd : D%2=1) (h : Fuse 3 ((3*D+1)/2)) :
    Fuse 1 D := by
  apply next (b:=0) (c:=1) (by decide) _ _ (Or.inl rfl) h
  · intro x hx
    simp only [one_mul,S,show (x+D)%2≠0 by omega,hx,if_true,if_false]; omega
  · intro x t hx
    simp only [S,show (2*t+x)%2=0 by omega,hx,if_true]; omega

private theorem oddBoth {M : ℤ} (hm : M%2=1) (h : Fuse M ((1-M)/2)) :
    Fuse M 0 := by
  apply next (b:=1) (c:=3) (by decide) _ _ (Or.inr rfl) h
  · intro x hx
    have H : (M*x)%2=1 := by rw [Int.mul_emod,hm,hx]; decide
    simp only [add_zero,S,show (M*x)%2≠0 by omega,show x%2≠0 by omega,if_false]
    have eq : 2*((3*x+1)/2)=3*x+1 := by omega
    have eq' := congrArg (M * ·) eq
    change M*(2*((3*x+1)/2))=M*(3*x+1) at eq'
    ring_nf at eq' ⊢; omega
  · intro x t hx
    simp only [S,show (2*t+x)%2≠0 by omega,show x%2≠0 by omega,if_false]; omega

/-- An unequal parity round at equal slopes temporarily gives slope three.
The common even steps divide its positive offset until the lower branch
can take its compensating odd step. -/
private theorem compensate (E : ℕ) (he : 0<E)
    (small : ∀ i : ℕ, 2*i<E → Fuse 1 i) : Fuse 3 E := by
  by_cases ev : E%2=0
  · have step := compensate (E/2) (by omega) (fun i hi => small i (by omega))
    apply evenBoth (by exact_mod_cast ev)
    exact_mod_cast step
  · have step := small ((E-1)/2) (by omega)
    apply lowOdd (N:=1) (by decide) (by exact_mod_cast (show E%2=1 by omega))
    convert step using 1
    omega
termination_by E

private theorem equalNat (D : ℕ) : Fuse 1 D := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases zero : D=0
    · subst D
      exact ⟨0,fun _ _ _ => ⟨0,fun _ => by simp⟩⟩
    by_cases ev : D%2=0
    · apply evenBoth (by exact_mod_cast ev)
      exact_mod_cast ih (D/2) (by omega)
    · apply highOdd (by exact_mod_cast (show D%2=1 by omega))
      have h := compensate ((3*D+1)/2) (by omega) (fun i hi => ih i (by omega))
      exact_mod_cast h

private theorem equalInt (D : ℤ) : Fuse 1 D := by
  by_cases h : 0≤D
  · simpa only [Int.toNat_of_nonneg h] using equalNat D.toNat
  · obtain ⟨j,extend⟩ := equalNat (-D).toNat
    refine ⟨j,?_⟩
    intro p a hp
    obtain ⟨e,hj⟩ := extend p (a+D) hp
    refine ⟨e,fun t => ?_⟩
    have H := hj t
    dsimp only at H ⊢
    rw [Int.toNat_of_nonneg (by omega : 0≤ -D)] at H
    simpa only [one_mul,←add_assoc,add_neg_cancel_right] using H.symm

private theorem liftNonzero (N : ℤ) (hn : N%2=1) (prev : ∀ E, Fuse N E)
    (D : ℤ) (nz : D≠0) : Fuse (3*N) D := by
  by_cases ev : D%2=0
  · exact evenBoth ev (liftNonzero N hn prev (D/2) (by omega))
  · exact lowOdd hn (by omega) (prev _)
termination_by D.natAbs
decreasing_by omega

/-- For any power-of-three slope and signed displacement, every odd-slope
input progression has a binary subclass with synchronized shortcut tails. -/
theorem affine_fusion (d : ℕ) (D : ℤ) : Fuse (3^d) D := by
  induction d generalizing D with
  | zero => simpa using equalInt D
  | succ d ih =>
    have odd : (3:ℤ)^d%2=1 := by exact Int.odd_iff.mp ((by decide : Odd (3:ℤ)).pow)
    rw [pow_succ, mul_comm]
    by_cases zero : D=0
    · subst D
      apply oddBoth (by rw [Int.mul_emod,odd]; decide)
      apply liftNonzero _ odd ih
      have pos : (1:ℤ)≤3^d := one_le_pow₀ (by decide)
      omega
    · exact liftNonzero _ odd ih _ zero

#print axioms affine_fusion
end ClimbCylinder
