import Triple

namespace MixedTriple
open Function Finset

private theorem pieces (H i x q : ℕ) (hi : i ≤ H) :
    shortcut^[i] (x + 2^H*q) = shortcut^[i] x + (2^(H-i)*3^oddCount i x)*q := by
  have poweq : (2:ℕ)^H=2^i*2^(H-i) := by
    rw [←pow_add,Nat.add_sub_of_le hi]
  rw [poweq,Nat.mul_assoc,(shortcut_dyadic_shift_with_count i x _).1]
  ring

private theorem parity_split {a b c d : ℕ} (h : 2^a*3^b=2^c*3^d) :
    a = c ∧ b = d := by
  have order (j k p r : ℕ) (hj : j < k) : 2^j*3^p ≠ 2^k*3^r := by
    intro eqn
    obtain ⟨l,hl⟩ : ∃ l, k=j+(l+1) := ⟨k-j-1,by omega⟩
    rw [hl,pow_add,mul_assoc] at eqn
    have eq1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j) eqn
    have ev : 2∣3^p := by
      rw [eq1,pow_succ']
      exact ⟨2^l * 3^r,by ring⟩
    have ho : 3^p % 2 = 1 := by simp [Nat.pow_mod]
    omega
  have eq : a=c := by
    rcases lt_trichotomy a c with h'|h'|h'
    · exact (order _ _ _ _ h' h).elim
    · exact h'
    · exact (order _ _ _ _ h' h.symm).elim
  subst c
  have E := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) h
  exact ⟨rfl,Nat.pow_right_injective (by decide : 2≤3) E⟩

private theorem two_roots {a b c d u v : ℕ}
    (huv : u≠v) (hu : a+b*u=c+d*u) (hv : a+b*v=c+d*v) : b=d ∧ a=c := by
  have eqn : (b:ℤ)*u - d*u = (b:ℤ)*v - d*v := by omega
  have z : ((b:ℤ)-d)*(u-v)=0 := by linarith only [eqn]
  rcases mul_eq_zero.mp z with h|h
  · have eq : b=d := by omega
    subst d
    exact ⟨rfl,by omega⟩
  · exact (huv (by omega)).elim

/-- Two different lifts meeting at the same pair of clocks force a balanced
meeting for the entire class, at equal clocks. -/
theorem rigidity {H i j a b u v : ℕ} (hi : i ≤ H) (hj : j ≤ H) (hd : u≠v)
    (hu : shortcut^[i] (a+2^H*u)=shortcut^[j] (b+2^H*u))
    (hv : shortcut^[i] (a+2^H*v)=shortcut^[j] (b+2^H*v)) :
    i=j ∧ Fuse i a b := by
  rw [pieces _ _ _ _ hi,pieces _ _ _ _ hj] at hu hv
  obtain ⟨s,e⟩ := two_roots hd hu hv
  obtain ⟨k,o⟩ := parity_split s
  have ij : i=j := by omega
  subst j
  exact ⟨rfl,e,o⟩

private theorem extend {i H a b : ℕ} (hi : i ≤ H) (fuse : Fuse i a b) : Fuse H a b := by
  obtain ⟨hit,count⟩ := fuse
  have hm : H=i+(H-i) := by omega
  have hI : ∀ x : ℕ, shortcut^[H] x=shortcut^[H-i] (shortcut^[i] x) := by
    intro x
    conv_lhs => rw [show H=(H-i)+i by omega,iterate_add_apply]
  have hO : ∀ x : ℕ, oddCount H x=oddCount i x+oddCount (H-i) (shortcut^[i] x) := by
    intro x
    conv_lhs => rw [hm,oddCount_add]
  exact ⟨by rw [hI,hI,hit],by rw [hO,hO,hit,count]⟩

/-- When balanced fusion fails, allowing two arbitrary clocks recovers at most
one lift per clock pair, even in an arbitrarily large finite set of lifts. -/
theorem exceptional_lifts {H a b : ℕ} (live : ¬Fuse H a b) (S : Finset ℕ)
    (meet : ∀ q ∈ S, ∃ i ≤ H, ∃ j ≤ H, shortcut^[i] (a+2^H*q)=shortcut^[j] (b+2^H*q)) :
    S.card ≤ (H+1)^2 := by
  classical
  choose i hi j hj hit using meet
  let f (q : S) : Fin (H+1) × Fin (H+1) :=
    (⟨i q q.prop,by have := hi q q.prop; omega⟩,⟨j q q.prop,by have := hj q q.prop; omega⟩)
  have inj : Injective f := by
    intro q r eqn
    by_contra miss
    have I : i q q.prop=i r r.prop := congrArg (fun z : Fin (H+1) × Fin (H+1) => z.1.val) eqn
    have J : j q q.prop=j r r.prop := congrArg (fun z : Fin (H+1) × Fin (H+1) => z.2.val) eqn
    have h := hit r r.prop
    rw [← I,← J] at h
    obtain ⟨_,fused⟩ := rigidity (hi q q.prop) (hj q q.prop)
      (fun he => miss (Subtype.ext he)) (hit q q.prop) h
    exact live (extend (hi q q.prop) fused)
  simpa [pow_two] using Fintype.card_le_of_injective f inj

#print axioms rigidity
#print axioms exceptional_lifts
end MixedTriple
