import Mathlib

/-! Finite balanced coalescence on the two outer and middle edges of a Collatz triple. -/
namespace MixedTriple
open Function Finset

def shortcut (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + oddCount k (shortcut n)

theorem oddCount_add (p H m : ℕ) :
    oddCount (p+H) m = oddCount p m + oddCount H ((shortcut^[p]) m) := by
  induction p generalizing m with
  | zero => simp [oddCount]
  | succ p ih =>
    rw [Nat.succ_add, oddCount, ih, oddCount, iterate_succ_apply, Nat.add_assoc]

theorem shortcut_dyadic_shift_with_count (k n u : ℕ) :
    (shortcut^[k]) (n + 2 ^ k * u) = (shortcut^[k]) n + 3 ^ oddCount k n * u ∧
    oddCount k (n + 2 ^ k * u) = oddCount k n := by
  induction k generalizing n u with
  | zero => simp [oddCount]
  | succ k ih =>
    have hpad : (2 : ℕ) ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [pow_succ]; ring
    have hparity : (n + 2 ^ (k + 1) * u) % 2 = n % 2 := by rw [hpad]; omega
    simp only [iterate_succ_apply, oddCount, hparity]
    by_cases he : n % 2 = 0
    · have hstep : shortcut (n + 2 ^ (k + 1) * u) = shortcut n + 2 ^ k * u := by
        unfold shortcut
        rw [hparity]
        simp only [he, ite_true, hpad]
        omega
      simpa only [hstep, he, ite_true, zero_add] using ih (shortcut n) u
    · have hstep : shortcut (n + 2 ^ (k + 1) * u) = shortcut n + 2 ^ k * (3 * u) := by
        unfold shortcut
        rw [hparity]
        simp only [he, ite_false, hpad]
        rw [show (2 : ℕ) ^ k * (3 * u) = 3 * (2 ^ k * u) by ring]
        omega
      obtain ⟨hvalue, hcount⟩ := ih (shortcut n) (3 * u)
      simp only [hstep, he, ite_false, hcount]
      constructor
      · rw [hvalue, pow_add, pow_one]
        ring
      · trivial

def Fuse (h x y : ℕ) : Prop :=
  shortcut^[h] x = shortcut^[h] y ∧ oddCount h x = oddCount h y

def BothOpen (h n : ℕ) : Prop :=
  ¬ Fuse h (2*n+1) (2*n) ∧ ¬ Fuse h (2*n+1) (2*n+2)

private theorem add_start (h x y : ℕ) (u : ℕ) :
    Fuse h (x+2^h*u) (y+2^h*u) ↔ Fuse h x y := by
  obtain ⟨ax,cx⟩ := shortcut_dyadic_shift_with_count h x u
  obtain ⟨ay,cy⟩ := shortcut_dyadic_shift_with_count h y u
  unfold Fuse
  rw [ax,ay,cx,cy]
  constructor
  · rintro ⟨s,c⟩
    rw [c] at s
    exact ⟨Nat.add_right_cancel s,c⟩
  · rintro ⟨s,c⟩
    exact ⟨by rw [c,s],c⟩

private theorem residue (h x : ℕ) :
    Fuse h x (x+1) ↔ Fuse h (x%2^h) (x%2^h+1) := by
  have rep := Nat.mod_add_div x (2^h)
  have := add_start h (x%2^h) (x%2^h+1) (x/2^h)
  rwa [← Nat.add_right_comm,rep] at this

private theorem seven (r b q : ℕ) (hi : shortcut^[7] r=b) (hc : oddCount 7 r=3) :
    shortcut^[7] (r+128*q)=b+27*q ∧ oddCount 7 (r+128*q)=3 := by
  simpa only [hi,hc,show (2:ℕ)^7=128 by decide,show (3:ℕ)^3=27 by decide] using shortcut_dyadic_shift_with_count 7 r q

theorem cylinder (h q : ℕ) : BothOpen (7+h) (37+64*q) ↔
    ¬ Fuse h (16+27*q) (16+27*q+1) := by
  have A := seven 74 17 q (by decide +kernel) (by decide +kernel)
  have B := seven 75 16 q (by decide +kernel) (by decide +kernel)
  have C := seven 76 17 q (by decide +kernel) (by decide +kernel)
  have u : 2*(37+64*q)=74+128*q := by ring
  have v : 2*(37+64*q)+1=75+128*q := by ring
  have w : 2*(37+64*q)+2=76+128*q := by ring
  unfold BothOpen Fuse
  rw [v,w,u]
  have iter (n : ℕ) : shortcut^[7+h] n = shortcut^[h] (shortcut^[7] n) := by
    rw [Nat.add_comm,iterate_add_apply]
  simp only [iter,oddCount_add,A.1,A.2,B.1,B.2,C.1,C.2]
  simp [show 16+27*q+1=17+27*q by omega]

private def phase (h : ℕ) (x : Fin (2^h)) : Fin (2^h) :=
  ⟨(16+27*x.val)%2^h,Nat.mod_lt _ (by positivity)⟩

private theorem phase_injective (h : ℕ) : Injective (phase h) := by
  intro x y he
  have p : 16+27*x.val ≡ 16+27*y.val [MOD 2^h] := congrArg Fin.val he
  have c := p.add_left_cancel' 16
  have cop : Nat.Coprime (2^h) 27 := (by decide : Nat.Coprime 2 27).pow_left h
  have res := Nat.ModEq.cancel_left_of_coprime cop c
  apply Fin.ext
  simpa [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using res

open scoped Classical in
theorem cylinder_count (h : ℕ) :
    ((univ : Finset (Fin (2^h))).filter (fun q => BothOpen (7+h) (37+64*q.val))).card =
    ((univ : Finset (Fin (2^h))).filter (fun x => ¬ Fuse h x.val (x.val+1))).card := by
  classical
  let e := Equiv.ofBijective (phase h) (Finite.injective_iff_bijective.mp (phase_injective h))
  have agree (q : Fin (2^h)) : BothOpen (7+h) (37+64*q.val) ↔
      ¬ Fuse h (e q).val ((e q).val+1) := by
    exact (cylinder h q.val).trans (not_congr (residue h (16+27*q.val)))
  apply Finset.card_bij (fun q _ => e q)
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _,(agree q).mp (mem_filter.mp hq).2⟩
  · intro q _ r _ he
    exact e.injective he
  · intro x hx
    refine ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply x⟩
    exact (agree _).mpr (by simpa using (mem_filter.mp hx).2)

#print axioms cylinder
#print axioms cylinder_count
end MixedTriple
