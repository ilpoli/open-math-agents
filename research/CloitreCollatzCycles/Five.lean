import ReturnMatrix

namespace CloitreReturns
open A078466ShortReturns

abbrev D : ℤ := 4096
def cap (l : Letter) : Letter := {l with q := l.q % D}
def scales : List ℤ := [2,4,8,16,32,64,128,256,512,1024,2048,0]
def powLetter (l : Letter) := ∃ k : ℕ, l.q = (2:ℤ)^(k+1)

theorem power_cases {q : ℤ} (k : ℕ) (h : q = 2^(k+1)) :
    q%D ∈ scales ∧ (q%D ≠ 0 → q % D = q) ∧ (q%D = 2 ↔ q = 2) := by
  subst q
  by_cases hk : k < 11
  · interval_cases k <;> decide
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 11 ≤ k)
    rw [show k+1=12+j by omega, pow_add, show (2:ℤ)^12=D by decide, Int.mul_emod_right]
    refine ⟨by decide,by simp,?_⟩
    have hpos : (0:ℤ)<2^j := by positivity
    change 0=2 ↔ 4096*2^j=2
    omega

def pass (w : List Letter) : Bool :=
  let m := transfer w
  if w.any (fun l => l.q == 0) then gap m % D == 0
  else gap m == 0 && decide ((m.a-1)*m.b ≤ 0)

theorem pass_closed {w u} (p : Path w u u) (hx : 0 < u.1) (hy : 0 < u.2)
    (legal : ∀ l ∈ w, powLetter l) : pass (w.map cap) = true := by
  unfold pass
  dsimp only
  split
  · exact beq_iff_eq.mpr (modular_return D p (by omega))
  · rename_i h
    have same : w.map cap = w := by
      conv_rhs => rw [← List.map_id w]
      apply List.map_congr_left
      intro l hl
      obtain ⟨k,hk⟩ := legal l hl
      have nz : (cap l).q ≠ 0 := by
        intro hz
        exact h (List.any_eq_true.mpr ⟨cap l,List.mem_map_of_mem hl,beq_iff_eq.mpr hz⟩)
      have := (power_cases k hk).2.1 nz
      cases l; simp_all [cap]
    rw [same]
    simp [return_eq p (by omega), first_row_possible p hx hy]

def choices (prev : Letter) : List Letter :=
  (scales.map (fun q => ⟨q,false⟩)) ++
  (if prev.q == 2 then scales.map (fun q => ⟨q,true⟩) else [])

theorem next_mem {prev l : Letter} (hp : powLetter prev) (hl : powLetter l)
    (ok : l.neg = true → prev.q=2) : cap l ∈ choices (cap prev) := by
  obtain ⟨kp,hkp⟩ := hp
  obtain ⟨k,hk⟩ := hl
  have hedge := power_cases k hk
  unfold choices
  cases hsign : l.neg
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hedge.1,by cases l; simp_all [cap]⟩)
  · have hq : (cap prev).q = 2 := (power_cases kp hkp).2.2.mpr (ok hsign)
    simp only [hq,beq_self_eq_true,if_true]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hedge.1,by cases l; simp_all [cap]⟩)

def verify (a b c d e : Letter) : Bool :=
  !(pass [a,b,c,d,e] && pass [b,c,d,e,a] && pass [c,d,e,a,b] &&
    pass [d,e,a,b,c] && pass [e,a,b,c,d]) || (a.neg && !(e.q == 2))

def block (a b c : Letter) : Bool :=
  (choices c).all fun d => (choices d).all fun e => verify a b c d e

def rows (a b : Letter) : Bool := (choices b).all fun c => block a b c

end CloitreReturns
