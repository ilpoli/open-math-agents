import Prior

namespace CloitreReturns
open A078466ShortReturns

structure Letter where
  q : ℤ
  neg : Bool
  deriving DecidableEq, Repr

structure M where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def M.apply (m : M) (u : ℤ × ℤ) := (m.a*u.1+m.b*u.2, m.c*u.1+m.d*u.2)

def M.mul (m t : M) : M :=
  ⟨m.a*t.a+m.b*t.c, m.a*t.b+m.b*t.d, m.c*t.a+m.d*t.c, m.c*t.b+m.d*t.d⟩

theorem M.mul_apply (m t : M) (u : ℤ × ℤ) :
    (m.mul t).apply u = m.apply (t.apply u) := by
  ext <;> simp [M.mul,M.apply] <;> ring

def Letter.matrix (s : Letter) : M :=
  ⟨1,4+((if s.neg then -1 else 1)-2)*s.q,1,4-2*s.q⟩

def transfer : List Letter → M
  | [] => ⟨1,0,0,1⟩
  | a::w => a.matrix.mul (transfer w)

def gap (m : M) := (m.a-1)*(m.d-1)-m.b*m.c

def oriented (q : ℤ) (u : ℤ × ℤ) : Letter := ⟨q, decide (u.1 < u.2)⟩

theorem jump_apply {u v : ℤ × ℤ} {q : ℤ} (h : Jump q u v) :
    (oriented q u).matrix.apply v = u := by
  have h1 := h.gap
  have h2 := h.second
  by_cases hn : u.1 < u.2
  · rw [abs_of_neg (sub_neg.mpr hn)] at h1
    ext <;> simp [oriented,Letter.matrix,M.apply,hn] <;> linarith
  · rw [abs_of_nonneg (by omega)] at h1
    ext <;> simp [oriented,Letter.matrix,M.apply,hn] <;> linarith

inductive Path : List Letter → (ℤ × ℤ) → (ℤ × ℤ) → Prop
  | nil (u) : Path [] u u
  | cons {tail u v z} (l : Letter) (h : l.matrix.apply v = u) (rest : Path tail v z) :
      Path (l::tail) u z

theorem Path.evaluation {w u z} (p : Path w u z) : (transfer w).apply z = u := by
  induction p with
  | nil u => simp [transfer,M.apply]
  | cons l h rest ih => simpa only [transfer,M.mul_apply,ih] using h

theorem return_eq {w u} (p : Path w u u) (hy : u.2 ≠ 0) : gap (transfer w) = 0 := by
  let m := transfer w
  have h1 := congrArg Prod.fst p.evaluation
  have h2 := congrArg Prod.snd p.evaluation
  change m.a*u.1+m.b*u.2=u.1 at h1
  change m.c*u.1+m.d*u.2=u.2 at h2
  have h : gap m*u.2 = 0 := by
    unfold gap
    linear_combination (m.a-1)*h2 - m.c*h1
  exact (mul_eq_zero.mp h).resolve_right hy

theorem first_row_possible {w u} (p : Path w u u) (hx : 0 < u.1) (hy : 0 < u.2) :
    ((transfer w).a-1)*(transfer w).b ≤ 0 := by
  let m := transfer w
  have h := congrArg Prod.fst p.evaluation
  change m.a*u.1+m.b*u.2=u.1 at h
  by_contra! hpos
  rcases (mul_pos_iff.mp hpos) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · nlinarith [mul_pos ha hx,mul_pos hb hy]
  · nlinarith [mul_neg_of_neg_of_pos ha hx,mul_neg_of_neg_of_pos hb hy]

def redact (D : ℤ) (w : List Letter) := w.map fun l => {l with q := l.q % D}

structure M.Congr (D : ℤ) (s t : M) : Prop where
  a : s.a ≡ t.a [ZMOD D]
  b : s.b ≡ t.b [ZMOD D]
  c : s.c ≡ t.c [ZMOD D]
  d : s.d ≡ t.d [ZMOD D]

theorem transfer_congr (D : ℤ) (w : List Letter) :
    M.Congr D (transfer (redact D w)) (transfer w) := by
  induction w with
  | nil => exact ⟨.rfl,.rfl,.rfl,.rfl⟩
  | cons l w ih =>
    have hq : l.q % D ≡ l.q [ZMOD D] := Int.mod_modEq _ _
    have hb : 4+((if l.neg then -1 else 1)-2)*(l.q%D) ≡
        4+((if l.neg then -1 else 1)-2)*l.q [ZMOD D] :=
      Int.ModEq.rfl.add (Int.ModEq.rfl.mul hq)
    have hd : 4 - 2*(l.q%D) ≡ 4-2*l.q [ZMOD D] :=
      Int.ModEq.rfl.sub (Int.ModEq.rfl.mul hq)
    exact ⟨((Int.ModEq.rfl.mul ih.a).add (hb.mul ih.c)),
      ((Int.ModEq.rfl.mul ih.b).add (hb.mul ih.d)),
      ((Int.ModEq.rfl.mul ih.a).add (hd.mul ih.c)),
      ((Int.ModEq.rfl.mul ih.b).add (hd.mul ih.d))⟩

theorem modular_return {w u} (D : ℤ) (p : Path w u u) (hy : u.2 ≠ 0) :
    gap (transfer (redact D w)) % D = 0 := by
  have h := transfer_congr D w
  have c : gap (transfer (redact D w)) ≡ gap (transfer w) [ZMOD D] := (((h.a.sub Int.ModEq.rfl).mul (h.d.sub Int.ModEq.rfl)).sub (h.b.mul h.c))
  change gap (transfer (redact D w)) % D = gap (transfer w) % D at c
  simpa only [return_eq p hy,Int.zero_emod] using c

end CloitreReturns
#print axioms CloitreReturns.modular_return
