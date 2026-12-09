import Five

namespace CloitreReturns
open A078466ShortReturns

structure Edge (u v : ℤ × ℤ) where
  k : ℕ
  jump : Jump ((2:ℤ)^(k+1)) u v

def Edge.letter {u v} (h : Edge u v) : Letter := oriented (2^(h.k+1)) u

theorem Edge.power {u v} (h : Edge u v) : powLetter h.letter := ⟨h.k,rfl⟩

private theorem scale_high {u v} (h : Edge u v) (hne : h.letter.q ≠ 2) :
    4 ≤ h.letter.q := by
  obtain ⟨k,hk⟩ := h.power
  rcases k with _ | k
  · simp [hk] at hne
  · rw [hk]
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 2 ≤ k+1+1)
    exact this

private theorem compatible {u v w} (h : Edge u v) (j : Edge v w)
    (hu : 0 < u.2) (hv : 0 < v.2) : j.letter.neg = true → h.letter.q = 2 := by
  intro neg
  by_contra hq
  have high := scale_high h hq
  have t := h.jump.second
  change v.1=u.2+(2*h.letter.q-4)*v.2 at t
  change decide (v.1 < v.2) = true at neg
  have hn := of_decide_eq_true neg
  nlinarith [mul_nonneg (show 0 ≤ 2*h.letter.q-5 by omega) hv.le]

private theorem path5 {u v w x y} (a : Edge u v) (b : Edge v w)
    (c : Edge w x) (d : Edge x y) (e : Edge y u) :
    Path [a.letter,b.letter,c.letter,d.letter,e.letter] u u :=
  .cons _ (jump_apply a.jump) (.cons _ (jump_apply b.jump) (.cons _ (jump_apply c.jump)
    (.cons _ (jump_apply d.jump) (.cons _ (jump_apply e.jump) (.nil _)))))

private theorem accepts {u v w x y} (a : Edge u v) (b : Edge v w)
    (c : Edge w x) (d : Edge x y) (e : Edge y u) (hu : 0 < u.1 ∧ 0 < u.2) :
    pass [cap a.letter,cap b.letter,cap c.letter,cap d.letter,cap e.letter] = true := by
  apply pass_closed (path5 a b c d e) hu.1 hu.2
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro l hl
  rcases hl with rfl|rfl|rfl|rfl|rfl
  · exact a.power
  · exact b.power
  · exact c.power
  · exact d.power
  · exact e.power

def Verified : Prop := ∀ s : Bool, (choices ⟨2,s⟩).all (rows ⟨2,s⟩) = true

private theorem not_low (table : Verified) {u v w x y} (a : Edge u v) (b : Edge v w)
    (c : Edge w x) (d : Edge x y) (e : Edge y u)
    (hu : 0 < u.1 ∧ 0 < u.2) (hv : 0 < v.1 ∧ 0 < v.2) (hw : 0 < w.1 ∧ 0 < w.2)
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) : a.letter.q ≠ 2 := by
  intro ha
  have A : cap a.letter = ⟨2,a.letter.neg⟩ := by simp [cap,ha]; decide
  have hb := next_mem a.power b.power (compatible a b hu.2 hv.2)
  have hc := next_mem b.power c.power (compatible b c hv.2 hw.2)
  have hd := next_mem c.power d.power (compatible c d hw.2 hx.2)
  have he := next_mem d.power e.power (compatible d e hx.2 hy.2)
  have tab : (choices (cap a.letter)).all (rows (cap a.letter)) = true := A ▸ table _
  have row := List.all_eq_true.mp tab _ hb
  have col := List.all_eq_true.mp row _ hc
  have chunk := List.all_eq_true.mp col _ hd
  have hit := List.all_eq_true.mp chunk _ he
  change verify (cap a.letter) (cap b.letter) (cap c.letter) (cap d.letter) (cap e.letter) = true at hit
  have allowed : (cap a.letter).neg = true → (cap e.letter).q = 2 := by
    intro hn
    obtain ⟨k,hk⟩ := e.power
    exact (power_cases k hk).2.2.mpr (compatible e a hy.2 hu.2 hn)
  simp only [verify,accepts a b c d e hu,accepts b c d e a hv,accepts c d e a b hw,
    accepts d e a b c hx,accepts e a b c d hy,Bool.and_self,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hit
  exact hit.2 (allowed hit.1)

/-- The only positive five-return cycles have the standard ratio 5 to 1. -/
theorem five_returns_of_table (table : Verified) {u v w x y} (a : Edge u v) (b : Edge v w)
    (c : Edge w x) (d : Edge x y) (e : Edge y u)
    (hu : 0 < u.1 ∧ 0 < u.2) (hv : 0 < v.1 ∧ 0 < v.2) (hw : 0 < w.1 ∧ 0 < w.2)
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) : Standard u := by
  have A := scale_high a (not_low table a b c d e hu hv hw hx hy)
  have B := scale_high b (not_low table b c d e a hv hw hx hy hu)
  have C := scale_high c (not_low table c d e a b hw hx hy hu hv)
  have F := scale_high d (not_low table d e a b c hx hy hu hv hw)
  have G := scale_high e (not_low table e a b c d hy hu hv hw hx)
  have high {i j} (h : Edge i j) (hq : 4 ≤ h.letter.q) (hi : 0 < i.2) (hj : 0 < j.2) :=
    energy_high_formula h.jump hq hi.le hj.le
  have ha := high a A hu.2 hv.2
  have hb := high b B hv.2 hw.2
  have hc := high c C hw.2 hx.2
  have hd := high d F hx.2 hy.2
  have he := high e G hy.2 hu.2
  have total : (a.letter.q-4)*v.2 + (b.letter.q-4)*w.2 + (c.letter.q-4)*x.2 +
     (d.letter.q-4)*y.2 + (e.letter.q-4)*u.2 = 0 := by
    simp only [Edge.letter,oriented]
    linear_combination -(ha+hb+hc+hd+he)
  have iA := mul_nonneg (sub_nonneg.mpr A) hv.2.le
  have iB := mul_nonneg (sub_nonneg.mpr B) hw.2.le
  have iC := mul_nonneg (sub_nonneg.mpr C) hx.2.le
  have iF := mul_nonneg (sub_nonneg.mpr F) hy.2.le
  have iG := mul_nonneg (sub_nonneg.mpr G) hu.2.le
  have get {i : ℤ} {z : ℤ × ℤ} (hz : 0 < z.2) (hn : (i-4)*z.2 = 0) : i=4 := by
    have := (mul_eq_zero.mp hn).resolve_right (by omega)
    omega
  have jA := get hv.2 (show (a.letter.q-4)*v.2=0 by omega)
  have jB := get hw.2 (show (b.letter.q-4)*w.2=0 by omega)
  have jC := get hx.2 (show (c.letter.q-4)*x.2=0 by omega)
  have jF := get hy.2 (show (d.letter.q-4)*y.2=0 by omega)
  have jG := get hu.2 (show (e.letter.q-4)*u.2=0 by omega)
  have fixed {i j k} (h : Edge i j) (t : Edge j k) (v0 : 0 < i.2) (v1 : 0 < j.2)
      (h0 : 4 ≤ h.letter.q) (h1 : t.letter.q = 4) : t.letter = ⟨4,false⟩ := by
    have compat := compatible h t v0 v1
    have hn : t.letter.neg = false := by
      cases hh : t.letter.neg with
      | false => rfl
      | true => have := compat hh; omega
    exact (show ∀ l : Letter, l.q=4 → l.neg=false → l=⟨4,false⟩ by
      rintro ⟨q,s⟩ rfl rfl; rfl) _ h1 hn
  have eq := congrArg Prod.snd (path5 a b c d e).evaluation
  rw [fixed e a hy.2 hu.2 G jA,fixed a b hu.2 hv.2 A jB,fixed b c hv.2 hw.2 B jC,
      fixed c d hw.2 hx.2 C jF,fixed d e hx.2 hy.2 F jG] at eq
  norm_num [transfer,Letter.matrix,M.mul,M.apply] at eq
  unfold Standard
  omega

end CloitreReturns
