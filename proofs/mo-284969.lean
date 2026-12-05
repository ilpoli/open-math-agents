import OMAStatements.S_mo_284969
import Mathlib
open OMA.S_mo_284969 Cardinal Ordinal
open scoped Cardinal Ordinal
private lemma tc {S} {El : S → Type} {a x : S} {o : Ordinal} (ha : Cardinal.mk (El a) = preBeth o) {n} (h : Tower El a n x) : Cardinal.mk (El x) = preBeth (o+n) := by
  obtain ⟨B,p,_,hb,hx,hs⟩ := h
  have aux (k) (hk : k ≤ n) : Cardinal.mk {b // p b = k} = preBeth (o+k) := by
    induction k with
    | zero => simpa using (Cardinal.mk_congr hb.some).trans ha
    | succ k ih => rw [Cardinal.mk_congr (hs k hk).some, Cardinal.mk_set, ih (by omega), Nat.cast_add_one, ← add_assoc, ← Order.succ_eq_add_one, preBeth_succ]
  exact (Cardinal.mk_congr hx.some.symm).trans (aux n le_rfl)
private lemma lim (o : Ordinal.{0}) : (⨆ n : ℕ, preBeth (o+n)) = preBeth (o+ω) := by
  rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right o).map_iSup, isNormal_preBeth.map_iSup] <;> apply Ordinal.bddAbove_of_small
private lemma size {S} {El : S → Type} {a N B : S} (num : El N ≃ ℕ) {o : Ordinal} (ha : Cardinal.mk (El a) = preBeth o) (h : Collected El N (fun i => Tower El a (num i)) B) : Cardinal.mk (El B) = preBeth (o+ω) := by
  classical
  obtain ⟨J,e,p,hj⟩ := h
  let f := fun j => Cardinal.mk {b // p b = j}
  have hf (j) : f j = preBeth (o + num (e j)) := by
    obtain ⟨x,hx,he⟩ := hj j
    exact (Cardinal.mk_congr he.some).trans (tc ha hx)
  have hs : iSup f = preBeth (o+ω) := by
    rw [funext hf, ← lim o]
    exact (e.trans num).surjective.iSup_comp (fun n : ℕ => preBeth (o+n))
  rw [← Cardinal.mk_congr (Equiv.sigmaFiberEquiv p), Cardinal.mk_sigma]
  change Cardinal.sum f = _
  apply le_antisymm _ (hs ▸ Cardinal.iSup_le_sum f)
  apply (Cardinal.sum_le_mk_mul_iSup f).trans
  rw [hs, Cardinal.mk_congr (e.trans num), Cardinal.mk_nat]
  have hh : ℵ₀ ≤ preBeth (o+ω) := by
    have h : preBeth ω ≤ preBeth (o+ω) := isNormal_preBeth.monotone (le_add_self)
    simpa using h
  rw [Cardinal.mul_eq_right hh hh (ne_of_gt Cardinal.aleph0_pos)]
theorem OMA.solution : type_of% @OMA.S_mo_284969.main := by
  classical
  intro S El N E num empty pow plus coll
  have stage (a : S) (n : ℕ) : ∃ x, Tower El a n x := by
    induction n with
    | zero =>
      let e : {b : El a // (0 : ℕ) = 0} ≃ El a := Equiv.subtypeUnivEquiv (fun _ => rfl)
      exact ⟨a,a,fun _ => 0,fun _ => le_rfl,⟨e⟩,⟨e⟩,by omega⟩
    | succ n ih =>
      obtain ⟨x,B,p,hp,h0,hx,hs⟩ := ih
      obtain ⟨y,hy⟩ := pow x
      obtain ⟨C,⟨e⟩⟩ := plus B y
      let q : El C → ℕ := fun c => (e c).elim p (fun _ => n+1)
      have left (k) (hk : k ≤ n) : {c // q c = k} ≃ {b // p b = k} := by
        let inc : {b // p b = k} → {c // q c = k} := fun b => ⟨e.symm (.inl b.val), by simpa [q] using b.property⟩
        apply Equiv.symm (Equiv.ofBijective inc ⟨?_,?_⟩)
        · intro b d h; have hh := congrArg (fun c => e c.val) h; apply Subtype.ext; simpa [inc] using hh
        · intro c; obtain ⟨c,hc⟩ := c; cases he : e c with
          | inl b => exact ⟨⟨b,by simpa [q,he] using hc⟩, Subtype.ext (by simp [inc,← he])⟩
          | inr b => simp [q,he] at hc; omega
      have last : {c // q c = n+1} ≃ El y := by
        let inc : El y → {c // q c = n+1} := fun b => ⟨e.symm (.inr b),by simp [q]⟩
        apply Equiv.symm (Equiv.ofBijective inc ⟨?_,?_⟩)
        · intro b d h; have hh := congrArg (fun c => e c.val) h; simpa [inc] using hh
        · intro c; obtain ⟨c,hc⟩ := c; cases he : e c with
          | inl b => simp [q,he] at hc; have := hp b; omega
          | inr b => exact ⟨b,Subtype.ext (by simp [inc,← he])⟩
      refine ⟨y,C,q,?_,⟨(left 0 (by omega)).trans h0.some⟩,⟨last⟩,?_⟩
      · intro c; cases he : e c <;> simp [q,he]; exact (hp _).trans (by omega)
      · intro k hk
        by_cases h : k = n
        · subst k; exact ⟨(last.trans hy.some).trans (((left n le_rfl).trans hx.some).symm.arrowCongr (Equiv.refl Prop))⟩
        · exact ⟨((left (k+1) (by omega)).trans (hs k (by omega)).some).trans ((left k (by omega)).symm.arrowCongr (Equiv.refl Prop))⟩
  have collect (a : S) := coll a (fun i => stage a (num i))
  obtain ⟨W,hW⟩ := collect E
  obtain ⟨D,hD⟩ := collect W
  obtain ⟨T,hT⟩ := collect N
  have hw : Cardinal.mk (El W) = preBeth ω := by simpa using size num (o := 0) (by simp) hW
  have hn : Cardinal.mk (El N) = preBeth ω := by rw [Cardinal.mk_congr num]; simp
  exact ⟨W,D,T,hW,hD,hT,by simpa [ZFSet.card_vonNeumann] using hw,by simpa [ZFSet.card_vonNeumann] using size num hw hD,by simpa [ZFSet.card_vonNeumann] using size num hn hT⟩
