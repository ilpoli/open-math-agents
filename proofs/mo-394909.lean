import OMAStatements.S_mo_394909
import Mathlib
open OMA.S_mo_394909
theorem OMA.solution : type_of% @OMA.S_mo_394909.main := by
  intro k K P _ _ _ _ p hp _ _ ord L hL Z V hV
  let A := L (fun x => (Z x : ℤ) / p)
  have H (t : K) : t ^ p ∈ V ↔ t ∈ A := by
    rw [hV]
    by_cases ht : t = 0
    · have hp0 : p ≠ 0 := hp.out.ne_zero
      simp [ht, hp0]
    let u := Units.mk0 t ht
    change ((↑(u ^ p) : K) ∈ L _ ∧ _) ↔ (↑u : K) ∈ L _
    rw [hL, hL, and_iff_left ⟨t, rfl⟩]
    apply forall_congr'
    intro x
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Int.le_ediv_iff_mul_le (by exact_mod_cast hp.out.pos)]
    ring_nf
  let e := frobeniusEquiv k p
  let F : A →ₛₗ[e.toRingHom] V :=
    { toFun := fun t => ⟨t.val ^ p, (H t.val).2 t.property⟩
      map_add' := fun a b => Subtype.ext (add_pow_char ..)
      map_smul' := by
        intro a t
        apply Subtype.ext
        change (a • t.val) ^ p = (a ^ p) • t.val ^ p
        simp only [Algebra.smul_def, mul_pow, map_pow] }
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      apply Subtype.ext
      exact (frobenius K p).injective (congrArg Subtype.val h)
    · intro b
      obtain ⟨t, ht⟩ := ((hV _).1 b.property).2
      refine ⟨⟨t, (H t).1 (ht ▸ b.property)⟩, Subtype.ext ht⟩
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    { comp_eq := by ext x; simp
      comp_eq₂ := by ext x; simp }
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    { comp_eq := by ext x; simp
      comp_eq₂ := by ext x; simp }
  let E := LinearEquiv.ofBijective F hF
  change (Module.rank k V).toNat = (Module.rank k A).toNat
  apply congrArg Cardinal.toNat
  classical
  let b := Module.Free.chooseBasis k A
  let G : V →ₗ[k] (Module.Free.ChooseBasisIndex k A →₀ k) :=
    { toFun := fun v => (b.repr (E.symm v)).mapRange e (map_zero e)
      map_add' := by
        intro x y
        ext i
        change e ((b.repr (E.symm (x + y))) i) = _
        rw [map_add, map_add]
        simp
      map_smul' := by
        intro a x
        ext i
        change e ((b.repr (E.symm (a • x))) i) = _
        rw [E.symm.map_smulₛₗ, map_smul]
        simp [map_mul] }
  have hG : Function.Bijective G := by
    constructor
    · intro x y h
      apply E.symm.injective
      apply b.repr.injective
      ext i
      apply e.injective
      exact congrArg (fun z : Module.Free.ChooseBasisIndex k A →₀ k => z i) h
    · intro z
      refine ⟨E (b.repr.symm (z.mapRange e.symm (map_zero _))), ?_⟩
      ext i
      change e ((b.repr (E.symm (E (b.repr.symm _)))) i) = z i
      rw [E.symm_apply_apply, b.repr.apply_symm_apply]
      exact e.apply_symm_apply _
  exact ((LinearEquiv.ofBijective G hG).trans b.repr.symm).rank_eq
