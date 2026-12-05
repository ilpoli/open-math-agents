import OMAStatements.S_arxiv_2610_04634
import Mathlib

/-! The map `x ↦ x, h ↦ h ^ k` (k ≠ 0) of the free group on `x, h` is injective by the ping-pong
lemma for the left action of the free group on itself (sets of reduced words by first letter).
Both end maps are this map composed with an automorphism. The boundary word is the image of the
nontrivial commutator `h x⁻¹ h⁻¹ x`, and free groups are torsion free. -/

open OMA.S_arxiv_2610_04634

namespace OMA.P2610

open FreeGroup
open scoped Pointwise

/-- `x ↦ x, h ↦ h ^ k`. -/
def tau (k : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then h ^ k else x

lemma mk_true : (FreeGroup.of true : FreeGroup Bool) = mk [(true, true)] := rfl
lemma mk_false : (FreeGroup.of false : FreeGroup Bool) = mk [(false, true)] := rfl
lemma mk_true_inv : (FreeGroup.of true : FreeGroup Bool)⁻¹ = mk [(true, false)] := by
  rw [mk_true, inv_mk]; rfl
lemma mk_false_inv : (FreeGroup.of false : FreeGroup Bool)⁻¹ = mk [(false, false)] := by
  rw [mk_false, inv_mk]; rfl

lemma pow_step (w : Bool × Bool) (m : ℕ) (y : FreeGroup Bool)
    (hy : y ∉ startsWith (w.1, !w.2)) : (mk [w]) ^ (m + 1) * y ∈ startsWith w := by
  induction m with
  | zero => simpa using startsWith_mk_mul y hy
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    apply startsWith_mk_mul
    intro hin
    have hd : Disjoint (startsWith w) (startsWith (w.1, !w.2)) := by
      rw [startsWith.disjoint_iff_ne]
      intro he
      have := congrArg Prod.snd he
      cases hw : w.2 <;> simp [hw] at this
    exact Set.disjoint_left.mp hd ih hin

lemma tau_pos_inj (m : ℕ) : Function.Injective (tau ((m + 1 : ℕ) : ℤ)) := by
  have heq : tau ((m + 1 : ℕ) : ℤ) =
      FreeGroup.lift (fun i : Bool => if i then (FreeGroup.of true) ^ (m + 1) else FreeGroup.of false) := by
    unfold tau
    congr 1
  rw [heq]
  let Xs : Bool → Set (FreeGroup Bool) := fun i => startsWith (i, true)
  let Ys : Bool → Set (FreeGroup Bool) := fun i => startsWith (i, false)
  apply FreeGroup.injective_lift_of_ping_pong (α := FreeGroup Bool) _ Xs Ys
  · intro i
    exact ⟨mk [(i, true)], by simp [Xs, startsWith, toWord_mk]⟩
  · intro i j hij
    simp only [Function.onFun, Xs, startsWith.disjoint_iff_ne, ne_eq, Prod.mk.injEq, and_true]
    exact hij
  · intro i j hij
    simp only [Function.onFun, Ys, startsWith.disjoint_iff_ne, ne_eq, Prod.mk.injEq, and_true]
    exact hij
  · intro i j
    simp [Xs, Ys, startsWith.disjoint_iff_ne]
  · intro i
    rintro _ ⟨y, hy, rfl⟩
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, Xs]
      rw [mk_false]
      exact startsWith_mk_mul y hy
    · simp only [↓reduceIte, smul_eq_mul, Xs]
      rw [mk_true]
      exact pow_step (true, true) m y hy
  · intro i
    rintro _ ⟨y, hy, rfl⟩
    cases i
    · simp only [Pi.inv_apply, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, Ys]
      rw [mk_false_inv]
      exact startsWith_mk_mul y hy
    · simp only [Pi.inv_apply, ↓reduceIte, smul_eq_mul, Ys]
      rw [← inv_pow, mk_true_inv]
      exact pow_step (true, false) m y hy

lemma inj_of_left_inv (f g : FreeGroup Bool →* FreeGroup Bool) (hgf : g.comp f = MonoidHom.id _) :
    Function.Injective f := by
  refine Function.LeftInverse.injective (g := g) (fun a => ?_)
  rw [← MonoidHom.comp_apply, hgf, MonoidHom.id_apply]

/-- `x ↦ x, h ↦ h⁻¹`, an involution. -/
def iota : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun i => if i then h⁻¹ else x

lemma iota_inj : Function.Injective iota := by
  apply inj_of_left_inv iota iota
  ext i; cases i <;> simp [iota]

lemma tau_inj (k : ℤ) (hk : k ≠ 0) : Function.Injective (tau k) := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = ((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    have heq : tau k = (tau ((m + 1 : ℕ) : ℤ)).comp iota := by
      ext i; cases i <;> simp [tau, iota, ← hm, zpow_neg]
    rw [heq]
    exact (tau_pos_inj m).comp iota_inj
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [hm]
    exact tau_pos_inj m

lemma comm_ne_one : (h * x⁻¹ * h⁻¹ * x : FreeGroup Bool) ≠ 1 := by
  intro hc
  let φ : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i => if i then Equiv.swap 0 1 else Equiv.swap 1 2
  have := congrArg φ hc
  simp only [map_mul, map_inv, map_one, φ, FreeGroup.lift_apply_of] at this
  revert this
  decide

end OMA.P2610

open OMA.P2610 FreeGroup in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634.main := by
  intro p N hN
  have hup : upperEnd N =
      (FreeGroup.lift fun i : Bool => if i then h else h * x).comp (tau (-N)) := by
    ext i; cases i <;> simp [upperEnd, tau]
  have hσ : Function.Injective (FreeGroup.lift fun i : Bool => if i then h else h * x) := by
    apply inj_of_left_inv _ (FreeGroup.lift fun i : Bool => if i then h else h⁻¹ * x)
    ext i; cases i <;> simp
  have hupinj : Function.Injective (upperEnd N) := by
    rw [hup]; exact hσ.comp (tau_inj _ (neg_ne_zero.mpr hN))
  have hlow : lowerEnd p N =
      (tau (-N)).comp (FreeGroup.lift fun i : Bool => if i then h * x ^ (-p) else x) := by
    ext i; cases i <;> simp [lowerEnd, tau]
  have hρ : Function.Injective (FreeGroup.lift fun i : Bool => if i then h * x ^ (-p) else x) := by
    apply inj_of_left_inv _ (FreeGroup.lift fun i : Bool => if i then h * x ^ p else x)
    ext i; cases i <;> simp
  have hlowinj : Function.Injective (lowerEnd p N) := by
    rw [hlow]; exact (tau_inj _ (neg_ne_zero.mpr hN)).comp hρ
  have hval1 : lowerEnd p N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
    simp [lowerEnd]
    group
  have hval2 : upperEnd N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
    simp [upperEnd]
    group
  refine ⟨hlowinj, hupinj, hval1, hval2, ?_⟩
  intro n hn
  have hne : (h ^ (-N) * x⁻¹ * h ^ N * x : FreeGroup Bool) ≠ 1 := by
    rw [← hval2]
    intro h1
    exact comm_ne_one ((map_eq_one_iff _ hupinj).mp h1)
  exact (IsMulTorsionFree.zpow_eq_one_iff_right hne).mp hn
