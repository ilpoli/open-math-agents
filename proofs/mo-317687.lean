import OMAStatements.S_mo_317687

-- Elements of `ℚ(X²)` are fixed by `X ↦ -X`, elements of `ℚ((X-1)²)` by `X ↦ 2 - X`, so an
-- element `n/d` (coprime, `d` monic) of both is fixed by the translation `X ↦ X - 2`. Then
-- `d ∣ d(X-2)` with the same degree, so `d(X-2) = d` and `n(X-2) = n`; a polynomial fixed by a
-- translation takes one value at infinitely many points, hence is constant.

namespace OMA.P317687

open Polynomial
open scoped nonZeroDivisors

noncomputable def phi (q : ℚ[X]) : ℚ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.compRingHom q)

theorem phi_apply (q p : ℚ[X]) : phi q p = algebraMap ℚ[X] (RatFunc ℚ) (p.comp q) := rfl

theorem phi_le (q : ℚ[X]) (hq : ∀ p : ℚ[X], p.comp q = 0 → p = 0) :
    ℚ[X]⁰ ≤ (RatFunc ℚ)⁰.comap (phi q) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  rw [phi_apply]
  intro h
  apply hp
  apply hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  rw [h, map_zero]

noncomputable def sub (q : ℚ[X]) (hq : ∀ p : ℚ[X], p.comp q = 0 → p = 0) :
    RatFunc ℚ →ₐ[ℚ] RatFunc ℚ :=
  (RatFunc.liftRingHom (phi q) (phi_le q hq)).toRatAlgHom

theorem sub_div (q : ℚ[X]) (hq : ∀ p : ℚ[X], p.comp q = 0 → p = 0) (a b : ℚ[X]) :
    sub q hq (algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b) =
      algebraMap ℚ[X] (RatFunc ℚ) (a.comp q) / algebraMap ℚ[X] (RatFunc ℚ) (b.comp q) := by
  rw [sub, RingHom.toRatAlgHom_apply, RatFunc.liftRingHom_apply_div, phi_apply, phi_apply]

theorem sub_X (q : ℚ[X]) (hq : ∀ p : ℚ[X], p.comp q = 0 → p = 0) :
    sub q hq RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) q := by
  have h := sub_div q hq X 1
  rw [RatFunc.algebraMap_X, map_one, div_one, X_comp, one_comp, map_one, div_one] at h
  exact h

theorem fixed (q : ℚ[X]) (hq : ∀ p : ℚ[X], p.comp q = 0 → p = 0) (g : RatFunc ℚ)
    (hg : sub q hq g = g) :
    ∀ f ∈ IntermediateField.adjoin ℚ ({g} : Set (RatFunc ℚ)), sub q hq f = f := by
  let S : IntermediateField ℚ (RatFunc ℚ) :=
    Subalgebra.toIntermediateField (AlgHom.equalizer (sub q hq) (AlgHom.id ℚ (RatFunc ℚ)))
      (fun x hx => by
        rw [AlgHom.mem_equalizer] at hx ⊢
        rw [map_inv₀, hx]
        rfl)
  have hS : IntermediateField.adjoin ℚ ({g} : Set (RatFunc ℚ)) ≤ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    show g ∈ AlgHom.equalizer (sub q hq) (AlgHom.id ℚ (RatFunc ℚ))
    rw [AlgHom.mem_equalizer]
    exact hg
  intro f hf
  have h := hS hf
  exact h

theorem inv1 : ∀ p : ℚ[X], p.comp (-X) = 0 → p = 0 := by
  intro p hp
  have h : (p.comp (-X)).comp (-X) = p := by
    rw [comp_assoc]
    simp
  rw [← h, hp, zero_comp]

theorem inv2 : ∀ p : ℚ[X], p.comp (C 2 - X) = 0 → p = 0 := by
  intro p hp
  have h : (p.comp (C 2 - X)).comp (C 2 - X) = p := by
    rw [comp_assoc]
    simp
  rw [← h, hp, zero_comp]

theorem const_of_fixed (p : ℚ[X]) (h : p.comp (X - C 2) = p) : p = C (p.eval 0) := by
  have he : ∀ x : ℚ, p.eval (x - 2) = p.eval x := by
    intro x
    have := congrArg (eval x) h
    simpa [eval_comp] using this
  have hm : ∀ k : ℕ, p.eval (-(2 * (k : ℚ))) = p.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← he (-(2 * (k : ℚ)))]
      congr 1
      push_cast
      ring
  have hz : p - C (p.eval 0) = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => -(2 * (k : ℚ)))
    · intro a b hab
      simp only [neg_inj, mul_eq_mul_left_iff] at hab
      rcases hab with hab | hab
      · exact_mod_cast hab
      · norm_num at hab
    · intro k
      simp [hm]
  exact sub_eq_zero.1 hz

end OMA.P317687

open OMA.P317687 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_317687.main := by
  rw [eq_bot_iff]
  intro f hf
  have h1 : sub (-X) inv1 f = f := by
    refine fixed (-X) inv1 _ ?_ f hf.1
    rw [map_pow, sub_X, map_neg, RatFunc.algebraMap_X, neg_sq]
  have h2 : sub (C 2 - X) inv2 f = f := by
    refine fixed (C 2 - X) inv2 _ ?_ f hf.2
    rw [map_pow, map_sub, sub_X, map_one, map_sub, RatFunc.algebraMap_X]
    have : algebraMap ℚ[X] (RatFunc ℚ) (C 2) = 2 := by
      rw [show (C 2 : ℚ[X]) = 2 from rfl, map_ofNat]
    rw [this]
    ring
  set n := f.num with hn
  set d := f.denom with hd
  have hf' : f = algebraMap ℚ[X] (RatFunc ℚ) n / algebraMap ℚ[X] (RatFunc ℚ) d :=
    (RatFunc.num_div_denom f).symm
  have hr : ((-X : ℚ[X]).comp (C 2 - X)) = X - C 2 := by simp
  have key : algebraMap ℚ[X] (RatFunc ℚ) n / algebraMap ℚ[X] (RatFunc ℚ) d =
      algebraMap ℚ[X] (RatFunc ℚ) (n.comp (X - C 2)) /
        algebraMap ℚ[X] (RatFunc ℚ) (d.comp (X - C 2)) := by
    have e : sub (C 2 - X) inv2 (sub (-X) inv1 f) = f := by rw [h1, h2]
    rw [hf', sub_div, sub_div, comp_assoc, comp_assoc, hr] at e
    exact e.symm
  have hdm : d.Monic := RatFunc.monic_denom f
  have hdm' : (d.comp (X - C 2)).Monic := hdm.comp_X_sub_C 2
  have hd0 : d ≠ 0 := hdm.ne_zero
  have hd0' : d.comp (X - C 2) ≠ 0 := hdm'.ne_zero
  have inj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hm : n * d.comp (X - C 2) = n.comp (X - C 2) * d := by
    rw [div_eq_div_iff ((map_ne_zero_iff _ inj).2 hd0) ((map_ne_zero_iff _ inj).2 hd0'),
      ← map_mul, ← map_mul] at key
    exact inj key
  have hdvd : d ∣ d.comp (X - C 2) := by
    have hc : IsCoprime d n := (RatFunc.isCoprime_num_denom f).symm
    have h3 : d ∣ n * d.comp (X - C 2) := by
      rw [hm]
      exact dvd_mul_left d _
    exact hc.dvd_of_dvd_mul_left h3
  have hdd : d.comp (X - C 2) = d := by
    apply eq_of_monic_of_dvd_of_natDegree_le hdm hdm' hdvd
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have hnn : n.comp (X - C 2) = n := by
    rw [hdd] at hm
    exact (mul_right_cancel₀ hd0 hm).symm
  obtain ⟨a, ha⟩ : ∃ a, n = C a := ⟨_, const_of_fixed n hnn⟩
  obtain ⟨b, hb⟩ : ∃ b, d = C b := ⟨_, const_of_fixed d hdd⟩
  refine ⟨a / b, ?_⟩
  rw [hf', ha, hb, RatFunc.algebraMap_C, RatFunc.algebraMap_C, ←
    RatFunc.algebraMap_eq_C]
  rw [map_div₀, eq_ratCast, eq_ratCast, eq_ratCast, eq_ratCast]
