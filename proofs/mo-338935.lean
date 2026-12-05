import OMAStatements.S_mo_338935
import Mathlib

open MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_338935.main := by
  intro p hp f
  have hp2 : 2 ≤ p := hp.out.two_le
  set d := Nat.sqrt (2 * p - 1) with hd
  have hd1 : d * d ≤ 2 * p - 1 := Nat.sqrt_le _
  have hd2 : 2 * p - 1 < (d + 1) * (d + 1) := Nat.lt_succ_sqrt _
  refine ⟨d, ?_, ?_⟩
  · rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    have : d * d < 2 * p := by omega
    have : ((d * d : ℕ) : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; nlinarith
  let S : Finset (ℕ × ℕ) := (range (d + 1)).biUnion antidiagonal
  have hS : ∀ m : ℕ × ℕ, m ∈ S ↔ m.1 + m.2 ≤ d := by
    intro m
    simp only [S, mem_biUnion, mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨k, hk, e⟩; omega
    · intro h; exact ⟨m.1 + m.2, by omega, rfl⟩
  have hcardS : S.card = ∑ k ∈ range (d + 1), (k + 1) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun k _ => Finset.Nat.card_antidiagonal k
    · intro x _ y _ hxy
      exact Finset.disjoint_left.2 fun a ha hb =>
        hxy ((Finset.HasAntidiagonal.mem_antidiagonal.1 ha).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hb))
  have hgauss : (∑ k ∈ range (d + 1), (k + 1)) * 2 = (d + 2) * (d + 1) := by
    have h := Finset.sum_range_id_mul_two (d + 2)
    rw [Finset.sum_range_succ'] at h
    simpa using h
  have hpS : p < S.card := by
    have h3 : 2 * p ≤ (d + 1) * (d + 1) := by
      generalize (d + 1) * (d + 1) = A at hd2 ⊢; omega
    have h4 : (d + 1) * (d + 1) < (d + 2) * (d + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [hcardS]
    generalize (∑ k ∈ range (d + 1), (k + 1)) = B at hgauss ⊢
    generalize (d + 2) * (d + 1) = C at hgauss h4
    generalize (d + 1) * (d + 1) = A at h3 h4
    omega
  -- linear algebra
  let v : S → ZMod p → ZMod p := fun m x => x ^ m.1.1 * f x ^ m.1.2
  let L : (S → ZMod p) →ₗ[ZMod p] (ZMod p → ZMod p) :=
    ∑ m : S, (LinearMap.proj m : (S → ZMod p) →ₗ[ZMod p] ZMod p).smulRight (v m)
  have hL : ∀ c x, L c x = ∑ m : S, c m * (x ^ m.1.1 * f x ^ m.1.2) := by
    intro c x
    simp [L, v, LinearMap.sum_apply, Finset.sum_apply]
  have hrank : Module.finrank (ZMod p) (ZMod p → ZMod p) <
      Module.finrank (ZMod p) (S → ZMod p) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ZMod.card,
      Fintype.card_coe]
    exact hpS
  obtain ⟨c, hcker, hc0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  rw [LinearMap.mem_ker] at hcker
  obtain ⟨m0, hm0⟩ := Function.ne_iff.1 hc0
  let mon : S → (Fin 2 →₀ ℕ) := fun m => Finsupp.single 0 m.1.1 + Finsupp.single 1 m.1.2
  have hmon : Function.Injective mon := by
    intro a b h
    have h0 := congrArg (fun g => g 0) h
    have h1 := congrArg (fun g => g 1) h
    simp [mon] at h0 h1
    exact Subtype.ext (Prod.ext h0 h1)
  refine ⟨∑ m : S, monomial (mon m) (c m), ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (coeff (mon m0)) h0
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single m0] at this
    · rw [coeff_monomial, if_pos rfl] at this; exact hm0 this
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro e; exact hb (hmon e)
    · intro h; exact absurd (mem_univ _) h
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have := (hS m.1).1 m.2
    simp [mon, Finsupp.sum_add_index', Finsupp.sum_single_index]
    omega
  · intro x
    have := congrFun hcker x
    rw [hL, Pi.zero_apply] at this
    rw [map_sum]
    convert this using 1
    refine sum_congr rfl fun m _ => ?_
    simp [mon, eval_monomial, Finsupp.prod_add_index', Finsupp.prod_single_index, pow_add]
